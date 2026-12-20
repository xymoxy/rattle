# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a proof for each word sequence that the emitter gave. AnTT checks them, so nothing here is trusted."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from instructions import desc, f

H="""-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What each instruction that the emitter gives for an integer operation does.

from Prim.Native.Nat use bit_and, bit_or, bit_xor, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌
from Arm64Ops.Counts use addv8, cnt8, leading, mirrored
from Arm64Ops.Run use jump, put, put_v, run_word, set_flags, skip, x
from RattleArm64.Simd use
    fcvtzs, fcvtzu, fp_abs, fp_add, fp_cmp, fp_cvt, fp_div, fp_max, fp_maxnm, fp_min, fp_minnm,
    fp_mul, fp_neg, fp_rint, fp_sqrt, fp_sub, get_lane, scvtf, ucvtf, vec_addv, vec_cnt
from RattleArm64.Step use Registers
from RattleArm64.Words use
    Condition, add_with_carry, al, cc, clz_op, cond_holds, cs, eq, ge, gt, hi, le, ls, lt, mi, msub_op, ne,
    nv, pl, rbit_op, rev16_op, rev32_op, rev64_op, sbfm_op, sdiv_op, shift_asr, shift_lsl, shift_lsr, shift_ror, sign_extend, smulh_op, sub_with_borrow, trunc, ubfm_op,
    udiv_op, umulh_op, vc, vs
from RattleFunction.Processor use Cpu, Rights
from RattleIeee.Arithmetic use ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
from native.Bits use bit_or_comm, mul-two-pow-bit_or, zero-bit_or
from native.Bool use eqb
from std.Bool use cond, false, not, true
from std.Option use some
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

-- The high ones that `sbfm` joins to a negative number don't overlap it, so joining them adds them.
high_ones_8 : (low : ℕ) → low < 2 ^ 8 → bit_or low (2 ^ 64 - 2 ^ 8) ≡ low + (2 ^ 64 - 2 ^ 8)
high_ones_8 low small = bit_or_comm low _ ∙ mul-two-pow-bit_or 8 (2 ^ 56 - 1) low small ∙ omega

high_ones_16 : (low : ℕ) → low < 2 ^ 16 → bit_or low (2 ^ 64 - 2 ^ 16) ≡ low + (2 ^ 64 - 2 ^ 16)
high_ones_16 low small = bit_or_comm low _ ∙ mul-two-pow-bit_or 16 (2 ^ 48 - 1) low small ∙ omega

high_ones_32 : (low : ℕ) → low < 2 ^ 32 → bit_or low (2 ^ 64 - 2 ^ 32) ≡ low + (2 ^ 64 - 2 ^ 32)
high_ones_32 low small = bit_or_comm low _ ∙ mul-two-pow-bit_or 32 (2 ^ 32 - 1) low small ∙ omega
"""

def instruction_proof(k,w):
    n=f(w,5,5)
    if k=="mov": return f"grind_qf (zero-bit_or (x cpu {f(w,16,5)} % 2 ^ 64))"
    if k=="mvn": return f"grind_qf (zero-bit_or (2 ^ 64 - 1 - x cpu {f(w,16,5)} % 2 ^ 64))"
    if k=="sxt":
        b=f(w,10,6)+1; return f"grind_qf (high_ones_{b} (x cpu {n} % 2 ^ {b}) omega)"
    if k == "fmov_to_x" and f(w,22,1) == 0: return "grind_qf"
    if k in BY_MODEL or k.startswith("fp_"): return "refl"
    return "grind_qf"

UNFOLDS = {"clz": "unfolding leading\n", "rbit": "unfolding mirrored\n", "cnt_8b": "unfolding cnt8\n", "addv_8b": "unfolding addv8\n"}

# What these compute is written as the model writes it.
BY_MODEL = set("rbit clz rev64 fmov_to_v fmov_to_x scvtf ucvtf fcvtzs fcvtzu fcmp fabs fneg fsqrt fcvt frint cnt_8b addv_8b".split())

# The language gives `shl` and `shr` no saturating form.
LEFT_OUT = {"shl:saturating", "shr:saturating"}


def write_instructions(words):
    used = {w for (op, _), ws in words.items() if op not in LEFT_OUT for w in ws}
    out = [H]
    for w in sorted(used, key=lambda w: (str(desc(w)[0]), w)):
        k, v = desc(w)
        if k is None or "cpu 16" in v or "put 16" in v:
            continue  # part of the jump to the panic routine
        out.append(
            f"-- {k}\npub does_{w:08x} : (r : Rights) (cpu : Cpu Registers)\n"
            f"    → run_word r 0x{w:08x} cpu ≡ some ({v})\n{UNFOLDS.get(k, '')}does_{w:08x} r cpu = {instruction_proof(k, w)}\n"
        )
    Path("src/Instructions.antt").write_text("\n".join(out))


BITS={t:int(t[1:]) for t in "u8 u16 u32 u64 i8 i16 i32 i64".split()}
KIND={"add":("sum_bits","◌+ℤ◌","+ℤ"),"sub":("difference_bits","◌-ℤ◌","-ℤ"),"mul":("product_bits","◌*ℤ◌","*ℤ")}

def leaves(value,i):
    s=f"    arrived (record {{\n      in_x0 = {value};\n      untouched = λ i other. grind_qf;\n      next = p{i};\n"
    for k in "memory sp v fpcr fpsr tpidrro exclusive".split(): s+=f"      same_{k} = refl;\n"
    return s+"    })"
def done(vectors):
    def tail(value,i):
        s=f"    arrived (record {{\n      result = {value};\n      untouched = λ i other. grind_qf only other;\n"
        s+=f"      untouched_v = λ i other. {'grind_qf only other' if vectors else 'refl'};\n      next = p{i};\n"
        for k in "memory sp fpcr fpsr tpidrro exclusive".split(): s+=f"      same_{k} = refl;\n"
        return s+"    })"
    return tail
class Tag(int):
    """Whether a branch was taken, and what the proof calls that fact."""
def tag(taken,name):
    t=Tag(taken); t.name=name; return t
def emit(ws,decide,final,i=0,tags=(),tail=leaves):
    """The rest of a proof, from the state before instruction i, which is called c<i>."""
    c=f"c{i}" if i else "cpu"
    if i==len(ws):
        ex,val=final(tags) if callable(final) else final
        s="".join(f"    {e}\n" for e in ex)
        return s+tail(val,i)
    w=ws[i]; k,v=desc(w); head=f"(fetch_at code {i} 0x{w:08x} refl p{i}) refl"
    def go(j,nxt,ran,t):
        return (f"    let c{j} = {nxt} in\n    let p{j} : c{j}.registers.pc ≡ trunc 64 (cpu.registers.pc + 4 * {j}) = omega only p{i} in\n"
                f"    step 0x{w:08x} c{j} {head} {ran} (\n"+emit(ws,decide,final,j,t,tail)+")")
    if k in("cb","bcond","b"):
        flag=re.match(r"jump (\(.*\)|true) (\d+) cpu$",v); test,off=flag.group(1),int(flag.group(2)); test=re.sub(r"\bcpu\b",c,test)
        def arm(t,e,tg):
            return go(i+(off if off<2**63 else off-2**64) if t else i+1,f"jump {str(t).lower()} {off} {c}",f"(does_{w:08x} rights {c} ∙ ap (λ t. some (jump t {off} {c})) {e})",tg)
        if k=="b" and off>=2**63:
            # Back to the start of the words, where this part of the proof ends.
            assert i+off==2**64
            ex,val=final(tags+(tag(True,"again"),))
            return (f"    let again = jump true {off} {c} in\n    let pagain : again.registers.pc ≡ trunc 64 (cpu.registers.pc + 4 * 0) = omega only (p{i}, start) in\n"
                    f"    step 0x{w:08x} again {head} (does_{w:08x} rights {c}) (\n"+"".join(f"    {e}\n" for e in ex)+tail(val,"again")+")")
        if k=="b": return go(i+off,f"jump true {off} {c}",f"(does_{w:08x} rights {c})",tags)
        d=decide(i,c)
        pre="".join(f"    {e}\n" for e in d[0])
        if d[1]=="split":
            n=d[2] if len(d)>2 else "taken"
            return pre+f"    by_cases {test} (λ {n}.\n{arm(True,n,tags+(tag(True,n),))}) (λ {n}.\n{arm(False,n,tags+(tag(False,n),))})"
        return pre+arm(len(d)<3,d[1],tags)
    return go(i+1,re.sub(r"\bcpu\b",c,v),f"(does_{w:08x} rights {c})",tags)
def proof(ws,value,extra=(),decide=None,tail=leaves):
    final=value if callable(value) else (tuple(extra),value)
    return "    let p0 : cpu.registers.pc ≡ trunc 64 (cpu.registers.pc + 4 * 0) = omega only start in\n"+emit(ws,decide,final,tail=tail)

HAND = "Blocks Facts Wide High Rotate Order Counts Bytes OneOperand Narrowing TwoResults Long LongShift LongProduct LongQuotient Carryless FloatValues FloatSigns RoundTrip FloatCasts Patterns Grid Units Remainders Segments LongFloats FloatRemainder Atomic AtomicResults LongNarrowing FloatBits FloatToLong Instructions".split()


ROUNDS = "divide divide_words make_positive give_quotient give_clamped give_rest move_quotient move_rest"


def write_module(name, doc, bodies, pre="", uses=()):
    """A generated module, with the `use` lines that its text needs."""
    body = pre + "\n".join(bodies)
    toks = set(re.findall(r"[^\s(){}\[\],;]+", body))
    toks |= {part for t in toks for part in t.split(".")}
    names = {k: v.split() for k, v in NAMES.items()}
    for m in HAND:
        names["Arm64Ops." + m] = [a or b for a, b in re.findall(r"^(?:abbrev |unfoldable )?pub ([^\s:]+) :|^pub record (\w+)", open(f"src/{m}.antt").read(), re.M)]
    if name not in ("FloatOperations", "CastsOfFloats", "RemaindersOfFloats"):
        # The lemmas about floats have names that others use too.
        for m in "FloatValues FloatSigns FloatCasts FloatRemainder LongFloats Patterns Grid Units Remainders RoundTrip Segments".split():
            names["Arm64Ops." + m] = []
    if name == "Atomics":
        text = open("src/AtomicInstructions.antt").read()
        names["Arm64Ops.AtomicInstructions"] = re.findall(r"^pub (\w+) :", text, re.M)
        names["RattleArm64.Words"] += " read_le write_le".split()
        names["RattleArm64.Step"] = ["Registers"]
        names["RattleFunction.Processor"] = "Cpu Image atomic reads".split()
        names["RattleLanguage.Bytes"] = ["range"]
        names["RattleLanguage.Value"] += ["from_bits"]
        names["RattleLanguage.Operators"] += ["int_binary"]
        names["RattleLanguage.Proofs.Value"] = ["fits-from_bits"]
        names["Prim.Native.Nat"] += ["zero"]
        names["native.List"] = ["length"]
        names["std.Logic"] = "inl inr ◌⊎◌".split()
        names["Arm64Ops.Spec"] += ["Loaded"]
        names["Arm64Ops.Atomic"] += "Seen fresh saw wrote Left Within ended Holding calm look put_there change change_if no_steps".split()
        names["Arm64Ops.AtomicResults"] += "Gives low_old gives_add gives_sub gives_and gives_or gives_xor gives_nand gives_min gives_max".split()
    if name == "RemaindersOfFloats":
        names["Arm64Ops.FloatRemainder"] += "Steps large not_a_number nothing up_to above below from_on alike unlike".split()
    lines = []
    for module, all_names in sorted(names.items()):
        used = [] if module.endswith("." + name) else [n for n in all_names if n in toks or ("◌" in n and n.strip("◌") in toks and n != "◌∷◌")]
        if module == "std.List":
            used = ["[]", "◌∷◌"] + ["List"] * ("List" in toks)
        if used:
            lines.append(f"from {module} use {', '.join(used)}")
    for u in uses:
        lines.append(f"use {u}")
    Path(f"src/{name}.antt").write_text(
        "-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n\n"
        f"-- {doc}\n-- Written by `extract/extract.py` from the words that the emitter gave.\n\n"
        + "\n".join(lines) + "\n\n" + body
    )


NAMES = {
    "Prim.Native.Nat": "suc bit_and bit_or bit_xor ℕ ◌%◌ ◌*◌ ◌+◌ ◌-◌ ◌/◌ ◌<◌ ◌^◌ ◌≤◌",
    "Arm64Ops.Run": "jump put put_v set_flags skip x",
    "Arm64Ops.Spec": "Correct Holds is_scratch arrived by_cases encoded fetch_at step",
    "Arm64Ops.Results": "CorrectBool CorrectCarryless CorrectFromBool CorrectLong CorrectLongShift CorrectLongTest CorrectLongToLong CorrectLongToWord CorrectLongUnary CorrectOverflowing CorrectUnary CorrectUnaryVec CorrectWidening CorrectWordToLong Computes carry HoldsLong TwoResults fourth is_wide_scratch long third",
    "Arm64Ops.Bitwise": "shl_bits shr_bits",
    "Arm64Ops.Values": "to_bits-lt encoded-strict encoded-wrapping encoded_some to_bits-from_bits",
    "RattleArm64.Words": "add_with_carry al cc clz_op cond_holds cs eq ge gt hi le ls lt mi msub_op ne nv pl rbit_op rev16_op rev32_op rev64_op sbfm_op sdiv_op shift_asr shift_lsl shift_lsr shift_ror sign_extend smulh_op sub_with_borrow trunc ubfm_op udiv_op umulh_op vc vs",
    "Arm64Ops.Rounds": ROUNDS,
    "Arm64Ops.Casts": " ".join(f"{how}_{f}_{t}" for how in ("cast", "saturated") for f in ("i64", "u64") for t in BITS),
    "RattleArm64.Simd": "fp_bits fcvtzs fcvtzu fp_abs fp_add fp_cmp fp_cvt fp_div fp_max fp_maxnm fp_min fp_minnm fp_mul fp_neg fp_rint fp_sqrt fp_sub get_lane scvtf ucvtf vec_addv vec_cnt",
    "RattleIeee.Arithmetic": "ties_away ties_even toward_negative toward_positive toward_zero",
    "RattleIeee.Float": "binary32 binary64 is_nan",
    "RattleIntegers.Integer": "eqb_ℤ floor_div leb_ℤ ltb_ℤ magnitude modulo neg_ℤ negsuc pos ℤ ◌*ℤ◌ ◌+ℤ◌ ◌-ℤ◌ ◌/ℤ◌ ◌%ℤ◌",
    "RattleIntegers.Proofs.Modulo": "modulo-lt modulo-neg",
    "RattleLanguage.Bits": "bytes_swapped carryless_product",
    "RattleLanguage.Operators": "bool_binary cast_value clamp int_wide saturated_value truncated_value unary_value",
    "RattleLanguage.Syntax": "IntTy i128 i16 i32 i64 i8 saturating strict u128 u16 u32 u64 u8 wrapping",
    "RattleLanguage.Value": "Value bool fits int to_bits width",
    "std.Bool": "cond false not true xor ◌&&◌",
    "std.List": "List [] ◌∷◌",
    "std.Option": "none some",
    "native.Bits": "test_bit bit_and-mod-two-pow bit_or-eq-zero_iff bit_or-lt-two-pow bit_or-mod-two-pow bit_xor-mod-two-pow",
    "native.Bool": "eqb leb ltb",
    "native.Nat": "div-le_self",
    "std.Path": "ap ap₂ refl sym ◌∙◌ ◌≡◌",
}


def write_operations(W, others):
    def opname(k):
        if ":" in k: o,m=k.split(":"); return f"(S.{o} {m})"
        return f"S.{k}"
    def mk(key,t,val,extra=(),right=False,decide=None):
        ws=W[key,t]; nm=key.replace(":","_")+"_"+t; r="right" if right else t
        s=f"pub {nm} : {'(right : IntTy) → ' if right else ''}Correct {opname(key)} {t} {r} [ {', '.join(f'0x{w:08x}' for w in ws)} ]\n"
        s+=f"{nm} {'right ' if right else ''}image rights cpu a b v start code fit_a fit_b held_a held_b gives =\n"
        return s+proof(ws,val,extra,decide)+"\n"
    G={}
    def add(g,t): G.setdefault(g,[]).append(t)
    def wide(t): return ("fit_a","fit_b") if BITS[t]==64 else (f"(wide_{t} a fit_a)",f"(wide_{t} b fit_b)")
    # ---- arithmetic
    for o in KIND:
        l,_,sym=KIND[o]
        for m in ("strict","wrapping"):
            for t in BITS:
                w=BITS[t]; fin="omega" if o!="mul" else f"product_{w} (x cpu 0) (x cpu 1)"
                add("Arithmetic",mk(f"{o}:{m}",t,f"sym (encoded-{m} {t} (a {sym} b) v gives ∙ {l} {t} (x cpu 0) (x cpu 1) a b held_a held_b ∙ {fin})"))
    # ---- logic
    for o,l in (("bit_and","and_bits"),("bit_or","or_bits"),("bit_xor","xor_bits"),("bit_nand","nand_bits")):
        for t in BITS:
            w=BITS[t]; g="bit_and" if o=="bit_nand" else o
            whole=f"{g} (x cpu 0 % 2 ^ 64) (x cpu 1 % 2 ^ 64)"
            ex=[f"let low = low_{g}_{w} (x cpu 0) (x cpu 1) in",f"let is = {l} {t} (x cpu 0) (x cpu 1) a b v held_a held_b gives in"]
            add("Logic",mk(o,t,(f"fold_{w} ({whole}) (encoded v) (low ∙ sym is)" if o!="bit_nand" else "omega only (low, is)"),ex))
    # ---- comparisons
    def state(ws,kind):
        i=next(i for i,q in enumerate(ws) if desc(q)[0]==kind); return f"c{i}" if i else "cpu"
    def opnds(t,c,masked=False):
        w=BITS[t]
        if masked: return [f"let hm : x {c} 0 % 2 ^ 64 ≡ to_bits {t} a = omega only held_a in",f"let hn : x {c} 1 % 2 ^ 64 ≡ to_bits {t} b = omega only held_b in"]
        return [f"let hm : x {c} {i} % 2 ^ 64 ≡ word_of {z} = {'reduced (' if BITS[t]<64 else ''}extended_{t} (x cpu {i}) {z} fit_{z} held_{z}{')' if BITS[t]<64 else ''} in".replace("hm","hm" if i==0 else "hn") for i,z in ((0,"a"),(1,"b"))]
    for t in BITS:
        s=t[0]=="i"; fa,fb=wide(t); F="(compared (word_of a) (word_of b))"
        P={"lt":("ge","ltb_ℤ a b",f"is_ge {F} ∙ ap not (is_lt a b {fa} {fb})") if s else ("cs","ltb_ℤ a b",f"is_cs a b {fa} {fb} ∙ not_ltb a b"),
           "ge":("lt","leb_ℤ b a",f"is_lt a b {fa} {fb} ∙ not_leb a b") if s else ("cc","leb_ℤ b a",f"is_cc {F} ∙ ap not (is_cs a b {fa} {fb})"),
           "gt":("le","ltb_ℤ b a",f"is_le_ {F} ∙ ap not (is_gt a b {fa} {fb})") if s else ("ls","ltb_ℤ b a",f"is_ls {F} ∙ ap not (is_hi a b {fa} {fb})"),
           "le":("gt","leb_ℤ a b",f"is_gt a b {fa} {fb} ∙ not_leb b a") if s else ("hi","leb_ℤ a b",f"is_hi a b {fa} {fb} ∙ not_leb b a")}
        B=f"(to_bits {t} a) (to_bits {t} b)"
        E=f"is_eq {B} (omega only held_a) (omega only held_b) ∙ same_bits_{t} a b fit_a fit_b"
        P["eq"]=("ne","eqb_ℤ a b",f"is_ne (compared {B}) ∙ ap not ({E})"); P["ne"]=("eq","not (eqb_ℤ a b)",f"{E} ∙ not_not (eqb_ℤ a b)")
        for o,(inv,ans,pf) in P.items():
            ws=W[o,t]; c=state(ws,"cmp"); m=o in("eq","ne")
            add("Comparison",mk(o,t,f"ap₂ (λ m n. cond (cond_holds {inv} (compared m n)) 0 1 % 2 ^ 64) hm hn ∙ flag_value _ ({ans}) v ({pf}) gives",opnds(t,c,m)))
        # three_way
        ws=W["three_way",t]; c=state(ws,"cmp"); i1,i2=P["gt"],P["lt"]
        ex=opnds(t,c)+[f"let h1 : cond_holds {i1[0]} (compared (x {c} 0 % 2 ^ 64) (x {c} 1 % 2 ^ 64)) ≡ not (ltb_ℤ b a) = ap₂ (λ m n. cond_holds {i1[0]} (compared m n)) hm hn ∙ {i1[2]} in",
                       f"let h2 : cond_holds {i2[0]} (compared (x {c} 0 % 2 ^ 64) (x {c} 1 % 2 ^ 64)) ≡ not (ltb_ℤ a b) = ap₂ (λ m n. cond_holds {i2[0]} (compared m n)) hm hn ∙ {i2[2]} in"]
        add("Comparison",mk("three_way",t,"three_way_value a b _ _ h1 h2 ∙ ap encoded_some gives",ex))
        # min, max
        w=BITS[t]
        for o,cc,lem,tst in (("min","lt" if s else "cc","least","ltb_ℤ a b"),("max","gt" if s else "hi","greatest","ltb_ℤ b a")):
            ws=W[o+":strict",t]; c=state(ws,"cmp")
            q={"lt":f"is_lt a b {fa} {fb}","gt":f"is_gt a b {fa} {fb}","hi":f"is_hi a b {fa} {fb}","cc":f"is_cc {F} ∙ ap not (is_cs a b {fa} {fb}) ∙ ap not (not_ltb a b) ∙ sym (not_not (ltb_ℤ a b))"}[cc]
            ex=opnds(t,c)+[f"let chosen : cond_holds {cc} (compared (x {c} 0 % 2 ^ 64) (x {c} 1 % 2 ^ 64)) ≡ {tst} = ap₂ (λ m n. cond_holds {cc} (compared m n)) hm hn ∙ {q} in",
                f"let low_a = low_operand_{w} (x {c} 0) a hm in",f"let low_b = low_operand_{w} (x {c} 1) b hn in"]
            add("Choose",mk(o+":strict",t,f"fold_{w} _ _ (ap (λ c. cond c (x {c} 0) (x {c} 1) % 2 ^ {w}) chosen ∙ {lem} {t} (x {c} 0) (x {c} 1) a b low_a low_b ∙ ap encoded_some gives)",ex))
    # ---- shifts
    for t in BITS:
        w=BITS[t]; s=t[0]=="i"
        for m in ("strict","wrapping"):
            for o in ("shl","shr"):
                ws=W[f"{o}:{m}",t]; ks=[desc(q)[0] for q in ws]; i=ks.index({"shl":"lslv","shr":"asrv" if s else "lsrv"}[o]); c=f"c{i}"
                ex=[f"let few : modulo b {w} < {w} = modulo-lt {w} omega b in",
                    f"let amount : x {c} 1 % 2 ^ 64 ≡ modulo b {w} = masked_amount_{w} _ b (amount_{w} right (x cpu 1) b held_b) in"]
                if o=="shl":
                    ex.append(f"let low : x {c} 0 % 2 ^ 64 % 2 ^ {w} ≡ x cpu 0 % 2 ^ {w} = omega in")
                    val=f"fold_{w} _ _ (shl_{w} (x {c} 0 % 2 ^ 64) (x {c} 1 % 2 ^ 64) (x cpu 0) (modulo b {w}) low amount few ∙ sym (shl_bits {m} {t} (x cpu 0) a b v held_a gives))"
                else:
                    fn="shift_asr" if s else "shift_lsr"; lm=f"{'asr_word' if s else 'lsr_int'} a (modulo b {w}) {wide(t)[0]} (omega only few)"
                    ex.append(opnds(t,c)[0])
                    val=f"fold_{w} _ _ (ap₂ (λ m n. {fn} 64 m n % 2 ^ {w}) hm amount ∙ ap (λ n. n % 2 ^ {w}) ({lm}) ∙ low_word_{w} (floor_div a (2 ^ modulo b {w})) ∙ sym (shr_bits {m} {t} a b v gives))"
                add("Shifts",mk(f"{o}:{m}",t,val,ex,True))
    # ---- saturation
    for t in BITS:
        w=BITS[t]; s=t[0]=="i"
        if w==64: continue
        for o,(_,_,sy) in KIND.items():
            if not s and o=="sub": continue
            ws=W[f"{o}:saturating",t]; ks=[desc(q)[0] for q in ws]; i=2; c="c2"; reg=0 if s else 2
            ex=opnds(t,c)+[f"let exact = word_{o} (x {c} 0) (x {c} 1) a b hm hn in",f"let fit = fits_{o}_{t} a b fit_a fit_b in"]
            body={"add":f"x {c} 0 + x {c} 1","mul":f"x {c} 0 % 2 ^ 64 * (x {c} 1 % 2 ^ 64)","sub":f"x {c} 0 % 2 ^ 64 + (2 ^ 64 - x {c} 1 % 2 ^ 64)"}[o]
            add("Saturation",mk(f"{o}:saturating",t,f"clamped_{t} (({body}) % 2 ^ 64) (a {sy} b) exact fit ∙ ap encoded_some gives",ex))
    # ---- division and remainder: the branch skips the jump to the panic routine
    for t in BITS:
        w=BITS[t]; sg=t[0]=="i"; fa,fb=wide(t); c="cpu" if w==64 else "c2"; big="i64" if sg else "u64"
        fn,lm=("sdiv_op","sdiv_word") if sg else ("udiv_op","udiv_word")
        for m in ("strict","wrapping","saturating"):
            if m!="saturating":
                def dec(i,cn,t=t,m=m): return (opnds(t,c)+[f"let nonzero = divisor {m} {t} a b v gives in"],f"(ap (λ n. not (eqb n 0)) hn ∙ nonzero_{big} b {fb} nonzero)")
                add("Division",mk(f"div:{m}",t,f"fold_{w} _ _ (ap₂ (λ m n. {fn} 64 m n % 2 ^ {w}) hm hn ∙ ap (λ n. n % 2 ^ {w}) ({lm} a b {fa} {fb} nonzero) ∙ low_word_{w} (a /ℤ b) ∙ sym (encoded-{m} {t} (a /ℤ b) v (quotient_result {m} {t} a b v gives)))",[],False,dec))
            else:
                def dec(i,cn,t=t,m=m): return (opnds(t,c)+[f"let nonzero = divisor {m} {t} a b v gives in"],f"(ap (λ n. not (eqb n 0)) hn ∙ nonzero_{big} b {fb} nonzero)")
                ends=f"ap encoded_some (quotient_result {m} {t} a b v gives)"
                quot=f"ap₂ ({fn} 64) hm hn ∙ {lm} a b {fa} {fb} nonzero"
                if sg:
                    ws=W[f"div:{m}",t]; at=[desc(q)[0] for q in ws].index("sdivv")+1; r=9 if w==64 else 0
                    ex=[f"let quot : x c{at} {r} % 2 ^ 64 ≡ word_of (a /ℤ b) = reduced ({quot}) in"]
                    law=f"saturated_quotient_{t}"
                    if w==64:
                        m_,n_,q_=f"(x {c} 0 % 2 ^ 64)",f"(x {c} 1 % 2 ^ 64)",f"(x c{at} 9 % 2 ^ 64)"
                        ex+=[f"let both : x c{at+1} 10 % 2 ^ 64 ≡ bit_and {m_} {n_} = omega only (bit_and-le_left {m_} {n_}) in",
                             f"let all = ap (λ k. bit_and k {q_}) both in",
                             f"let top : x c{at+3} 10 % 2 ^ 64 ≡ bit_and (bit_and {m_} {n_}) {q_} / 2 ^ 63 = omega only (all, bit_and-le_left (bit_and {m_} {n_}) {q_}, bit_and-le_left {m_} {n_}) in"]
                        value=f"omega only (top, {law} {m_} {n_} {q_} a b hm hn quot fit_a fit_b ∙ {ends})"
                    else:
                        ex.append(f"let limited = {law} (x c{at} 0 % 2 ^ 64) a b fit_a quot ∙ {ends} in")
                        value="grind_qf only limited"
                else:
                    ex=[]; value=f"fold_{w} _ _ (ap (λ n. n % 2 ^ {w}) ({quot}) ∙ low_word_{w} (a /ℤ b) ∙ sym (clamp_fits {t} (a /ℤ b) (quotient_fits_{t} a b fit_a fit_b)) ∙ {ends})"
                add("Division",mk(f"div:{m}",t,value,ex,False,dec))
            def dec(i,cn,t=t,m=m): return (opnds(t,c)+[f"let result = rem_result {m} {t} a b v gives in"],f"(ap (λ n. not (eqb n 0)) hn ∙ nonzero_{big} b {fb} result.0)")
            ex=[f"let quot : {fn} 64 (x {c} 0 % 2 ^ 64) (x {c} 1 % 2 ^ 64) % 2 ^ 64 % 2 ^ 64 ≡ word_of (a /ℤ b) = reduced (ap₂ ({fn} 64) hm hn ∙ {lm} a b {fa} {fb} result.0) in",
                f"let whole = ap₂ (λ q n. msub_op 64 q n (x {c} 0 % 2 ^ 64)) quot hn ∙ ap (λ m. msub_op 64 (word_of (a /ℤ b)) (word_of b) m) hm ∙ msub_word a b (a /ℤ b) ∙ ap word_of (sym (remainder a b)) in"]
            add("Division",mk(f"rem:{m}",t,f"fold_{w} _ _ (ap (λ n. n % 2 ^ {w}) whole ∙ low_word_{w} (a %ℤ b) ∙ sym result.1)",ex,False,dec))
    # ---- saturation that the flags or the high half decide
    for w in (8,16,32,64):
        t=f"u{w}"; c="cpu" if w==64 else "c2"
        add("Saturation",mk("sub:saturating",t,f"ap₂ (λ m n. cond (cond_holds cs (compared m n)) ((m + (2 ^ 64 - n)) % 2 ^ 64) 0 % 2 ^ 64) hm hn ∙ sub_{t} a b fit_a fit_b ∙ ap encoded_some gives",opnds(t,c)))
    add("Saturation",mk("add:saturating","u64","(let sum : (x cpu 0 + x cpu 1) % 2 ^ 64 ≡ (x cpu 0 % 2 ^ 64 + x cpu 1 % 2 ^ 64) % 2 ^ 64 = omega in ap (λ s. cond (cond_holds cs (add_with_carry 64 (x cpu 0 % 2 ^ 64) (x cpu 1 % 2 ^ 64) false).1) (2 ^ 64 - 1) s % 2 ^ 64) sum) ∙ ap₂ (λ m n. cond (cond_holds cs (add_with_carry 64 m n false).1) (2 ^ 64 - 1) ((m + n) % 2 ^ 64) % 2 ^ 64) hm hn ∙ add_u64 a b fit_a fit_b ∙ ap encoded_some gives",opnds("u64","cpu")))
    add("Saturation",mk("mul:saturating","u64","ap₂ (λ m n. cond (cond_holds eq (compared (umulh_op m n % 2 ^ 64 % 2 ^ 64) 0)) (m * n % 2 ^ 64) (2 ^ 64 - 1) % 2 ^ 64) hm hn ∙ mul_u64 a b fit_a fit_b ∙ ap encoded_some gives",opnds("u64","cpu")))
    for o,fl,sy in (("add","cond_holds vc (add_with_carry 64 m n false).1","+ℤ"),("sub","cond_holds vc (compared m n)","-ℤ"),("mul",None,"*ℤ")):
        flag=f"sym (ap₂ (λ m n. {fl}) hm hn ∙ vc_{o} a b fit_a fit_b)" if fl else "sym (mul_flag (x cpu 0) (x cpu 1) a b hm hn fit_a fit_b)"
        def fin(tags,o=o,sy=sy,flag=flag):
            fit=f"let fit = {flag} ∙ taken in"
            if tags[0]: return ([fit],f"word_{o} (x cpu 0) (x cpu 1) a b hm hn ∙ sym (clamp_fits i64 (a {sy} b) fit) ∙ ap encoded_some gives")
            lo,hi=("(2 ^ 63 - 1)","(2 ^ 63)")
            if o=="sub": lo,hi=hi,lo
            if o=="mul": e=f"ap₂ (λ m n. cond (cond_holds ge (compared (bit_xor m n % 2 ^ 64 % 2 ^ 64) 0)) {lo} {hi} % 2 ^ 64 % 2 ^ 64) hm hn"
            else: e=f"ap (λ n. cond (cond_holds ge (compared n 0)) {lo} {hi} % 2 ^ 64 % 2 ^ 64) hn"
            return ([fit],f"{e} ∙ {o}_over a b fit_a fit_b fit ∙ ap encoded_some gives")
        add("Saturation",mk(f"{o}:saturating","i64",fin,(),False,lambda i,cn:(opnds("i64","cpu"),"split")))
    # ---- rotation
    LOG={8:3,16:4,32:5,64:6}
    for t in BITS:
        w=BITS[t]
        for o in ("rotate_left","rotate_right"):
            ws=W[o,t]; left=o=="rotate_left"; ks=[desc(q)[0] for q in ws]; base=0 if w==64 else 1
            A_=f"(to_bits {t} a)"; n_=f"(modulo b {w})"; sem=f"{'left' if left else 'right'}_bits {t} a b v gives"
            c0="cpu" if base==0 else "c1"; ca=f"c{base+2}"
            pre=[f"let few : modulo b {w} < {w} = modulo-lt {w} omega b in",f"let a_small : {A_} < 2 ^ {w} = to_bits-lt {t} a in",
                 f"let amount : x {ca} 1 % 2 ^ 64 ≡ modulo b {w} = masked_amount_{w} _ b (amount_{w} right (x cpu 1) b held_b) in",
                 f"let hx : x {ca} 0 % 2 ^ 64 ≡ {A_} = omega only held_a in"]
            def back(i_sub,i_and): # X2 after `sub`, and after `and`
                r=[f"let less : x c{i_sub} 2 % 2 ^ 64 ≡ {w} - modulo b {w} = omega only (amount, few) in"]
                if i_and: r.append(f"let back : x c{i_and} 2 % 2 ^ 64 ≡ ({w} - modulo b {w}) % {w} = omega (bit_and-two-pow-sub-one {LOG[w]} (x c{i_sub} 2 % 2 ^ 64), less) in")
                return r
            k_=f"(({w} - modulo b {w}) % {w})"
            if w>=32:
                ex=list(pre)
                if left:
                    ex+=back(base+4,base+6); ex.append(f"let k_few : {k_} < {w} = omega in"); r=f"(x c{base+6} 2 % 2 ^ {w})"; e="back"; K=k_
                else: r=f"(x {ca} 1 % 2 ^ {w})"; e="amount"; K=n_; ex.append(f"let k_few = few in")
                ex+= [f"let hk : {r[1:-1]} ≡ {K} = omega only ({e}, k_few) in",f"let hn : x {ca} 0 % 2 ^ {w} ≡ {A_} = omega only (hx, a_small) in",
                      f"let small = turned-lt {w} {A_} {K} a_small (omega only k_few) in"]
                mods=" % 2 ^ 64"
                val=f"ap₂ (λ m j. shift_ror {w} m j % 2 ^ 64) hn hk ∙ ap (λ m. m % 2 ^ 64) (ror_turns {w} {A_} {K} a_small k_few) ∙ omega only small ∙ sym ({sem})"
                val=f"ap₂ (λ m j. shift_ror {w} m j % 2 ^ 64) hn hk ∙ ap (λ m. m % 2 ^ 64) (ror_turns {w} {A_} {K} a_small k_few) ∙ whole ∙ sym ({sem})"
                ex.append(f"let whole : turned {w} {A_} {K} % 2 ^ 64 ≡ turned {w} {A_} {K} = omega only small in")
                add("Rotation",mk(o,t,val,ex,True))
            else:
                if left: pre+=back(base+4,base+6)
                def dec(i,cn,pre=pre): return (pre,"split")
                def fin(tags,left=left,w=w,t=t,A_=A_,sem=sem,ca=ca,back=back,k_=k_):
                    if tags[0]:
                        z=f"let none_ : modulo b {w} ≡ 0 = sym amount ∙ zero_of _ taken in"
                        k0=f"let k0 : {k_} ≡ 0 = omega only none_ in" if left else "let k0 = none_ in"
                        K=k_ if left else f"(modulo b {w})"
                        return ([z,k0,f"let low : x {ca} 0 % 2 ^ {w} % 2 ^ 64 ≡ {A_} = omega only (hx, a_small) in"],f"low ∙ sym (turned_by_zero {w} {A_} {K} k0) ∙ sym ({sem})")
                    ex=[f"let some_ : 0 < modulo b {w} = not_zero_of _ _ amount taken in"]
                    if left:
                        ex+=[f"let k = {k_} in",f"let k_is : k ≡ {w} - modulo b {w} = omega only (some_, few) in",f"let up : modulo b {w} ≡ {w} - k = omega only (k_is, few) in",
                             f"let whole = joined {w} {A_} k omega a_small (omega only (k_is, few)) (omega only (k_is, some_)) in"]
                        code=f"ap₂ (λ m i. bit_or (shift_lsl 64 m i % 2 ^ 64 % 2 ^ 64) (shift_lsr 64 m (x c7 2 % 2 ^ 64) % 2 ^ 64 % 2 ^ 64) % 2 ^ {w}) hx (amount ∙ up) ∙ ap (λ j. bit_or (shift_lsl 64 {A_} ({w} - k) % 2 ^ 64 % 2 ^ 64) (shift_lsr 64 {A_} j % 2 ^ 64 % 2 ^ 64) % 2 ^ {w}) back ∙ whole"
                    else:
                        ex+=back(6,None)+[f"let k = modulo b {w} in",f"let whole = joined {w} {A_} k omega a_small some_ few in"]
                        code=f"ap₂ (λ m i. bit_or (shift_lsr 64 m i % 2 ^ 64 % 2 ^ 64) (shift_lsl 64 m (x c6 2 % 2 ^ 64) % 2 ^ 64 % 2 ^ 64) % 2 ^ {w}) hx amount ∙ ap (λ j. bit_or (shift_lsr 64 {A_} k % 2 ^ 64 % 2 ^ 64) (shift_lsl 64 {A_} j % 2 ^ 64 % 2 ^ 64) % 2 ^ {w}) less ∙ ap (λ m. m % 2 ^ {w}) (bit_or_comm _ _) ∙ whole"
                    return (ex,f"fold_{w} _ _ ({code} ∙ sym ({sem}))")
                add("Rotation",mk(o,t,fin,(),True,dec))
    PRE={}
    sat=""
    for t in ("i8","i16","i32","u8","u16","u32"):
        for o,(_,_,sy) in KIND.items():
            if t[0]=="u" and o=="sub": continue
            sat+=f"fits_{o}_{t} : (a b : ℤ) → fits {t} a ≡ true → fits {t} b ≡ true → fits {t[0]}64 (a {sy} b) ≡ true\n"
            for p in ("(pos a)","(negsuc a)"):
                for q in ("(pos b)","(negsuc b)"): sat+=f"fits_{o}_{t} {p} {q} fit_a fit_b = {'grind' if o=='mul' else 'grind_qf'}\n"
            sat+="\n"
    PRE["Saturation"]=sat
    DOC={"Arithmetic":"Addition, subtraction and multiplication, strict and wrapping.","Logic":"The bitwise operations.","Comparison":"Comparisons, whose result is a `bool` or an `i8`.","Choose":"Minimum and maximum.","Shifts":"Shifts, by an amount of any integer type.","Saturation":"Saturating addition, subtraction and multiplication.","Rotation":"Rotations, by an amount of any integer type.","Division":"Division and remainder. A division by zero, which these rule out, jumps to the panic routine."}
    NAMES={
    "Prim.Native.Nat":"bit_and bit_or bit_xor ℕ ◌%◌ ◌*◌ ◌+◌ ◌-◌ ◌/◌ ◌<◌ ◌^◌",
    "Arm64Ops.Bitwise":"amount_8 amount_16 amount_32 amount_64 and_bits asr_word nand_bits or_bits shl_bits shr_bits xor_bits",
    "Arm64Ops.Choice":"greatest least",
    "Arm64Ops.Run":"jump put set_flags skip x","Arm64Ops.Spec":"Correct arrived by_cases encoded fetch_at step",
    "Arm64Ops.Values":"difference_bits encoded-strict encoded-wrapping encoded_some product_bits sum_bits to_bits-lt","native.Bits":"bit_and-le_left bit_and-two-pow-sub-one bit_or_comm",
    "RattleArm64.Words":"add_with_carry al cc mi nv pl vc vs cond_holds cs eq ge gt hi le ls lt ne msub_op sdiv_op udiv_op umulh_op sbfm_op smulh_op ubfm_op shift_asr shift_lsl shift_lsr shift_ror sign_extend sub_with_borrow trunc",
    "RattleIntegers.Integer":"eqb_ℤ floor_div leb_ℤ ltb_ℤ modulo negsuc pos ℤ ◌*ℤ◌ ◌+ℤ◌ ◌-ℤ◌ ◌/ℤ◌ ◌%ℤ◌",
    "RattleIntegers.Proofs.Modulo":"modulo-lt","RattleLanguage.Syntax":"IntTy i16 i32 i64 i8 saturating strict u16 u32 u64 u8 wrapping",
    "RattleLanguage.Value":"fits to_bits","native.Nat":"mul-mod","std.Bool":"cond false not true","std.List":"[] ◌∷◌","std.Option":"some","native.Bool":"eqb","std.Path":"ap ap₂ refl sym ◌∙◌ ◌≡◌"}
    def names_in(body):
        toks=set(re.findall(r"[^\s(){}\[\],;]+",body)); out=[]
        for f_,pre in (("src/Facts.antt","Arm64Ops.Facts"),("src/Wide.antt","Arm64Ops.Wide"),("src/High.antt","Arm64Ops.High"),("src/Rotate.antt","Arm64Ops.Rotate"),("src/Order.antt","Arm64Ops.Order"),("src/Quotients.antt","Arm64Ops.Quotients"),("src/Instructions.antt","Arm64Ops.Instructions")):
            NAMES[pre]=" ".join(re.findall(r"^ *(?:abbrev |unfoldable )?pub ([^\s:]+) :",open(f_).read(),re.M))
        for mod_,ns in sorted(NAMES.items()):
            u=[n for n in ns.split() if (n in toks) or ("◌" in n and n.strip("◌") in toks and not(n=="◌∷◌"))]
            if mod_=="std.List": u=["[]","◌∷◌"]
            if u: out.append(f"from {mod_} use {', '.join(u)}")
        return "\n".join(out)+"\nuse RattleLanguage.Syntax as S\n"
    for g,bs in G.items():
        body=PRE.get(g,"")+"\n".join(bs)
        open(f"src/{g}.antt","w").write(f"-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n\n-- {DOC[g]}\n-- Written by `extract/extract.py` from the words that the emitter gave.\n\n{names_in(body)}\n{body}")
    lib="Run Counts Bytes Instructions Spec Results Blocks Values Order Bitwise Choice Facts Wide High Rotate Quotients OneOperand Narrowing TwoResults Long LongShift LongProduct LongQuotient Carryless FloatValues FloatSigns RoundTrip FloatCasts Patterns Grid Units Remainders Segments LongFloats FloatRemainder Atomic AtomicResults LongNarrowing FloatBits FloatToLong".split()+list(G)+others
    open("src/Lib.antt","w").write("-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n\n-- The ARM64 backend's scalar operations, proved against the language's semantics.\n\n"+"".join(f"pub mod {m}\n" for m in lib))

