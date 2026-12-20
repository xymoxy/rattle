# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes the words and the proof of an emitter of `ops.rt` from the facts that the prover prints.

For each arm of the emitter's `match`, the facts say which words are emitted, in which order, and
under which conditions (`if` nodes). From them this file writes

- the list of words as a function of the operation and the type (`specs/Arms.antt`), and
- the proof that the emitter appends this list (`proofs/Binary.antt`),

so the two always have the shape of the code. That the list is right is not claimed here: it is
what Stage 1 says, and `specs/Bridge.antt` holds the type checker to it for each type.
"""

import re

import shape

ITYS = {"u8": (False, 8), "u16": (False, 16), "u32": (False, 32), "u64": (False, 64),
        "i8": (True, 8), "i16": (True, 16), "i32": (True, 32), "i64": (True, 64)}
MODES = ["Strict", "Wrapping", "Saturating", "AnyNan"]


class Unsupported(Exception):
    pass


# ---- reading facts

def split_top(s):
    """`a = 1, b = x.y` -> {a: 1, b: x.y}."""
    out = {}
    for part in s.split(", "):
        if " = " in part:
            k, v = part.split(" = ", 1)
            out[k.strip()] = v.strip()
    return out


def where_of(text):
    i = text.find("⟧ where ")
    if i < 0:
        return {}
    s = text[i + len("⟧ where "):]
    s = re.sub(r"\w+ = \{[^{}]*\}, ?", "", s)
    m = re.search(r"; range|; \}", s)
    s = s[: m.start()] if m else s
    return split_top(s)


class Scope:
    def __init__(self, prefix, nodes):
        self.prefix = prefix
        self.by_name = {}
        for n in nodes:
            self.by_name[n.name] = n


class Gen:
    """Generates the proof of one arm of a function from its facts."""

    def __init__(self, top_scope, hpy=None, hh=None, op_pat=None):
        self.scopes = [top_scope]
        self.counter = 0
        self.path = []        # [(spec bool, polarity, proof that it holds, with ⟪w⟫ for the way)]
        self.hpy = hpy        # Python: (signed, bits) -> is the arm handled for this type
        self.hh = hh          # proof that the operation is handled for the type
        self.op_pat = op_pat  # the pattern of the operation, for the lemmas of absurd ways
        self.lemmas = []

    # -- names
    def lookup(self, name):
        for sc in reversed(self.scopes):
            if name in sc.by_name:
                return f"{sc.prefix}.{name}", sc.by_name[name]
        raise Unsupported(f"unknown fact `{name}`")

    def buf(self, expr):
        base, _, rest = expr.partition(".")
        acc, _ = self.lookup(base)
        return acc + ("." + rest if rest else "")

    def fresh(self):
        self.counter += 1
        return f"w{self.counter}"

    # -- values
    def value(self, text):
        """(spec text, proof of `raw ≡ spec` or None, raw text) of an argument printed in a `where`."""
        text = text.strip()
        if re.fullmatch(r"\d+", text):
            return text, None, text
        m = re.fullmatch(r"Width-make-(\w+)", text)
        if m:
            return f"Width.{m.group(1)}", None, f"Width.{m.group(1)}"
        m = re.fullmatch(r"Cond-make-(\w+)", text)
        if m:
            return f"Cond.{m.group(1)}", None, f"Cond.{m.group(1)}"
        if text == "args.ity":
            return "⟪ity⟫", None, "⟪ity⟫"
        if text in ("true", "false"):
            return text, None, text
        m = re.fullmatch(r"([\w!-]+)\.(result|c|value)", text)
        if not m:
            raise Unsupported(f"argument `{text}`")
        acc, node = self.lookup(m.group(1))
        raw = f"{acc}.{m.group(2)}"
        name = m.group(1)
        if node.is_branch and re.search(r"\b(c|value) : Cond-Value", node.text):
            return self.cond_value(acc, node, raw)
        if re.match(r"signed_max", name):
            return "(signed_max_spec ⟪ity⟫)", f"{acc}.ensures.value", raw
        if re.match(r"signed_min", name):
            return "(signed_min_spec ⟪ity⟫)", f"{acc}.ensures.value", raw
        if re.match(r"unsigned_max", name):
            return "(unsigned_max_spec ⟪ity⟫)", f"{acc}.ensures.value", raw
        if re.match(r"int_bits-bits", name):
            return "(bits_spec ⟪ity⟫)", f"({acc}.ensures.value ∙ bits_agree ⟪ity⟫)", raw
        if re.match(r"is_int_signed-signed", name):
            return "(is_signed_spec ⟪ity⟫)", f"({acc}.ensures.value ∙ signed_agree ⟪ity⟫)", raw
        if re.match(r"wrapping_sub", name):
            w = where_of(node.text)
            a, pa, _ = self.value(w["self"])
            b, pb, _ = self.value(w["other"])
            if re.fullmatch(r"\d+", a) and b == "(bits_spec ⟪ity⟫)":
                lt = [n for sc in self.scopes for n in sc.by_name.values() if re.fullmatch(r"int_bits-bits\.result < \d+", re.search(r"is : (.*?);", n.text).group(1) if re.search(r"is : (.*?);", n.text) else "")]
                if not lt:
                    raise Unsupported("wrapping_sub without a bound")
                lacc, _ = self.lookup(lt[-1].name)
                hb = "(known.int_bits-bits.ensures.value ∙ bits_agree ⟪ity⟫)"
                return (f"({a} - (bits_spec ⟪ity⟫))",
                        f"(let hle : {a} - (bits_spec ⟪ity⟫) ≡ {a} - (bits_spec ⟪ity⟫) = refl in "
                        f"let hx = {acc}.ensures.exact (omega only ({lacc}.is, {hb})) in omega only (hx, {hb}))", raw)
            if a != "(bits_spec ⟪ity⟫)" or not re.fullmatch(r"\d+", b):
                raise Unsupported(f"wrapping_sub {w}")
            return (f"((bits_spec ⟪ity⟫) - {b})",
                    f"(wsub_eq {acc}.result known.int_bits-bits.result (bits_spec ⟪ity⟫) {b} {acc}.ensures.exact {pa} (bits_ge8 ⟪ity⟫) omega)", raw)
        if re.match(r"wrapping_shl", name):
            w = where_of(node.text)
            a, _, _ = self.value(w["self"])
            b, pb, _ = self.value(w["amount"])
            if a != "1" or b != "(bits_spec ⟪ity⟫)":
                raise Unsupported(f"wrapping_shl {w}")
            lt = [n for sc in self.scopes for n in sc.by_name.values() if re.fullmatch(r"int_bits-bits\.result < \d+", re.search(r"is : (.*?);", n.text).group(1) if re.search(r"is : (.*?);", n.text) else "")]
            if not lt:
                raise Unsupported("wrapping_shl without a bound")
            lacc, _ = self.lookup(lt[-1].name)
            hb = "(known.int_bits-bits.ensures.value ∙ bits_agree ⟪ity⟫)"
            return (f"(2 ^ (bits_spec ⟪ity⟫))",
                    f"(wshl_eq {acc}.result known.int_bits-bits.result ⟪ity⟫ {acc}.ensures.value {pb} (omega only ({lacc}.is, {hb})))", raw)
        raise Unsupported(f"value fact `{name}`")

    def cond_value(self, acc, node, raw):
        """A `Cond` chosen by an `if`: `cond C Lt Lo`."""
        (p1, ch1), (p2, ch2) = node.alts
        c1 = [c for c in ch1 if c.name.startswith("if-")][0]
        cs, _hc = self.cond_of(ch1, c1)
        v1 = [c for c in ch1 if c.name == "c-is" or c.name == "value-is"][0]
        v2 = [c for c in ch2 if c.name == "c-is" or c.name == "value-is"][0]
        k1 = re.search(r"Cond-make-(\w+)", v1.text).group(1)
        k2 = re.search(r"Cond-make-(\w+)", v2.text).group(1)
        spec = f"(cond ({cs}) Cond.{k1} Cond.{k2})"
        _, hc1 = self.cond_proof(acc, node, 0)
        _, hc2 = self.cond_proof(acc, node, 1)
        fld = "c-is" if v1.name == "c-is" else "value-is"
        proof = (f"(elim {acc}.branch [ {p1} ↦ {fld_acc('a', fld)} ∙ ap (λ s. cond s Cond.{k1} Cond.{k2}) (sym ({hc1.replace('⟪w⟫', 'a')}))"
                 f" | {p2} ↦ {fld_acc('b', fld)} ∙ ap (λ s. cond s Cond.{k1} Cond.{k2}) (sym ({hc2.replace('⟪w⟫', 'b')})) ])")
        proof = proof.replace(f"{p1} ↦", f"{p1.replace('way', 'a')} ↦").replace(f"{p2} ↦", f"{p2.replace('way', 'b')} ↦")
        return spec, proof, raw

    # -- conditions
    def cond_of(self, children, fact):
        """The condition of the first way of an `if`: (spec bool, how it was written)."""
        m = re.search(r"is : (.*?);", fact.text)
        t = m.group(1)
        if re.fullmatch(r"is_int_signed-signed\.result ≡ true", t):
            return "is_signed_spec ⟪ity⟫", "signed"
        m = re.fullmatch(r"int_bits-bits\.result < (\d+)", t)
        if m:
            return f"ltb (bits_spec ⟪ity⟫) {m.group(1)}", "lt"
        m = re.fullmatch(r"int_bits-bits\.result ≡ (\d+)", t)
        if m:
            return f"eqb (bits_spec ⟪ity⟫) {m.group(1)}", "eq"
        raise Unsupported(f"condition `{t}`")

    def cond_proof(self, acc, node, way):
        """(spec bool C, proof that C ≡ true in way 0, or C ≡ false in way 1); `⟪w⟫` stands for the way."""
        (p1, ch1), (p2, ch2) = node.alts
        c1 = [c for c in ch1 if c.name.startswith("if-")][0]
        cs, kind = self.cond_of(ch1, c1)
        children = (ch1, ch2)[way]
        fact = [c for c in children if c.name.startswith("if-")][0]
        ref = f"⟪w⟫.{fact.name}.is"
        hb = "(known.int_bits-bits.ensures.value ∙ bits_agree ⟪ity⟫)"
        hs = "(known.is_int_signed-signed.ensures.value ∙ signed_agree ⟪ity⟫)"
        if kind == "signed":
            return cs, f"(sym {hs} ∙ {ref})"
        if kind in ("lt", "eq"):
            return cs, f"(let hc : {cs} ≡ {'true' if way == 0 else 'false'} = grind_qf only ({ref}, {hb}) in hc)"
        raise Unsupported(kind)

    def ends(self, t):
        m = re.search(r"\w+ = \{ old = ([^;]+); new = ([^;]+); \}", t)
        if m:
            return self.buf(m.group(1)), self.buf(m.group(2))
        if re.search(r"\w+ = args\.b[,;]", t):
            return self.buf("args.b.old"), self.buf("args.b.new")
        raise Unsupported(f"buffers of `{t[:60]}`")

    # -- steps
    def step(self, node):
        """(old, new, ws, proof) if `node` is a step that appends words, else None."""
        t = node.text
        if "self.new.words ≡ self.old.words ++ [ insn ]" in t:
            old, new = self.ends(t)
            wname = re.search(r"insn = ([\w!-]+)\.result", t).group(1)
            wacc, wnode = self.lookup(wname)
            fn, spec_args, proofs = self.word(wnode)
            acc, _ = self.lookup(node.name)
            raw = f"[ {fn} {' '.join(r for _, _, r in spec_args)} ]"
            ws = f"[ {fn} {' '.join(s for s, _, _ in spec_args)} ]"
            proof = f"(subst (λ r. EmitsWords {old} {new} [ r ]) {wacc}.ensures.word {acc}.ensures.value)"
            proof = self.rewrite(proof, f"EmitsWords {old} {new}", lambda args: f"[ {fn} {args} ]", spec_args)
            return old, new, ws, proof
        m = re.search(r"specs\.EmitsWords b\.old b\.new \(specs\.(mask|extend)_words rd rn ity\)", t)
        if m:
            w = where_of(t)
            old, new = self.ends(t)
            acc, _ = self.lookup(node.name)
            ws = f"{m.group(1)}_words {w['rd']} {w['rn']} ⟪ity⟫"
            return old, new, ws, f"{acc}.ensures.value"
        if "specs.EmitsLoadImm self.old self.new rd val" in t:
            w = where_of(t)
            old, new = self.ends(t)
            acc, _ = self.lookup(node.name)
            vs, vp, vr = self.value(w["val"])
            proof = f"(load_imm_emits {old} {new} {w['rd']} {vr} {acc}.ensures.value {acc}.ensures.words)"
            if vp:
                proof = f"(subst (λ v. EmitsWords {old} {new} (imm_words {w['rd']} v)) {vp} {proof})"
            return old, new, f"imm_words {w['rd']} {vs}", proof
        if any(k in t for k in ("EmittedBranch", "self.new.labels ≡ self.old.labels ++ [ none ]", "LabelBound", "self.new.after_label ≡ length self.old.words", "EmitsBranchTo")):
            raise Unsupported(f"label step `{node.name}`")
        return None

    def word(self, node):
        t = node.text
        m = re.search(r"words\.(w_\w+)((?: \w+)*)⟧", t)
        if not m:
            raise Unsupported(f"no word for `{node.name}`")
        fn, params = m.group(1), m.group(2).split()
        w = where_of(t)
        spec_args = []
        for p in params:
            spec_args.append(self.value(w[p]) if p in w else self.value("0"))
            spec_args[-1] = (spec_args[-1][0], spec_args[-1][1], spec_args[-1][2])
        return fn, spec_args, None

    def rewrite(self, proof, prefix, mk, spec_args):
        """Replaces the raw arguments of a word by their spec, one at a time."""
        cur = [r for _, _, r in spec_args]
        for i, (s, p, r) in enumerate(spec_args):
            if p is None or r == s:
                continue
            before = list(cur)
            lam_args = list(cur)
            lam_args[i] = "v"
            proof = f"(subst (λ v. {prefix} {mk(' '.join(lam_args))}) {p} {proof})"
            cur[i] = s
        return proof

    # -- blocks
    def block(self, children, start):
        """[(old, new, ws, proof)] of the steps in `children`, in order, from buffer `start`."""
        steps = []
        cur = start
        for k, node in enumerate(children):
            if node.is_branch:
                if re.search(r"\b(c|value) : Cond-Value", node.text):
                    continue
                st = self.branch(node, cur, last=(k == len(children) - 1 or all(
                    c.name.startswith(("end-", "ranges", "b-is")) for c in children[k + 1:])))
            else:
                st = self.step(node)
            if st is None:
                continue
            old, new, ws, proof = st
            if old != cur:
                raise Unsupported(f"step `{node.name}` starts at {old}, the last ended at {cur}")
            steps.append(st)
            cur = new
        return steps, cur

    def chain(self, steps, start):
        if not steps:
            return None, "[]", start
        old, new, ws, proof = steps[0]
        for old2, new2, ws2, proof2 in steps[1:]:
            proof = f"(emits_seq {start} {new} {new2} {proof} {proof2})"
            ws = f"({ws} ++ {ws2})"
            new = new2
        return proof, ws, new

    def nway(self, node, start, last):
        """A `match` on the bits: ways `in_8`, `in_16`, ... and a default one."""
        acc, _ = self.lookup(node.name)
        join = self.buf("args.b.new")
        if not last:
            raise Unsupported("match without join")
        hb = "(known.int_bits-bits.ensures.value ∙ bits_agree ⟪ity⟫)"
        n = len(node.alts)
        nums = [int(re.search(r"≡ (\d+)", ch[0].text).group(1)) for _, ch in node.alts[:-1]]
        conds = [f"eqb (bits_spec ⟪ity⟫) {m}" for m in nums]
        outs = []
        for k, (pat, ch) in enumerate(node.alts):
            var = self.fresh()
            self.scopes.append(Scope(var, ch))
            try:
                steps, end = self.block(ch, start)
                proof, ws, end = self.chain(steps, start)
                joined = self.close(ch, var, join, start, end, proof, ws)
            finally:
                self.scopes.pop()
            outs.append((pat.replace("way", var), ws, joined, var, ch))
        tails = [None] * n
        tails[n - 1] = outs[-1][1]
        for j in range(n - 2, -1, -1):
            tails[j] = f"cond ({conds[j]}) ({outs[j][1]}) ({tails[j + 1]})"
        spec = tails[0]

        def step(j, inner):
            return f"(subst (λ c. EmitsWords {start} {join} (cond c ({outs[j][1]}) ({tails[j + 1]}))) (sym {{h}}) {inner})"

        arms = []
        for k, (pat, ws, joined, var, ch) in enumerate(outs):
            def hyp(j, val):
                if k == n - 1:
                    sel = "0" if j == 0 else "1." * j + "0"
                    src = f"{var}.{ch[0].name}.is.{sel}"
                else:
                    src = f"{var}.{ch[0].name}.is"
                return f"(let hh : {conds[j]} ≡ {val} = grind_qf only ({src}, {hb}) in hh)"
            cur = f"({joined})"
            if k < n - 1:
                cur = step(k, cur).replace("{h}", hyp(k, "true"))
            for j in range(min(k, n - 1) - 1, -1, -1):
                cur = step(j, cur).replace("{h}", hyp(j, "false"))
            arms.append(f"{pat} ↦ {cur}")
        proof = f"(elim {acc}.branch [ {' | '.join(arms)} ])"
        return start, join, spec, proof

    def branch(self, node, start, last):
        if len(node.alts) > 2:
            return self.nway(node, start, last)
        acc, _ = self.lookup(node.name)
        join = None
        if re.search(r"\bb : CodeBuf-Value", node.text):
            join = f"{acc}.b"
        elif last:
            join = self.buf("args.b.new")
        else:
            raise Unsupported(f"branch `{node.name}` without join")
        (p1, ch1), (p2, ch2) = node.alts
        cs, _ = self.cond_proof(acc, node, 0)
        outs = []
        for way, (pat, ch) in enumerate(node.alts):
            var = self.fresh()
            cs_w, hc_w = self.cond_proof(acc, node, way)
            hc_here = hc_w.replace("⟪w⟫", var)
            entry = (cs_w, way == 0, hc_here)
            absurd = self.absurd_way(entry)
            if absurd:
                outs.append((pat.replace("way", var), "[]", absurd, var))
                continue
            self.path.append(entry)
            self.scopes.append(Scope(var, ch))
            try:
                steps, end = self.block(ch, start)
                proof, ws, end = self.chain(steps, start)
                joined = self.close(ch, var, join, start, end, proof, ws)
            finally:
                self.scopes.pop()
                self.path.pop()
            outs.append((pat.replace("way", var), ws, joined, var))
        wsA, wsB = outs[0][1], outs[1][1]
        spec = f"cond ({self.cond_proof(acc, node, 0)[0]}) ({wsA}) ({wsB})"
        arms = []
        for way, (pat, ws, joined, var) in enumerate(outs):
            cs, hc = self.cond_proof(acc, node, way)
            hc = hc.replace("⟪w⟫", var)
            arms.append(f"{pat} ↦ subst (λ c. EmitsWords {start} {join} (cond c ({wsA}) ({wsB}))) (sym {hc}) ({joined})")
        proof = f"(elim {acc}.branch [ {' | '.join(arms)} ])"
        return start, join, spec, proof

    @staticmethod
    def eval_cond(cs, signed, bits):
        if cs == "is_signed_spec ⟪ity⟫":
            return signed
        m = re.fullmatch(r"ltb \(bits_spec ⟪ity⟫\) (\d+)", cs)
        if m:
            return bits < int(m.group(1))
        m = re.fullmatch(r"eqb \(bits_spec ⟪ity⟫\) (\d+)", cs)
        if m:
            return bits == int(m.group(1))
        raise Unsupported(f"condition `{cs}`")

    def absurd_way(self, entry):
        """A proof of the way if the handled types never reach it, with the lemma that says so."""
        if self.hpy is None:
            return None
        path = self.path + [entry]
        for signed, bits in ITYS.values():
            if self.hpy(signed, bits) and all(self.eval_cond(c, signed, bits) == pol for c, pol, _ in path):
                return None
        name = f"abs_{len(self.lemmas)}_{self.op_pat_name()}"
        sigs = " → ".join(f"({c}) ≡ {'true' if pol else 'false'}" for c, pol, _ in path)
        lines = [f"{name} : (ity : IntTy) → handled_binary {self.op_pat} ity ≡ true → " + sigs + " → ⊥"]
        tn = {"u8": "U8", "u16": "U16", "u32": "U32", "u64": "U64", "i8": "I8", "i16": "I16", "i32": "I32", "i64": "I64"}
        hs = " ".join(f"h{k}" for k in range(len(path)))
        for t_, (signed, bits) in ITYS.items():
            if not self.hpy(signed, bits):
                lines.append(f"{name} IntTy.{tn[t_]} h {hs} = absurd (false≢true h)")
                continue
            for k, (c, pol, _) in enumerate(path):
                if self.eval_cond(c, signed, bits) != pol:
                    lines.append(f"{name} IntTy.{tn[t_]} h {hs} = absurd (false≢true {f'h{k}' if pol else f'(sym h{k})'})")
                    break
        for tn_ in ("U128", "I128"):
            lines.append(f"{name} IntTy.{tn_} h {hs} = absurd (false≢true h)")
        self.lemmas.append("\n".join(lines))
        args = " ".join(f"({p.replace('⟪w⟫', 'w')})" for _, _, p in path)
        return f"absurd ({name} ⟪ity⟫ ({self.hh}) {' '.join(p for _, _, p in path)})"

    def op_pat_name(self):
        return re.sub(r"\W+", "_", self.op_pat).strip("_")

    def close(self, ch, var, join, start, end, proof, ws):
        """From a proof that the way appended `ws` up to `end` to one up to `join`."""
        names = {c.name for c in ch}
        link = "b-is" if "b-is" in names else ("end-b" if "end-b" in names else None)
        if proof is None:
            if link is None:
                if join != start:
                    raise Unsupported("empty way without link")
                return f"emits_none {start} {start} refl"
            return f"emits_none {start} {join} {var}.{link}"
        if join == end:
            return proof
        if link is None:
            raise Unsupported(f"way ends at {end}, not at {join}")
        return f"(subst (λ bb. EmitsWords {start} bb ({ws})) (sym {var}.{link}) {proof})"


def fld_acc(var, fld):
    return f"{var}.{fld}"


# ---- the operations

def ok_all(signed, bits):
    return True


def ok_not_signed64(signed, bits):
    return not (signed and bits == 64)


def ok_rotate(signed, bits):
    return bits in (32, 64)


H_ALL = "small_int ity"
H_NOT_SIGNED64 = "small_int ity && not (is_signed_spec ity && eqb (bits_spec ity) 64)"
H_ROTATE = "small_int ity && (eqb (bits_spec ity) 32 || eqb (bits_spec ity) 64)"

# (ctor, mode or None, theorem prefix, extra argument, handled in AnTT, handled in Python)
# `extra` is the type of the right operand, for the operations that take another type for it.
BINARY = [
    ("Add", "Strict", "add_strict", None, H_ALL, ok_all), ("Add", "Wrapping", "add_wrapping", None, H_ALL, ok_all),
    ("Sub", "Strict", "sub_strict", None, H_ALL, ok_all), ("Sub", "Wrapping", "sub_wrapping", None, H_ALL, ok_all),
    ("Mul", "Strict", "mul_strict", None, H_ALL, ok_all), ("Mul", "Wrapping", "mul_wrapping", None, H_ALL, ok_all),
    ("Add", "Saturating", "add_saturating", None, H_NOT_SIGNED64, ok_not_signed64),
    ("Sub", "Saturating", "sub_saturating", None, H_NOT_SIGNED64, ok_not_signed64),
    ("Mul", "Saturating", "mul_saturating", None, H_NOT_SIGNED64, ok_not_signed64),
    ("RotateLeft", None, "rotate_left", "right", H_ROTATE, ok_rotate),
    ("RotateRight", None, "rotate_right", "right", H_ROTATE, ok_rotate),
    ("Shl", "Strict", "shl_strict", "right", H_ALL, ok_all), ("Shl", "Wrapping", "shl_wrapping", "right", H_ALL, ok_all),
    ("Shr", "Strict", "shr_strict", "right", H_ALL, ok_all), ("Shr", "Wrapping", "shr_wrapping", "right", H_ALL, ok_all),
    ("Min", "Strict", "min_strict", None, H_ALL, ok_all), ("Max", "Strict", "max_strict", None, H_ALL, ok_all),
    ("BitAnd", None, "bit_and", None, H_ALL, ok_all), ("BitOr", None, "bit_or", None, H_ALL, ok_all),
    ("BitXor", None, "bit_xor", None, H_ALL, ok_all), ("BitNand", None, "bit_nand", None, H_ALL, ok_all),
    ("Eq", None, "eq", None, H_ALL, ok_all), ("Ne", None, "ne", None, H_ALL, ok_all),
    ("Lt", None, "lt", None, H_ALL, ok_all), ("Le", None, "le", None, H_ALL, ok_all),
    ("Gt", None, "gt", None, H_ALL, ok_all), ("Ge", None, "ge", None, H_ALL, ok_all),
    ("ThreeWay", None, "three_way", None, H_ALL, ok_all),
]
MODE_CTORS = ["Add", "Sub", "Mul", "Div", "Rem", "Min", "Max", "Minimum", "Maximum", "Shl", "Shr"]
UNIT_CTORS = ["CopySign", "BitAnd", "BitOr", "BitXor", "BitNand", "RotateLeft", "RotateRight", "BitDeposit",
              "BitExtract", "CarrylessMul", "Eq", "Ne", "Lt", "Le", "Gt", "Ge", "ThreeWay"]


def pattern(ctor, mode):
    return f"(BinaryOp.{ctor} Mode.{mode})" if mode else f"BinaryOp.{ctor}"


def all_patterns():
    pats = []
    for c in ["Add", "Sub", "Mul", "Div", "Rem", "Min", "Max", "Minimum", "Maximum"]:
        pats += [(c, m) for m in MODES]
    pats += [("CopySign", None)] + [(c, None) for c in ["BitAnd", "BitOr", "BitXor", "BitNand"]]
    pats += [("Shl", m) for m in MODES] + [("Shr", m) for m in MODES]
    pats += [(c, None) for c in ["RotateLeft", "RotateRight", "BitDeposit", "BitExtract", "CarrylessMul", "Eq", "Ne", "Lt", "Le", "Gt", "Ge", "ThreeWay"]]
    return pats


def arm_kind(arm_children):
    """What the arm of `emit_binary_int` is for: (ctor, how the mode is known)."""
    first = arm_children[0]
    t = first.text
    if first.name.startswith("in_default"):
        return (None, "default-arm")
    m = re.search(r"make-(\w+) \S*field-0", t)
    if "⊎" in t and "make-Min " in t:
        return ("Min", "or")
    if "⊎" in t and "make-Max " in t:
        return ("Max", "or")
    if m and "⊎" not in t:
        ctor = m.group(1)
        second = arm_children[1].name if len(arm_children) > 1 else ""
        if second.startswith("in-Saturating"):
            return (ctor, "saturating")
        if second.startswith("in_default"):
            return (ctor, "default")
        return (ctor, "mode")
    m = re.search(r"make-(\w+); }", t)
    if m:
        return (m.group(1), "unit")
    return (None, "default-arm")


def ctors_of(text):
    return re.findall(r"make-(\w+)", text)


def row_for(ctor, mode):
    return [r for r in BINARY if r[0] == ctor and r[1] == mode]


def handled_ctor(ctor):
    return any(r[0] == ctor for r in BINARY)


def arm_ops(kind, children, case):
    """The proof that picks the pattern(s) of the operation in an arm; `case(pattern, same)` gives the rest."""
    ctor, how = kind
    in_name = children[0].name
    way = "way"
    if how == "unit":
        return case(pattern(ctor, None), f"{way}.{in_name}.is")
    if how == "saturating":
        sat = children[1].name
        return case(pattern(ctor, "Saturating"), f"{way}.{in_name}.is ∙ ap BinaryOp.{ctor} {way}.{sat}.is")
    if how == "default":
        d = children[1].name
        parts = []
        for k, mode in enumerate(["Strict", "Wrapping", "AnyNan"]):
            pat = "inl a" if k == 0 else ("inr (inl a)" if k == 1 else "inr (inr a)")
            parts.append(f"| {pat} ↦ {case(pattern(ctor, mode), f'{way}.{in_name}.is ∙ ap BinaryOp.{ctor} a.is')}")
        return f"elim {way}.{d}.is [\n" + "\n".join(parts) + "\n]"
    if how == "mode":
        return mode4(ctor, f"{way}.{in_name}.field-0", f"{way}.{in_name}.is", case)
    if how == "or":
        t = children[0].text
        c1, c2 = [c for c in ctors_of(t) if c in ("Min", "Max", "Minimum", "Maximum")][:2]
        return (f"elim {way}.{in_name}.is [\n| inl a ↦ " + mode4(c1, "a.field-0", "a.is", case, "a")
                + f"\n| inr b ↦ " + mode4(c2, "b.field-0", "b.is", case, "b") + "\n]")
    raise Unsupported(f"arm {kind}")


def mode4(ctor, field, is_fact, case, var="m"):
    if not handled_ctor(ctor):
        return case(f"(BinaryOp.{ctor} {field})", is_fact)
    parts = []
    for k, mode in enumerate(MODES):
        pat = ["inl", "inr (inl", "inr (inr (inl", "inr (inr (inr"][k]
        close = ["", ")", "))", "))"][k]
        v = f"{var}{k}"
        parts.append(f"| {pat} {v}{close} ↦ {case(pattern(ctor, mode), f'{is_fact} ∙ ap BinaryOp.{ctor} {v}')}")
    return f"elim (mode_cases {field}) [\n" + "\n".join(parts) + "\n]"


def binary_arms(nodes):
    """(spec clauses, proof arms): `clauses` maps a pattern to the words of its arm."""
    top = [n for n in nodes if n.is_branch][-1]
    scope0 = Scope("known", list(nodes))
    clauses = {}
    arm_texts = []
    problems = []
    lemmas = []
    for pat, children in top.alts:
        kind = arm_kind(children)
        ctor, how = kind
        if ctor is None:
            # the arm for the operations that no arm names
            node = [c for c in children if c.name.startswith("in_default")][0]
            names = ctors_of(node.text)
            parts = []
            for k, c in enumerate(names):
                p = "inl a" if k == 0 else "inr " * (k) + "(inl a)" if k < len(names) - 1 else "inr " * k + "a"
                if k and k < len(names) - 1:
                    p = "inr (" * k + "inl a" + ")" * k
                elif k:
                    p = "inr (" * (k - 1) + "inr a" + ")" * (k - 1) if k > 1 else "inr a"
                parts.append(f"| {p} ↦ absurd (false≢true (subst (λ o. handled_binary o known.args.ity ≡ true) a.is hhandled))")
            arm_texts.append((pat, "elim way." + node.name + ".is [\n" + "\n".join(parts) + "\n]"))
            continue
        row_patterns = [r for r in BINARY if r[0] == ctor]
        if not row_patterns:
            arm_texts.append((pat, arm_ops(kind, children, lambda p, s: f"absurd (false≢true (subst (λ o. handled_binary o known.args.ity ≡ true) ({s}) hhandled))")))
            continue
        hpy = hh = op_pat = None
        if how in ("unit", "saturating"):
            mode = "Saturating" if how == "saturating" else None
            same = f"way.{children[0].name}.is" + (f" ∙ ap BinaryOp.{ctor} way.{children[1].name}.is" if how == "saturating" else "")
            rows = row_for(ctor, mode)
            hpy = rows[0][5]
            hh = f"subst (λ o. handled_binary o known.args.ity ≡ true) ({same}) hhandled"
            op_pat = pattern(ctor, mode)
        try:
            g = Gen(scope0, hpy, hh, op_pat)
            g.scopes.append(Scope("way", children))
            start = g.buf("args.b.old")
            steps, end = g.block(children, start)
            proof, ws, end = g.chain(steps, start)
            if end != g.buf("args.b.new"):
                raise Unsupported(f"arm ends at {end}")
        except Unsupported as e:
            problems.append((ctor, str(e)))
            row_patterns = []
            arm_texts.append((pat, arm_ops(kind, children, lambda p, s: f"absurd (false≢true (subst (λ o. handled_binary o known.args.ity ≡ true) ({s}) hhandled))")))
            continue

        def case(p, s, ctor=ctor):
            m = re.match(r"\(BinaryOp\.(\w+) Mode\.(\w+)\)", p)
            mode = m.group(2) if m else None
            if row_for(ctor, mode):
                clauses[p] = ws
                return f"fin {p} e ({s})"
            return f"absurd (false≢true (subst (λ o. handled_binary o known.args.ity ≡ true) ({s}) hhandled))"
        body = arm_ops(kind, children, case)
        arm_texts.append((pat, f"let e : EmitsWords {start} {g.buf('args.b.new')} ({ws}) = {proof} in\n{body}"))
        lemmas += g.lemmas
    return clauses, arm_texts, problems, lemmas


# ---- the files

def render(text, ity):
    return text.replace("⟪ity⟫", ity)


def py_handled(ctor, mode, ity):
    signed, bits = ITYS[ity]
    for r in BINARY:
        if r[0] == ctor and r[1] == mode:
            return r[5](signed, bits)
    return False


def handled_clauses():
    """Lines of `handled_binary`."""
    out = []
    seen = set()
    for ctor in MODE_CTORS:
        rows = [r for r in BINARY if r[0] == ctor]
        if not rows:
            out.append(f"handled_binary (BinaryOp.{ctor} _) _ = false")
            continue
        for mode in MODES:
            r = row_for(ctor, mode)
            out.append(f"handled_binary {pattern(ctor, mode)} ity = {r[0][4] if r else 'false'}")
    for ctor in UNIT_CTORS:
        r = row_for(ctor, None)
        out.append(f"handled_binary BinaryOp.{ctor} ity = {r[0][4] if r else 'false'}")
    return out


def spec_section(clauses):
    lines = ["-- BEGIN GENERATED binary", "", "abbrev pub handled_binary : BinaryOp → IntTy → Bool"]
    lines += handled_clauses()
    lines += ["", "abbrev pub binary_int_words : BinaryOp → IntTy → List ℕ"]
    for p, ws in clauses.items():
        lines.append(f"binary_int_words {p} ity = {render(ws, 'ity')}")
    lines += ["binary_int_words _ _ = []", "", "-- END GENERATED binary"]
    return "\n".join(lines)


def import_lines(clauses):
    names = {"w_add_reg", "w_and_reg", "w_eor_reg", "w_mov_reg", "w_mul", "w_mvn_reg", "w_neg_reg", "w_orr_reg",
             "w_rbit", "w_rev16", "w_rev32", "w_rev64", "w_lsr_imm", "w_sub_reg", "w_sxt", "w_uxt"}
    names |= {w for ws in clauses.values() for w in re.findall(r"\bw_\w+", ws)}
    return ("-- BEGIN GENERATED imports\nfrom Rattle.arm64_encoders.specs.Words use " + ", ".join(sorted(names))
            + "\nfrom Rattle.arm64_buf.specs use imm_words\nfrom Rattle.arm64_encoders.types use Cond\n"
            + "-- END GENERATED imports")


def bridge_text(thm_modules):
    names = sorted({f"{r[2]}_{t}" for r in BINARY for t in ITYS})
    by_mod = {}
    for n in names:
        by_mod.setdefault(thm_modules[n], []).append(n)
    out = ["-- Copyright 2026 Anthropic PBC", "-- SPDX-License-Identifier: Apache-2.0", "",
           "-- GENERATED by `stage2/ops/build.py`. Do not edit.",
           "-- Stage 1 says that the words that `specs.binary_int_words` lists are right: this picks the theorem.", ""]
    for mod, ns in sorted(by_mod.items()):
        out.append(f"from Arm64Ops.{mod} use " + ", ".join(ns))
    out += ["from Rattle.arm64_ops.specs use BinaryIntCorrect, binary_int_words, handled_binary",
            "from Rattle.arm64_ops.specs.Meaning use int_ty_of",
            "from Rattle.arm64_ops.types use BinaryOp, IntTy, Mode",
            "from std.Bool use false≢true, true",
            "from std.Path use ◌≡◌", "",
            "pub binary_int_correct : (op : BinaryOp) (ity : IntTy) → handled_binary op ity ≡ true",
            "    → BinaryIntCorrect op ity (binary_int_words op ity)"]
    ity_names = {"u8": "U8", "u16": "U16", "u32": "U32", "u64": "U64", "i8": "I8", "i16": "I16", "i32": "I32", "i64": "I64"}
    for ctor in MODE_CTORS:
        if not any(r[0] == ctor for r in BINARY):
            out.append(f"binary_int_correct (BinaryOp.{ctor} _) _ h = absurd (false≢true h)")
            continue
        for mode in MODES:
            r = row_for(ctor, mode)
            pat = pattern(ctor, mode)
            if not r:
                out.append(f"binary_int_correct {pat} _ h = absurd (false≢true h)")
                continue
            r = r[0]
            for t, tn in ity_names.items():
                if py_handled(ctor, mode, t):
                    thm = f"{r[2]}_{t}" + (f" (int_ty_of IntTy.{tn})" if r[3] == "right" else "")
                    out.append(f"binary_int_correct {pat} IntTy.{tn} _ = {thm}")
                else:
                    out.append(f"binary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
            for tn in ("U128", "I128"):
                out.append(f"binary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
    for ctor in UNIT_CTORS:
        r = row_for(ctor, None)
        pat = f"BinaryOp.{ctor}"
        if not r:
            out.append(f"binary_int_correct {pat} _ h = absurd (false≢true h)")
            continue
        r = r[0]
        for t, tn in ity_names.items():
            if py_handled(ctor, None, t):
                thm = f"{r[2]}_{t}" + (f" (int_ty_of IntTy.{tn})" if r[3] == "right" else "")
                out.append(f"binary_int_correct {pat} IntTy.{tn} _ = {thm}")
            else:
                out.append(f"binary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
        for tn in ("U128", "I128"):
            out.append(f"binary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
    return "\n".join(out) + "\n"


PROOF_HEAD = """-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- GENERATED by `stage2/ops/build.py` from `ops/shapes/emit_binary_int.txt`. Do not edit.
-- The proof of `emit_binary_int`, an arm of its `match` at a time: the words that an arm appends are
-- `binary_int_words` of its operation, and Stage 1 says that these are right.

from Prim.Native.Nat use suc, zero
from Rattle.arm64_ops.crate.proofs use
    binary_done, bits_agree, bits_ge8, emits_none, emits_seq, load_imm_emits, mode_cases, signed_agree, wsub_eq
from Rattle.arm64_buf.specs use imm_words
from Rattle.arm64_ops.specs use EmitsBinaryInt, binary_int_words, bits_spec, handled_binary, is_signed_spec, mask_words, extend_words, signed_max_spec, signed_min_spec, unsigned_max_spec
from Rattle.arm64_ops.specs.Window use EmitsWords
from Rattle.arm64_ops.types use BinaryOp, IntTy, Mode
from Rattle.arm64_encoders.types use Cond, Width
@WORDS@
from RattleGenerated.Prelude use ThisTarget, [], eqb, inl, inr, ltb, refl, true, ◌++◌, ◌-◌, ◌∷◌, ◌≡◌
from std.Bool use cond, false, false≢true
from std.Path use ap, subst, sym, ◌∙◌

mod Binary ⦃this_target : ThisTarget⦄ where

mod _ where
  from Rattle.arm64_ops.crate.needs use emit_binary_int-returns-goal

  pub emit_binary_int-returns {𝓁} : emit_binary_int-returns-goal {𝓁}
  emit_binary_int-returns known =
      let (hhandled, hpib) = known.requires in
      let fin = λ (op : BinaryOp) (e : EmitsWords known.args.b.old known.args.b.new (binary_int_words op known.args.ity))
          (same : known.args.op ≡ op).
        subst (λ o. EmitsBinaryInt known.args.b.old known.args.b.new o known.args.ity) (sym same)
          (binary_done known.args.b.old known.args.b.new op known.args.ity
            (subst (λ o. handled_binary o known.args.ity ≡ true) same hhandled) hpib e) in
      elim known.after-match-op.branch [
"""


def proof_text(arm_texts, clauses, lemmas):
    names = sorted({w for ws in clauses.values() for w in re.findall(r"\bw_\w+", ws)})
    out = [PROOF_HEAD.replace("@WORDS@", "from Rattle.arm64_encoders.specs.Words use " + ", ".join(names))]
    for pat, body in arm_texts:
        body = body.replace("⟪ity⟫", "known.args.ity")
        ind = "          "
        out.append(f"        | {pat} ↦\n" + "\n".join(ind + l for l in body.split("\n")))
    out.append("      ]\n")
    text = "\n".join(out)
    text = text.replace("\nmod _ where\n", "\n" + "\n\n".join(lemmas).replace("⟪ity⟫", "ity") + "\n\nmod _ where\n", 1)
    return text


# ---- one integer operand

def ok_bits64(signed, bits):
    return bits == 64


H_BITS64 = "small_int ity && eqb (bits_spec ity) 64"

# (ctor, theorem prefix, handled in AnTT, handled in Python)
UNARY = [
    ("Neg", "neg", H_ALL, ok_all), ("Not", "not", H_ALL, ok_all),
    ("LeadingZeros", "leading_zeros", H_BITS64, ok_bits64),
    ("TrailingZeros", "trailing_zeros", H_ALL, ok_all),
    ("CountOnes", "count_ones", H_ALL, ok_all),
    ("SwapBytes", "swap_bytes", H_ALL, ok_all), ("ReverseBits", "reverse_bits", H_ALL, ok_all),
]
UNARY_UNIT = ["Neg", "Not", "LeadingZeros", "TrailingZeros", "CountOnes", "SwapBytes", "ReverseBits", "IsNan", "Canonical"]
UNARY_MODE = ["Abs", "Sqrt"]


def unary_rows(ctor):
    return [r for r in UNARY if r[0] == ctor]


def unary_spec_section(clauses):
    lines = ["-- BEGIN GENERATED unary", "", "abbrev pub handled_unary : UnaryOp → IntTy → Bool"]
    for c in UNARY_UNIT:
        r = unary_rows(c)
        lines.append(f"handled_unary UnaryOp.{c} ity = {r[0][2] if r else 'false'}")
    lines += ["handled_unary (UnaryOp.Abs _) _ = false", "handled_unary (UnaryOp.Sqrt _) _ = false",
              "handled_unary (UnaryOp.ToWhole _ _) _ = false", "",
              "abbrev pub unary_int_words : UnaryOp → IntTy → List ℕ"]
    for p, ws in clauses.items():
        lines.append(f"unary_int_words {p} ity = {render(ws, 'ity')}")
    lines += ["unary_int_words _ _ = []", "", "-- END GENERATED unary"]
    return "\n".join(lines)


def unary_bridge_text(thm_modules):
    names = sorted({f"{r[1]}_{t}" for r in UNARY for t in ITYS})
    by_mod = {}
    for n in names:
        by_mod.setdefault(thm_modules[n], []).append(n)
    out = ["-- Copyright 2026 Anthropic PBC", "-- SPDX-License-Identifier: Apache-2.0", "",
           "-- GENERATED by `stage2/ops/build.py`. Do not edit.",
           "-- Stage 1 says that the words that `specs.unary_int_words` lists are right: this picks the theorem.", ""]
    for mod, ns in sorted(by_mod.items()):
        out.append(f"from Arm64Ops.{mod} use " + ", ".join(ns))
    out += ["from Rattle.arm64_ops.specs use UnaryIntCorrect, handled_unary, unary_int_words",
            "from Rattle.arm64_ops.types use IntTy, UnaryOp",
            "from std.Bool use false≢true, true", "from std.Path use ◌≡◌", "",
            "pub unary_int_correct : (op : UnaryOp) (ity : IntTy) → handled_unary op ity ≡ true",
            "    → UnaryIntCorrect op ity (unary_int_words op ity)"]
    ity_names = {"u8": "U8", "u16": "U16", "u32": "U32", "u64": "U64", "i8": "I8", "i16": "I16", "i32": "I32", "i64": "I64"}
    for ctor in UNARY_UNIT:
        pat = f"UnaryOp.{ctor}"
        rows = unary_rows(ctor)
        if not rows:
            out.append(f"unary_int_correct {pat} _ h = absurd (false≢true h)")
            continue
        r = rows[0]
        for t, tn in ity_names.items():
            if r[3](*ITYS[t]):
                out.append(f"unary_int_correct {pat} IntTy.{tn} _ = {r[1]}_{t}")
            else:
                out.append(f"unary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
        for tn in ("U128", "I128"):
            out.append(f"unary_int_correct {pat} IntTy.{tn} h = absurd (false≢true h)")
    for pat in ["(UnaryOp.Abs _)", "(UnaryOp.Sqrt _)", "(UnaryOp.ToWhole _ _)"]:
        out.append(f"unary_int_correct {pat} _ h = absurd (false≢true h)")
    return "\n".join(out) + "\n"


UNARY_HEAD = """-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- GENERATED by `stage2/ops/build.py` from `ops/shapes/emit_unary_int.txt`. Do not edit.
-- The proof of `emit_unary_int`, an arm of its `match` at a time.

from Prim.Native.Nat use suc, zero
from Rattle.arm64_ops.crate.proofs use
    bits_agree, bits_ge8, emits_none, emits_seq, load_imm_emits, signed_agree, unary_done, wshl_eq, wsub_eq
from Rattle.arm64_buf.specs use imm_words
from Rattle.arm64_ops.specs use EmitsUnaryInt, bits_spec, extend_words, handled_unary, is_signed_spec, mask_words, unary_int_words
from Rattle.arm64_ops.specs.Window use EmitsWords
from Rattle.arm64_ops.types use IntTy, UnaryOp
from Rattle.arm64_encoders.types use Cond, Width
@WORDS@
from RattleGenerated.Prelude use ThisTarget, [], eqb, inl, inr, ltb, refl, true, ◌++◌, ◌-◌, ◌^◌, ◌∷◌, ◌≡◌
from std.Bool use cond, false, false≢true
from std.Path use ap, subst, sym, ◌∙◌

mod Unary ⦃this_target : ThisTarget⦄ where

mod _ where
  from Rattle.arm64_ops.crate.needs use emit_unary_int-returns-goal

  pub emit_unary_int-returns {𝓁} : emit_unary_int-returns-goal {𝓁}
  emit_unary_int-returns known =
      let (hhandled, hpib) = known.requires in
      let fin = λ (op : UnaryOp) (e : EmitsWords known.args.b.old known.args.b.new (unary_int_words op known.args.ity))
          (same : known.args.op ≡ op).
        subst (λ o. EmitsUnaryInt known.args.b.old known.args.b.new o known.args.ity) (sym same)
          (unary_done known.args.b.old known.args.b.new op known.args.ity
            (subst (λ o. handled_unary o known.args.ity ≡ true) same hhandled) hpib e) in
      elim known.match-op.branch [
"""


def unary_arms(nodes):
    top = [n for n in nodes if n.is_branch][-1]
    scope0 = Scope("known", list(nodes))
    clauses, arm_texts, problems, lemmas = {}, [], [], []
    for pat, children in top.alts:
        first = children[0]
        if first.name.startswith("in_default"):
            names = ctors_of(first.text)
            parts = []
            for k, c in enumerate(names):
                if k == 0:
                    p = "inl a"
                elif k < len(names) - 1:
                    p = "inr (" * k + "inl a" + ")" * k
                else:
                    p = "inr (" * (k - 1) + "inr a" + ")" * (k - 1) if k > 1 else "inr a"
                parts.append(f"| {p} ↦ absurd (false≢true (subst (λ o. handled_unary o known.args.ity ≡ true) a.is hhandled))")
            arm_texts.append((pat, "elim way." + first.name + ".is [\n" + "\n".join(parts) + "\n]"))
            continue
        ctor = re.search(r"make-(\w+)", first.text).group(1)
        same = f"way.{first.name}.is"
        mode_arm = "field-0" in first.text
        rows = unary_rows(ctor)
        unhandled = f"absurd (false≢true (subst (λ o. handled_unary o known.args.ity ≡ true) ({same}) hhandled))"
        if not rows:
            arm_texts.append((pat, unhandled))
            continue
        try:
            g = Gen(scope0, rows[0][3], f"subst (λ o. handled_unary o known.args.ity ≡ true) ({same}) hhandled",
                    f"UnaryOp.{ctor}")
            g.scopes.append(Scope("way", children))
            start = g.buf("args.b.old")
            steps, end = g.block(children, start)
            proof, ws, end = g.chain(steps, start)
            if end != g.buf("args.b.new"):
                raise Unsupported(f"arm ends at {end}")
        except Unsupported as e:
            problems.append((ctor, str(e)))
            arm_texts.append((pat, unhandled))
            continue
        clauses[f"UnaryOp.{ctor}"] = ws
        arm_texts.append((pat, f"let e : EmitsWords {start} {g.buf('args.b.new')} ({ws}) = {proof} in\nfin UnaryOp.{ctor} e ({same})"))
        lemmas += g.lemmas
    return clauses, arm_texts, problems, lemmas


def unary_proof_text(arm_texts, clauses, lemmas):
    names = sorted({w for ws in clauses.values() for w in re.findall(r"\bw_\w+", ws)})
    out = [UNARY_HEAD.replace("@WORDS@", "from Rattle.arm64_encoders.specs.Words use " + ", ".join(names))]
    for pat, body in arm_texts:
        body = body.replace("⟪ity⟫", "known.args.ity")
        out.append(f"        | {pat} ↦\n" + "\n".join("          " + l for l in body.split("\n")))
    out.append("      ]\n")
    text = "\n".join(out)
    lem = "\n\n".join(lemmas).replace("handled_binary", "handled_unary").replace("⟪ity⟫", "ity")
    return text.replace("\nmod _ where\n", "\n" + lem + "\n\nmod _ where\n", 1)
