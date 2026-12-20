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
    ("Add", "Saturating", "add_saturating", None, H_ALL, ok_all),
    ("Sub", "Saturating", "sub_saturating", None, H_ALL, ok_all),
    ("Mul", "Saturating", "mul_saturating", None, H_ALL, ok_all),
    ("RotateLeft", None, "rotate_left", "right", H_ALL, ok_all),
    ("RotateRight", None, "rotate_right", "right", H_ALL, ok_all),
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
                parts.append(f"| {p} ↦ absurd (false≢true (subst (λ o. handled_binary_any o known.args.ity ≡ true) a.is hhandled))")
            arm_texts.append((pat, "elim way." + node.name + ".is [\n" + "\n".join(parts) + "\n]"))
            continue
        if ctor == "Div":
            arm_texts.append((pat, div_arm_proof()))
            continue
        if ctor == "Rem":
            arm_texts.append((pat, rem_arm_proof()))
            continue
        row_patterns = [r for r in BINARY if r[0] == ctor]
        if not row_patterns:
            arm_texts.append((pat, arm_ops(kind, children, lambda p, s: f"absurd (false≢true (subst (λ o. handled_binary_any o known.args.ity ≡ true) ({s}) hhandled))")))
            continue
        hpy = hh = op_pat = None
        if (ctor, how) in (("Add", "saturating"), ("Sub", "saturating"), ("Mul", "saturating")):
            arm_texts.append((pat, sat_binary_from_shape(ctor, children, scope0)))
            mode = "Saturating"
            if ctor == "Add":
                clauses[pattern(ctor, mode)] = (
                    "cond (is_signed_spec ⟪ity⟫) (((extend_words 0 0 ⟪ity⟫ ++ extend_words 1 1 ⟪ity⟫) ++ "
                    "cond (ltb (bits_spec ⟪ity⟫) 64) (((((((([ w_add_reg 0 0 1 ] ++ imm_words 9 (signed_max_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Gt ]) ++ imm_words 9 (signed_min_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Lt ]) ++ mask_words 0 0 ⟪ity⟫)) (sat_add_i64_words))) "
                    "(((((mask_words 0 0 ⟪ity⟫ ++ mask_words 1 1 ⟪ity⟫) ++ [ w_adds_reg 2 0 1 ]) ++ imm_words 9 (unsigned_max_spec ⟪ity⟫)) ++ cond (eqb (bits_spec ⟪ity⟫) 64) ([ w_csel 0 9 2 Cond.Hs ]) (([ w_cmp_reg 2 9 ] ++ [ w_csel 0 9 2 Cond.Hi ]))))"
                )
            elif ctor == "Sub":
                clauses[pattern(ctor, mode)] = (
                    "cond (is_signed_spec ⟪ity⟫) (((extend_words 0 0 ⟪ity⟫ ++ extend_words 1 1 ⟪ity⟫) ++ "
                    "cond (ltb (bits_spec ⟪ity⟫) 64) (((((((([ w_sub_reg 0 0 1 ] ++ imm_words 9 (signed_max_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Gt ]) ++ imm_words 9 (signed_min_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Lt ]) ++ mask_words 0 0 ⟪ity⟫)) (sat_sub_i64_words))) "
                    "(((((mask_words 0 0 ⟪ity⟫ ++ mask_words 1 1 ⟪ity⟫) ++ [ w_subs_reg 2 0 1 ]) ++ [ w_movz 9 0 0 ]) ++ [ w_csel 0 2 9 Cond.Hs ]))"
                )
            else:
                clauses[pattern(ctor, mode)] = (
                    "cond (is_signed_spec ⟪ity⟫) (((extend_words 0 0 ⟪ity⟫ ++ extend_words 1 1 ⟪ity⟫) ++ "
                    "cond (ltb (bits_spec ⟪ity⟫) 64) (((((((([ w_mul 0 0 1 ] ++ imm_words 9 (signed_max_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Gt ]) ++ imm_words 9 (signed_min_spec ⟪ity⟫)) ++ [ w_cmp_reg 0 9 ]) ++ [ w_csel 0 9 0 Cond.Lt ]) ++ mask_words 0 0 ⟪ity⟫)) (sat_mul_i64_words))) "
                    "(((((mask_words 0 0 ⟪ity⟫ ++ mask_words 1 1 ⟪ity⟫) ++ [ w_mul 2 0 1 ]) ++ imm_words 9 (unsigned_max_spec ⟪ity⟫)) ++ cond (eqb (bits_spec ⟪ity⟫) 64) ((([ w_umulh 3 0 1 ] ++ [ w_cmp_imm 3 0 ]) ++ [ w_csel 0 2 9 Cond.Eq ])) (([ w_cmp_reg 2 9 ] ++ [ w_csel 0 9 2 Cond.Hi ]))))"
                )
            continue
        if ctor == "RotateLeft":
            arm_texts.append((pat, rol_arm_proof()))
            clauses[pattern(ctor, None)] = (
                "(mask_words 0 0 ⟪ity⟫ ++ (imm_words 9 ((bits_spec ⟪ity⟫) - 1) ++ ([ w_and_reg 1 1 9 ] ++ ([ w_movz 9 (bits_spec ⟪ity⟫) 0 ] ++ ([ w_sub_reg 2 9 1 ] ++ (imm_words 9 ((bits_spec ⟪ity⟫) - 1) ++ [ w_and_reg 2 2 9 ])))))) ++ "
                "cond (eqb (bits_spec ⟪ity⟫) 64) ([ w_rorv 0 0 2 ]) (cond (eqb (bits_spec ⟪ity⟫) 32) ([ w_rorv32 0 0 2 ]) (rol_small_words ⟪ity⟫))"
            )
            continue
        if ctor == "RotateRight":
            arm_texts.append((pat, ror_arm_proof()))
            clauses[pattern(ctor, None)] = (
                "(mask_words 0 0 ⟪ity⟫ ++ (imm_words 9 ((bits_spec ⟪ity⟫) - 1) ++ [ w_and_reg 1 1 9 ])) ++ "
                "cond (eqb (bits_spec ⟪ity⟫) 64) ([ w_rorv 0 0 1 ]) (cond (eqb (bits_spec ⟪ity⟫) 32) ([ w_rorv32 0 0 1 ]) (ror_small_words ⟪ity⟫))"
            )
            continue
        if how in ("unit", "saturating"):
            mode = "Saturating" if how == "saturating" else None
            same = f"way.{children[0].name}.is" + (f" ∙ ap BinaryOp.{ctor} way.{children[1].name}.is" if how == "saturating" else "")
            rows = row_for(ctor, mode)
            hpy = rows[0][5]
            hh = f"subst (λ o. handled_binary_any o known.args.ity ≡ true) ({same}) hhandled"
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
            arm_texts.append((pat, arm_ops(kind, children, lambda p, s: f"absurd (false≢true (subst (λ o. handled_binary_any o known.args.ity ≡ true) ({s}) hhandled))")))
            continue

        def case(p, s, ctor=ctor):
            m = re.match(r"\(BinaryOp\.(\w+) Mode\.(\w+)\)", p)
            mode = m.group(2) if m else None
            if row_for(ctor, mode):
                clauses[p] = ws
                return f"fin {p} e ({s}) (subst (λ o. handled_binary_any o known.args.ity ≡ true) ({s}) hhandled)"
            return f"absurd (false≢true (subst (λ o. handled_binary_any o known.args.ity ≡ true) ({s}) hhandled))"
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
from Rattle.arm64_buf.specs use EmitsBranchTo, PatchesInBounds, imm_words, patch_word
from Rattle.arm64_buf.types use BranchKind
from Rattle.arm64_ops.specs.DivRemProof use is_sat_mode_dr, mk_div, mk_rem
from Rattle.arm64_ops.specs use
    EmitsBinaryInt, EmitsBinaryIntOrDivRem, binary_int_words, binary_to_any, bits_spec, handled_binary, handled_binary_any, is_signed_spec, mask_words, extend_words,
    rol_small_words, ror_small_words, sat_add_i64_words, sat_mul_i64_words, sat_sdiv_words, sat_sub_i64_words,
    signed_max_spec, signed_min_spec, small_int, unsigned_max_spec
from Rattle.arm64_ops.specs.BinaryBridge use binary_int_correct
from Rattle.arm64_ops.specs.DivRem use EmitsDivRem, handled_div_rem, small_int_dr
from Rattle.arm64_ops.specs.Window use EmitsWindow, EmitsWords, buf_app_of_words, buf_app_patches_in_bounds, emits_one_branch, emits_win_prepend, emits_window
from Rattle.arm64_ops.types use BinaryOp, IntTy, Mode
from Rattle.arm64_encoders.types use Cond, Width
from RattleIntegers.Integer use pos
from std.Option use some
@WORDS@
from RattleGenerated.Prelude use ThisTarget, [], eqb, inl, inr, length, ltb, refl, true, ◌+◌, ◌++◌, ◌-◌, ◌∷◌, ◌≡◌
from std.Bool use cond, false, false≢true
from std.Logic use ◌⊎◌
from std.Path use ap, subst, sym, ◌∙◌

mod Binary ⦃this_target : ThisTarget⦄ where

mod _ where
  from Rattle.arm64_ops.crate.needs use emit_binary_int-returns-goal

  pub emit_binary_int-returns {𝓁} : emit_binary_int-returns-goal {𝓁}
  emit_binary_int-returns known =
      let (hhandled, hpib) = known.requires in
      let fin_w = λ (op : BinaryOp) (e : EmitsWindow known.args.b.old known.args.b.new (binary_int_words op known.args.ity))
          (same : known.args.op ≡ op) (h : handled_binary op known.args.ity ≡ true).
        subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym same)
          (binary_to_any known.args.b.old known.args.b.new op known.args.ity h (binary_int_words op known.args.ity, e, binary_int_correct op known.args.ity h)) in
      let fin = λ (op : BinaryOp) (e : EmitsWords known.args.b.old known.args.b.new (binary_int_words op known.args.ity))
          (same : known.args.op ≡ op) (h : handled_binary op known.args.ity ≡ true).
        subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym same)
          (binary_to_any known.args.b.old known.args.b.new op known.args.ity h (binary_done known.args.b.old known.args.b.new op known.args.ity h hpib e)) in
      elim known.after-match-op.branch [
"""


def proof_text(arm_texts, clauses, lemmas):
    names = sorted({w for ws in clauses.values() for w in re.findall(r"\bw_\w+", ws)} | {
        "w_adds_reg", "w_subs_reg", "w_cmp_imm", "w_cmp_reg", "w_csel", "w_mov_reg",
        "w_mul", "w_smulh", "w_asr_imm", "w_eor_reg", "w_add_reg", "w_sub_reg",
        "w_umulh", "w_movz", "w_and_reg", "w_lslv", "w_lsrv", "w_orr_reg", "w_rorv", "w_rorv32",
        "w_sdiv", "w_udiv", "w_msub",
    })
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
    ("Abs", "abs_strict", "is_not_any_nan m && small_int ity && is_signed_spec ity", ok_all),
    ("LeadingZeros", "leading_zeros", H_ALL, ok_all),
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
    lines += ["handled_unary (UnaryOp.Abs m) ity = is_not_any_nan m && small_int ity && is_signed_spec ity",
              "handled_unary (UnaryOp.Sqrt _) _ = false",
              "handled_unary (UnaryOp.ToWhole _ _) _ = false", "",
              "abbrev pub unary_int_words : UnaryOp → IntTy → List ℕ"]
    for p, ws in clauses.items():
        lines.append(f"unary_int_words {p} ity = {render(ws, 'ity')}")
    lines += ["unary_int_words _ _ = []", "", "-- END GENERATED unary"]
    return "\n".join(lines)


def unary_bridge_text(thm_modules):
    names = sorted({f"{r[1]}_{t}" for r in UNARY if r[0] != "Abs" for t in ITYS} | {
        f"abs_{m}_{t}" for m in ("strict", "wrapping", "saturating") for t in ("i8", "i16", "i32", "i64")
    })
    by_mod = {}
    for n in names:
        by_mod.setdefault(thm_modules[n], []).append(n)
    out = ["-- Copyright 2026 Anthropic PBC", "-- SPDX-License-Identifier: Apache-2.0", "",
           "-- GENERATED by `stage2/ops/build.py`. Do not edit.",
           "-- Stage 1 says that the words that `specs.unary_int_words` lists are right: this picks the theorem.", ""]
    for mod, ns in sorted(by_mod.items()):
        out.append(f"from Arm64Ops.{mod} use " + ", ".join(ns))
    out += ["from Rattle.arm64_ops.specs use UnaryIntCorrect, handled_unary, unary_int_words",
            "from Rattle.arm64_ops.types use IntTy, Mode, UnaryOp",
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
    for m_ctor, m_thm in [("Strict", "strict"), ("Wrapping", "wrapping"), ("Saturating", "saturating")]:
        for t in ("i8", "i16", "i32", "i64"):
            out.append(f"unary_int_correct (UnaryOp.Abs Mode.{m_ctor}) IntTy.{t.upper()} _ = abs_{m_thm}_{t}")
        for t in ("u8", "u16", "u32", "u64", "u128", "i128"):
            out.append(f"unary_int_correct (UnaryOp.Abs Mode.{m_ctor}) IntTy.{t.upper()} h = absurd (false≢true h)")
    out.append("unary_int_correct (UnaryOp.Abs Mode.AnyNan) _ h = absurd (false≢true h)")
    for pat in ["(UnaryOp.Sqrt _)", "(UnaryOp.ToWhole _ _)"]:
        out.append(f"unary_int_correct {pat} _ h = absurd (false≢true h)")
    return "\n".join(out) + "\n"


UNARY_HEAD = """-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- GENERATED by `stage2/ops/build.py` from `ops/shapes/emit_unary_int.txt`. Do not edit.
-- The proof of `emit_unary_int`, an arm of its `match` at a time.

from Prim.Native.Nat use suc, zero
from Rattle.arm64_ops.crate.proofs use
    abs_sat_pw1, abs_sat_pw2, bits_agree, bits_ge8, emits_none, emits_seq, load_imm_emits, mode_cases, signed_agree, unary_done, wshl_eq, wsub_eq
from Rattle.arm64_buf.specs use EmitsLoadImm, imm_words, patch_word
from Rattle.arm64_buf.types use BranchKind
from Rattle.arm64_ops.specs use
    EmitsUnaryInt, abs_sat_ge_word, abs_sat_ne_word, abs_sat_words, abs_simple_words,
    bits_spec, extend_words, handled_unary, is_sat_mode, is_signed_spec, lz_lt64_words,
    mask_words, signed_max_spec, signed_min_spec, small_int, unary_int_words
from Rattle.arm64_ops.specs.Bridge use unary_int_correct
from Rattle.arm64_ops.specs.Window use EmitsWindow, EmitsWords, buf_app_of_words, buf_app_patches_in_bounds, emits_one_branch, emits_two_branch, emits_win_prepend, emits_window
from Rattle.arm64_ops.types use IntTy, Mode, UnaryOp
from Rattle.arm64_encoders.types use Cond, Width
from RattleIntegers.Integer use pos
from std.Option use some
@WORDS@
from RattleGenerated.Prelude use ThisTarget, [], eqb, inl, inr, length, ltb, refl, true, ◌+◌, ◌++◌, ◌-◌, ◌^◌, ◌∷◌, ◌≡◌
from std.Bool use cond, false, false≢true
from std.Logic use ◌⊎◌
from std.Path use ap, subst, sym, ◌∙◌

mod Unary ⦃this_target : ThisTarget⦄ where

mod _ where
  from Rattle.arm64_ops.crate.needs use emit_unary_int-returns-goal

  pub emit_unary_int-returns {𝓁} : emit_unary_int-returns-goal {𝓁}
  emit_unary_int-returns known =
      let (hhandled, hpib) = known.requires in
      let fin_w = λ (op : UnaryOp) (e : EmitsWindow known.args.b.old known.args.b.new (unary_int_words op known.args.ity))
          (same : known.args.op ≡ op).
        subst (λ o. EmitsUnaryInt known.args.b.old known.args.b.new o known.args.ity) (sym same)
          (unary_int_words op known.args.ity, e,
           unary_int_correct op known.args.ity
             (subst (λ o. handled_unary o known.args.ity ≡ true) same hhandled)) in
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
        if ctor == "LeadingZeros":
            clauses["UnaryOp.LeadingZeros"] = "(mask_words 0 0 ⟪ity⟫ ++ cond (ltb (bits_spec ⟪ity⟫) 64) (lz_lt64_words ⟪ity⟫) ([ w_clz 0 0 ]))"
            arm_texts.append((pat, lz_arm_proof()))
            continue
        if ctor == "Abs":
            clauses["(UnaryOp.Abs m)"] = "(extend_words 0 0 ⟪ity⟫ ++ cond (is_sat_mode m) (abs_sat_words ⟪ity⟫) (abs_simple_words ⟪ity⟫))"
            arm_texts.append((pat, abs_arm_proof()))
            continue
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
    names = sorted({w for ws in clauses.values() for w in re.findall(r"\bw_\w+", ws)} | {
        "w_lsl_imm", "w_clz", "w_cmp_imm", "w_cmp_reg", "w_movz", "w_neg_reg",
    })
    out = [UNARY_HEAD.replace("@WORDS@", "from Rattle.arm64_encoders.specs.Words use " + ", ".join(names))]
    for pat, body in arm_texts:
        body = body.replace("⟪ity⟫", "known.args.ity")
        out.append(f"        | {pat} ↦\n" + "\n".join("          " + l for l in body.split("\n")))
    out.append("      ]\n")
    text = "\n".join(out)
    lem = "\n\n".join(lemmas).replace("handled_binary", "handled_unary").replace("⟪ity⟫", "ity")
    return text.replace("\nmod _ where\n", "\n" + lem + "\n\nmod _ where\n", 1)


# ---- branch-bearing arm proofs (built on `emits_win_prepend`, `emits_one_branch`, `emits_two_branch`)

def lz_arm_proof():
    return """let hb = (known.int_bits-bits.ensures.value ∙ bits_agree known.args.ity) in
let emask = way.mask_int-in-LeadingZeros.ensures.value in
let ew : EmitsWindow known.args.b.old known.args.b.new (unary_int_words UnaryOp.LeadingZeros known.args.ity) = elim way.if-bits-lt64.branch [
  | inl w ↦
      let hc : ltb (bits_spec known.args.ity) 64 ≡ true = grind_qf only (w.if-bits-lt64.is, hb) in
      let hsub : w.wrapping_sub.result ≡ 64 - bits_spec known.args.ity =
        let hx = w.wrapping_sub.ensures.exact (omega only (w.if-bits-lt64.is, hb)) in omega only (hx, hb) in
      let e1 = subst (λ r. EmitsWords way.borrow-mask_int-in-LeadingZeros.new w.borrow-emit-then-bits-lt64.new [ r ])
        (w.lsl_imm.ensures.word ∙ ap (w_lsl_imm 0 0) hsub) w.emit-then-bits-lt64.ensures.value in
      let e2 = subst (λ r. EmitsWords w.borrow-emit-then-bits-lt64.new w.borrow-emit-then-bits-lt64-2.new [ r ])
        w.clz.ensures.word w.emit-then-bits-lt64-2.ensures.value in
      let e3 = subst (λ r. EmitsWords w.borrow-emit-then-bits-lt64-2.new w.borrow-emit-then-bits-lt64-3.new [ r ])
        (w.cmp_imm-then-bits-lt64.ensures.word ∙ ap (w_cmp_imm 0) hb) w.emit-then-bits-lt64-3.ensures.value in
      let epre = emits_seq way.borrow-mask_int-in-LeadingZeros.new w.borrow-emit-then-bits-lt64.new w.borrow-emit-then-bits-lt64-3.new e1
        (emits_seq w.borrow-emit-then-bits-lt64.new w.borrow-emit-then-bits-lt64-2.new w.borrow-emit-then-bits-lt64-3.new e2 e3) in
      let emid = subst (λ r. EmitsWords w.borrow-b_cond-then-bits-lt64.new w.borrow-emit-then-bits-lt64-4.new [ r ])
        (w.movz.ensures.word ∙ ap (λ n. w_movz 0 n 0) hb) w.emit-then-bits-lt64-4.ensures.value in
      let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = w.new_label-ok.ensures.value in
      let (bw, bp, bl, bf, ba, bx, bs) = w.b_cond-then-bits-lt64.ensures.value in
      let (dw, da, dp, df, dx, ds, dlb) = w.bind-then-bits-lt64.ensures.value in
      let ebr = emits_one_branch w.borrow-emit-then-bits-lt64-3.new w.borrow-new_label-then-bits-lt64.new w.borrow-new_label-then-bits-lt64.new
        w.borrow-b_cond-then-bits-lt64.new w.borrow-emit-then-bits-lt64-4.new known.args.b.new known.args.b.new
        [] [ w_movz 0 (bits_spec known.args.ity) 0 ] [] w.new_label-ok.result 0x54000049 (BranchKind.Cond Cond.Ls)
        (buf_app_patches_in_bounds known.args.b.old w.borrow-emit-then-bits-lt64-3.new hpib
          (buf_app_of_words known.args.b.old w.borrow-emit-then-bits-lt64-3.new
            (mask_words 0 0 known.args.ity ++ [ w_lsl_imm 0 0 (64 - bits_spec known.args.ity), w_clz 0 0, w_cmp_imm 0 (bits_spec known.args.ity) ])
            (emits_seq known.args.b.old way.borrow-mask_int-in-LeadingZeros.new w.borrow-emit-then-bits-lt64-3.new emask epre)))
        nl n_l n_w n_p n_f n_x n_s
        (emits_none w.borrow-new_label-then-bits-lt64.new w.borrow-new_label-then-bits-lt64.new refl)
        bw bp bl bf bx bs emid dlb dw dp df dx ds
        (emits_none known.args.b.new known.args.b.new refl) refl in
      let e_tail = emits_win_prepend way.borrow-mask_int-in-LeadingZeros.new w.borrow-emit-then-bits-lt64-3.new known.args.b.new
        [ w_lsl_imm 0 0 (64 - bits_spec known.args.ity), w_clz 0 0, w_cmp_imm 0 (bits_spec known.args.ity) ]
        [ 0x54000049, w_movz 0 (bits_spec known.args.ity) 0 ]
        (buf_app_patches_in_bounds known.args.b.old way.borrow-mask_int-in-LeadingZeros.new hpib
          (buf_app_of_words known.args.b.old way.borrow-mask_int-in-LeadingZeros.new (mask_words 0 0 known.args.ity) emask))
        epre ebr in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (mask_words 0 0 known.args.ity ++ cond c (lz_lt64_words known.args.ity) [ w_clz 0 0 ]))
        (sym hc) (emits_win_prepend known.args.b.old way.borrow-mask_int-in-LeadingZeros.new known.args.b.new
          (mask_words 0 0 known.args.ity) (lz_lt64_words known.args.ity) hpib emask e_tail)
  | inr w ↦
      let hc : ltb (bits_spec known.args.ity) 64 ≡ false = grind_qf only (w.if-bits-lt64.is, hb) in
      let eclz = subst (λ r. EmitsWords way.borrow-mask_int-in-LeadingZeros.new known.args.b.new [ r ])
        w.clz-else-bits-lt64.ensures.word w.emit-else-bits-lt64.ensures.value in
      let eall = emits_seq known.args.b.old way.borrow-mask_int-in-LeadingZeros.new known.args.b.new emask eclz in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (mask_words 0 0 known.args.ity ++ cond c (lz_lt64_words known.args.ity) [ w_clz 0 0 ]))
        (sym hc) (emits_window known.args.b.old known.args.b.new _ hpib eall)
] in
fin_w UnaryOp.LeadingZeros ew way.in-LeadingZeros.is"""


def abs_arm_proof():
    return """let hs = way.is_signed.ensures.value ∙ signed_agree known.args.ity in
let hh_abs = subst (λ o. handled_unary o known.args.ity ≡ true) way.in-Abs.is hhandled in
elim way.if-is_signed.branch [
  | inl ws ↦
      let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ ws.if-is_signed.is in
      let hsm : small_int known.args.ity ≡ true =
        elim (mode_cases way.in-Abs.field-0) [
          | inl m ↦ grind_qf only (subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
          | inr (inl m) ↦ grind_qf only (subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
          | inr (inr (inl m)) ↦ grind_qf only (subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
          | inr (inr (inr m)) ↦ grind_qf only (subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
        ] in
      let eext = ws.extend_int.ensures.value in
      let hpib1 = buf_app_patches_in_bounds known.args.b.old ws.borrow-extend_int.new hpib
        (buf_app_of_words known.args.b.old ws.borrow-extend_int.new (extend_words 0 0 known.args.ity) eext) in
      let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = ws.new_label-pos_l.ensures.value in
      let ecmp = subst (λ r. EmitsWords ws.borrow-new_label.new ws.borrow-emit-then-is_signed.new [ r ])
        ws.cmp_imm.ensures.word ws.emit-then-is_signed.ensures.value in
      let (bw1, bp1, bl1, bf1, ba1, bx1, bs1) = ws.b_cond.ensures.value in
      let eneg = subst (λ r. EmitsWords ws.if-matches.b ws.borrow-emit-then-is_signed-2.new [ r ])
        ws.neg_reg-then-is_signed.ensures.word ws.emit-then-is_signed-2.ensures.value in
      let (dw1, da1, dp1, df1, dx1, ds1, dlb1) = ws.bind-then-is_signed.ensures.value in
      let emask = ws.mask_int-then-is_signed.ensures.value in
      let ewin : EmitsWindow known.args.b.old known.args.b.new (unary_int_words (UnaryOp.Abs way.in-Abs.field-0) known.args.ity) = elim ws.if-matches.branch [
        | inl satw ↦
            let hmode_sat : way.in-Abs.field-0 ≡ Mode.Saturating =
              elim ws.matches!match-mode.branch [
                | inl mw ↦ mw.matches!in-Saturating.is
                | inr mw ↦ absurd (false≢true (sym mw.value-is ∙ satw.if-matches.is))
              ] in
            let em1 = load_imm_emits ws.borrow-b_cond.new satw.borrow-load_imm.new 9 (signed_min_spec known.args.ity)
              (subst (λ v. EmitsLoadImm ws.borrow-b_cond.new satw.borrow-load_imm.new 9 v) satw.signed_min.ensures.value satw.load_imm.ensures.value)
              (satw.load_imm.ensures.words ∙ ap (λ v. ws.borrow-b_cond.new.words ++ imm_words 9 v) satw.signed_min.ensures.value) in
            let (nl2, n2_l, n2_w, n2_p, n2_f, n2_a, n2_x, n2_s) = satw.new_label-not_min.ensures.value in
            let ecmpr = subst (λ r. EmitsWords satw.borrow-new_label-then-matches.new satw.borrow-emit-then-matches.new [ r ])
              satw.cmp_reg.ensures.word satw.emit-then-matches.ensures.value in
            let (bw2, bp2, bl2, bf2, ba2, bx2, bs2) = satw.b_cond-then-matches.ensures.value in
            let em2 = load_imm_emits satw.borrow-b_cond-then-matches.new satw.borrow-load_imm-then-matches.new 0 (signed_max_spec known.args.ity)
              (subst (λ v. EmitsLoadImm satw.borrow-b_cond-then-matches.new satw.borrow-load_imm-then-matches.new 0 v) satw.signed_max.ensures.value satw.load_imm-then-matches.ensures.value)
              (satw.load_imm-then-matches.ensures.words ∙ ap (λ v. satw.borrow-b_cond-then-matches.new.words ++ imm_words 0 v) satw.signed_max.ensures.value) in
            let (bw3, bp3, bl3, bf3, ba3, bx3, bs3) = satw.b.ensures.value in
            let (dw2, da2, dp2, df2, dx2, ds2, dlb2) = satw.bind.ensures.value in
            let eneg' = subst (λ bb. EmitsWords bb ws.borrow-emit-then-is_signed-2.new [ w_neg_reg 0 0 ]) satw.b-is eneg in
            let e2 = emits_two_branch
              ws.borrow-extend_int.new ws.borrow-new_label.new ws.borrow-emit-then-is_signed.new ws.borrow-b_cond.new
              satw.borrow-load_imm.new satw.borrow-new_label-then-matches.new satw.borrow-emit-then-matches.new satw.borrow-b_cond-then-matches.new
              satw.borrow-load_imm-then-matches.new satw.borrow-b.new satw.borrow-bind.new ws.borrow-emit-then-is_signed-2.new
              ws.borrow-bind-then-is_signed.new known.args.b.new
              [ w_cmp_imm 0 0 ] (imm_words 9 (signed_min_spec known.args.ity)) [ w_cmp_reg 0 9 ]
              (imm_words 0 (signed_max_spec known.args.ity)) [ w_neg_reg 0 0 ] (mask_words 0 0 known.args.ity)
              ws.new_label-pos_l.result satw.new_label-not_min.result
              (abs_sat_ge_word known.args.ity) (abs_sat_ne_word known.args.ity) 0x14000002
              (BranchKind.Cond Cond.Ge) (BranchKind.Cond Cond.Ne) BranchKind.B
              hpib1 nl n_l n_w n_p n_f n_x n_s ecmp
              bw1 bp1 bl1 bf1 bx1 bs1 em1
              nl2 n2_l n2_w n2_p n2_f n2_x n2_s ecmpr
              bw2 bp2 bl2 bf2 bx2 bs2 em2
              bw3 bp3 bl3 bf3 bx3 bs3
              dlb2 dw2 dp2 df2 dx2 ds2 eneg'
              dlb1 dw1 dp1 df1 dx1 ds1 emask
              (abs_sat_pw1 known.args.ity hsig hsm) (abs_sat_pw2 known.args.ity hsig hsm) refl in
            let e_all = emits_win_prepend known.args.b.old ws.borrow-extend_int.new known.args.b.new
              (extend_words 0 0 known.args.ity) (abs_sat_words known.args.ity) hpib eext e2 in
            subst (λ mo. EmitsWindow known.args.b.old known.args.b.new (unary_int_words (UnaryOp.Abs mo) known.args.ity)) (sym hmode_sat) e_all
        | inr defw ↦
            let eneg' = subst (λ bb. EmitsWords bb ws.borrow-emit-then-is_signed-2.new [ w_neg_reg 0 0 ]) defw.b-is eneg in
            let e1 = emits_one_branch
              ws.borrow-extend_int.new ws.borrow-new_label.new ws.borrow-emit-then-is_signed.new ws.borrow-b_cond.new
              ws.borrow-emit-then-is_signed-2.new ws.borrow-bind-then-is_signed.new known.args.b.new
              [ w_cmp_imm 0 0 ] [ w_neg_reg 0 0 ] (mask_words 0 0 known.args.ity)
              ws.new_label-pos_l.result 0x5400004a (BranchKind.Cond Cond.Ge)
              hpib1 nl n_l n_w n_p n_f n_x n_s ecmp
              bw1 bp1 bl1 bf1 bx1 bs1 eneg'
              dlb1 dw1 dp1 df1 dx1 ds1 emask refl in
            let e_all = emits_win_prepend known.args.b.old ws.borrow-extend_int.new known.args.b.new
              (extend_words 0 0 known.args.ity) (abs_simple_words known.args.ity) hpib eext e1 in
            elim ws.matches!match-mode.branch [
              | inl mw ↦ absurd (false≢true (sym defw.if-matches.is ∙ mw.value-is))
              | inr mw ↦ elim mw.matches!in_default.is [
                  | inl a ↦ subst (λ mo. EmitsWindow known.args.b.old known.args.b.new (unary_int_words (UnaryOp.Abs mo) known.args.ity)) (sym a.is) e_all
                  | inr (inl a) ↦ subst (λ mo. EmitsWindow known.args.b.old known.args.b.new (unary_int_words (UnaryOp.Abs mo) known.args.ity)) (sym a.is) e_all
                  | inr (inr a) ↦ subst (λ mo. EmitsWindow known.args.b.old known.args.b.new (unary_int_words (UnaryOp.Abs mo) known.args.ity)) (sym a.is) e_all
                ]
            ]
      ] in
      fin_w (UnaryOp.Abs way.in-Abs.field-0) ewin way.in-Abs.is
  | inr ws ↦
      let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ ws.if-is_signed.is in
      absurd (elim (mode_cases way.in-Abs.field-0) [
        | inl m ↦ false≢true (sym (grind_qf only huns) ∙ subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
        | inr (inl m) ↦ false≢true (sym (grind_qf only huns) ∙ subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
        | inr (inr (inl m)) ↦ false≢true (sym (grind_qf only huns) ∙ subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
        | inr (inr (inr m)) ↦ false≢true (subst (λ mo. handled_unary (UnaryOp.Abs mo) known.args.ity ≡ true) m hh_abs)
      ])
]"""


def sat_binary_from_shape(ctor, children, scope0):
    in_op = children[0].name
    in_sat = children[1].name
    if_sig = [c for c in children if c.is_branch and c.name.startswith("if-signed")][0]
    (sp1, sch1), (sp2, sch2) = if_sig.alts
    ext0 = [c for c in sch1 if c.name.startswith("extend_int")][0]
    ext1 = [c for c in sch1 if c.name.startswith("extend_int")][1]
    b_ext0 = re.search(r"new = ([\w!-]+\.new)", ext0.text).group(1)
    b_ext1 = re.search(r"new = ([\w!-]+\.new)", ext1.text).group(1)
    if_b = [c for c in sch1 if c.is_branch and c.name.startswith("if-bits-lt64")][0]
    (_, lch), (_, rch) = if_b.alts
    g_lt = Gen(scope0)
    g_lt.scopes.append(Scope("way", children))
    g_lt.scopes.append(Scope("sw", sch1))
    g_lt.scopes.append(Scope("bw", lch))
    start_lt = f"sw.{b_ext1}"
    lt_steps, lt_end = g_lt.block(lch, start_lt)
    lt_proof, lt_ws, lt_end = g_lt.chain(lt_steps, start_lt)
    lt_proof = lt_proof.replace("⟪ity⟫", "known.args.ity")
    nl = [c for c in rch if c.name.startswith("new_label")][0]
    b_nl = re.search(r"new = ([\w!-]+\.new)", nl.text).group(1)
    br = [c for c in rch if c.name.startswith("b_cond")][0]
    b_br_old = re.search(r"old = ([\w!-]+\.new)", br.text).group(1)
    b_br_new = re.search(r"new = ([\w!-]+\.new)", br.text).group(1)
    br_cond = re.search(r"cond = Cond-make-(\w+)", br.text).group(1)
    bd = [c for c in rch if c.name.startswith("bind")][0]
    b_bd_old = re.search(r"old = ([\w!-]+\.new)", bd.text).group(1)
    b_bd_new = re.search(r"new = ([\w!-]+\.new)", bd.text).group(1)
    idx_nl, idx_br, idx_bd = rch.index(nl), rch.index(br), rch.index(bd)
    g_r = Gen(scope0)
    g_r.scopes.append(Scope("way", children))
    g_r.scopes.append(Scope("sw", sch1))
    g_r.scopes.append(Scope("bw", rch))
    pre0_nodes, pre1_nodes = rch[:idx_nl], rch[idx_nl + 1:idx_br]
    mid_nodes, post_nodes = rch[idx_br + 1:idx_bd], rch[idx_bd + 1:]
    p0_steps, p0_end = g_r.block(pre0_nodes, f"sw.{b_ext1}")
    p0_proof, p0_ws, p0_end = g_r.chain(p0_steps, f"sw.{b_ext1}")
    p1_steps, p1_end = g_r.block(pre1_nodes, f"bw.{b_nl}")
    p1_proof, p1_ws, p1_end = g_r.chain(p1_steps, f"bw.{b_nl}")
    m_steps, m_end = g_r.block(mid_nodes, f"bw.{b_br_new}")
    m_proof, m_ws, m_end = g_r.chain(m_steps, f"bw.{b_br_new}")
    po_steps, po_end = g_r.block(post_nodes, f"bw.{b_bd_new}")
    po_proof, po_ws, po_end = g_r.chain(po_steps, f"bw.{b_bd_new}")
    w_br_hex = "0x54000120" if ctor == "Mul" else "0x54000107"
    sat_name = {"Add": "sat_add_i64_words", "Sub": "sat_sub_i64_words", "Mul": "sat_mul_i64_words"}[ctor]
    p0_p = (p0_proof or f"emits_none sw.{b_ext1} sw.{b_ext1} refl").replace("⟪ity⟫", "known.args.ity")
    p1_p = p1_proof.replace("⟪ity⟫", "known.args.ity")
    m_p = m_proof.replace("⟪ity⟫", "known.args.ity")
    po_p = po_proof.replace("⟪ity⟫", "known.args.ity")
    p0_w = p0_ws.replace("⟪ity⟫", "known.args.ity")
    p1_w = p1_ws.replace("⟪ity⟫", "known.args.ity")
    m_w = m_ws.replace("⟪ity⟫", "known.args.ity")
    po_w = po_ws.replace("⟪ity⟫", "known.args.ity")
    lt_ws_r = lt_ws.replace("⟪ity⟫", "known.args.ity")
    g_u = Gen(scope0)
    g_u.scopes.append(Scope("way", children))
    g_u.scopes.append(Scope("uw", sch2))
    u_steps, u_end = g_u.block(sch2, "known.args.b.old")
    u_proof, u_ws, u_end = g_u.chain(u_steps, "known.args.b.old")
    u_proof = u_proof.replace("⟪ity⟫", "known.args.ity")
    u_ws = u_ws.replace("⟪ity⟫", "known.args.ity")
    same = f"way.{in_op}.is ∙ ap BinaryOp.{ctor} way.{in_sat}.is"
    sat_win = f"""let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = bw.{nl.name}.ensures.value in
let (brw, brp, brl, brf, bra, brx, brs) = bw.{br.name}.ensures.value in
let (dw, da, dp, df, dx, ds, dlb) = bw.{bd.name}.ensures.value in
let e_p0 : EmitsWords sw.{b_ext1} {p0_end} ({p0_w}) = {p0_p} in
let e_p1 : EmitsWords bw.{b_nl} bw.{b_br_old} ({p1_w}) = {p1_p} in
let e_m : EmitsWords bw.{b_br_new} bw.{b_bd_old} ({m_w}) = {m_p} in
let e_po : EmitsWords bw.{b_bd_new} known.args.b.new ({po_w}) = {po_p} in
let e_pre0 = emits_seq known.args.b.old sw.{b_ext1} {p0_end} eext e_p0 in
let hpib_p0 = buf_app_patches_in_bounds known.args.b.old {p0_end} hpib (buf_app_of_words known.args.b.old {p0_end} _ e_pre0) in
let hpw_ok : patch_word (BranchKind.Cond Cond.{br_cond}) (pos (1 + length ({m_w}))) ≡ some {w_br_hex} =
  subst (λ t. patch_word (BranchKind.Cond Cond.{br_cond}) (pos (1 + length ({m_w.replace('known.args.ity', 't')}))) ≡ some {w_br_hex}) (sym hity64) refl in
let e_br = emits_one_branch {p0_end} bw.{b_nl} bw.{b_br_old} bw.{b_br_new} bw.{b_bd_old} bw.{b_bd_new} known.args.b.new
  ({p1_w}) ({m_w}) ({po_w}) bw.{nl.name}.result {w_br_hex} (BranchKind.Cond Cond.{br_cond})
  hpib_p0 nl n_l n_w n_p n_f n_x n_s e_p1 brw brp brl brf brx brs e_m dlb dw dp df dx ds e_po hpw_ok in
let e_br' = emits_win_prepend sw.{b_ext1} {p0_end} known.args.b.new ({p0_w}) ({p1_w} ++ (({w_br_hex} ∷ {m_w}) ++ {po_w}))
  (buf_app_patches_in_bounds known.args.b.old sw.{b_ext1} hpib (buf_app_of_words known.args.b.old sw.{b_ext1} _ eext)) e_p0 e_br in
let e_br64 : EmitsWindow sw.{b_ext1} known.args.b.new {sat_name} =
  subst (λ t. EmitsWindow sw.{b_ext1} known.args.b.new ({p0_w.replace('known.args.ity', 't')} ++ ({p1_w.replace('known.args.ity', 't')} ++ (({w_br_hex} ∷ {m_w.replace('known.args.ity', 't')}) ++ {po_w.replace('known.args.ity', 't')})))) hity64 e_br' in
let e_all = emits_win_prepend known.args.b.old sw.{b_ext1} known.args.b.new (extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) {sat_name} hpib eext e_br64 in
subst (λ c. EmitsWindow known.args.b.old known.args.b.new ((extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) ++ cond c ({lt_ws_r}) ({sat_name}))) (sym hc) e_all"""
    return f"""let hb = (known.int_bits-bits.ensures.value ∙ bits_agree known.args.ity) in
let hs = (known.is_int_signed-signed.ensures.value ∙ signed_agree known.args.ity) in
let hsm : small_int known.args.ity ≡ true =
  subst (λ o. handled_binary_any o known.args.ity ≡ true) ({same}) hhandled in
let ew : EmitsWindow known.args.b.old known.args.b.new (binary_int_words (BinaryOp.{ctor} Mode.Saturating) known.args.ity) = elim way.{if_sig.name}.branch [
  | inl sw ↦
      let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ sw.{if_sig.name}.is in
      let eext = emits_seq known.args.b.old sw.{b_ext0} sw.{b_ext1} sw.{ext0.name}.ensures.value sw.{ext1.name}.ensures.value in
      let e_s : EmitsWindow known.args.b.old known.args.b.new ((extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) ++ cond (ltb (bits_spec known.args.ity) 64) ({lt_ws_r}) ({sat_name})) = elim sw.{if_b.name}.branch [
        | inl bw ↦
            let hc : ltb (bits_spec known.args.ity) 64 ≡ true = grind_qf only (bw.{lch[0].name}.is, hb) in
            let e_lt = emits_seq known.args.b.old sw.{b_ext1} known.args.b.new eext ({lt_proof}) in
            subst (λ c. EmitsWindow known.args.b.old known.args.b.new ((extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) ++ cond c ({lt_ws_r}) ({sat_name})))
              (sym hc) (emits_window known.args.b.old known.args.b.new _ hpib e_lt)
        | inr bw ↦
            let hc : ltb (bits_spec known.args.ity) 64 ≡ false = grind_qf only (bw.{rch[0].name}.is, hb) in
            let hity64 : known.args.ity ≡ IntTy.I64 =
              elim known.args.ity as (λ t. known.args.ity ≡ t → is_signed_spec t ≡ true → ltb (bits_spec t) 64 ≡ false → small_int t ≡ true → t ≡ IntTy.I64) [
                | IntTy.I64 ↦ λ _ _ _ _. refl
                | IntTy.U8 ↦ λ _ h _ _. absurd (false≢true h) | IntTy.U16 ↦ λ _ h _ _. absurd (false≢true h)
                | IntTy.U32 ↦ λ _ h _ _. absurd (false≢true h) | IntTy.U64 ↦ λ _ h _ _. absurd (false≢true h)
                | IntTy.U128 ↦ λ _ h _ _. absurd (false≢true h)
                | IntTy.I8 ↦ λ _ _ h _. absurd (false≢true (sym h)) | IntTy.I16 ↦ λ _ _ h _. absurd (false≢true (sym h))
                | IntTy.I32 ↦ λ _ _ h _. absurd (false≢true (sym h)) | IntTy.I128 ↦ λ _ _ _ h. absurd (false≢true h)
              ] refl hsig hc hsm in
            {sat_win}
      ] in
      subst (λ s. EmitsWindow known.args.b.old known.args.b.new (cond s ((extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) ++ cond (ltb (bits_spec known.args.ity) 64) ({lt_ws_r}) ({sat_name})) ({u_ws}))) (sym hsig) e_s
  | inr uw ↦
      let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ uw.{if_sig.name}.is in
      let eu = emits_window known.args.b.old known.args.b.new ({u_ws}) hpib ({u_proof}) in
      subst (λ s. EmitsWindow known.args.b.old known.args.b.new (cond s ((extend_words 0 0 known.args.ity ++ extend_words 1 1 known.args.ity) ++ cond (ltb (bits_spec known.args.ity) 64) ({lt_ws_r}) ({sat_name})) ({u_ws}))) (sym huns) eu
] in
fin_w (BinaryOp.{ctor} Mode.Saturating) ew ({same}) (subst (λ o. handled_binary_any o known.args.ity ≡ true) ({same}) hhandled)"""


def rol_arm_proof():
    return """let hb = (known.int_bits-bits.ensures.value ∙ bits_agree known.args.ity) in
let em0 = way.mask_int-in-RotateLeft.ensures.value in
let esub1 = wsub_eq way.wrapping_sub-in-RotateLeft.result known.int_bits-bits.result (bits_spec known.args.ity) 1 way.wrapping_sub-in-RotateLeft.ensures.exact hb (bits_ge8 known.args.ity) omega in
let eli1 = subst (λ v. EmitsWords way.borrow-mask_int-in-RotateLeft.new way.borrow-load_imm-in-RotateLeft.new (imm_words 9 v)) esub1
  (load_imm_emits way.borrow-mask_int-in-RotateLeft.new way.borrow-load_imm-in-RotateLeft.new 9 way.wrapping_sub-in-RotateLeft.result way.load_imm-in-RotateLeft.ensures.value way.load_imm-in-RotateLeft.ensures.words) in
let ea1 = subst (λ r. EmitsWords way.borrow-load_imm-in-RotateLeft.new way.borrow-emit-in-RotateLeft.new [ r ]) way.and_reg-in-RotateLeft.ensures.word way.emit-in-RotateLeft.ensures.value in
let emz = subst (λ r. EmitsWords way.borrow-emit-in-RotateLeft.new way.borrow-emit-in-RotateLeft-2.new [ r ]) (way.movz-in-RotateLeft.ensures.word ∙ ap (λ n. w_movz 9 n 0) hb) way.emit-in-RotateLeft-2.ensures.value in
let esr = subst (λ r. EmitsWords way.borrow-emit-in-RotateLeft-2.new way.borrow-emit-in-RotateLeft-3.new [ r ]) way.sub_reg-in-RotateLeft.ensures.word way.emit-in-RotateLeft-3.ensures.value in
let esub2 = wsub_eq way.wrapping_sub-in-RotateLeft-2.result known.int_bits-bits.result (bits_spec known.args.ity) 1 way.wrapping_sub-in-RotateLeft-2.ensures.exact hb (bits_ge8 known.args.ity) omega in
let eli2 = subst (λ v. EmitsWords way.borrow-emit-in-RotateLeft-3.new way.borrow-load_imm-in-RotateLeft-2.new (imm_words 9 v)) esub2
  (load_imm_emits way.borrow-emit-in-RotateLeft-3.new way.borrow-load_imm-in-RotateLeft-2.new 9 way.wrapping_sub-in-RotateLeft-2.result way.load_imm-in-RotateLeft-2.ensures.value way.load_imm-in-RotateLeft-2.ensures.words) in
let ea2 = subst (λ r. EmitsWords way.borrow-load_imm-in-RotateLeft-2.new way.borrow-emit-in-RotateLeft-4.new [ r ]) way.and_reg-in-RotateLeft-2.ensures.word way.emit-in-RotateLeft-4.ensures.value in
let pre_ws = (mask_words 0 0 known.args.ity ++ (imm_words 9 (bits_spec known.args.ity - 1) ++ ([ w_and_reg 1 1 9 ] ++ ([ w_movz 9 (bits_spec known.args.ity) 0 ] ++ ([ w_sub_reg 2 9 1 ] ++ (imm_words 9 (bits_spec known.args.ity - 1) ++ [ w_and_reg 2 2 9 ])))))) in
let epre = emits_seq known.args.b.old way.borrow-mask_int-in-RotateLeft.new way.borrow-emit-in-RotateLeft-4.new em0
  (emits_seq way.borrow-mask_int-in-RotateLeft.new way.borrow-load_imm-in-RotateLeft.new way.borrow-emit-in-RotateLeft-4.new eli1
    (emits_seq way.borrow-load_imm-in-RotateLeft.new way.borrow-emit-in-RotateLeft.new way.borrow-emit-in-RotateLeft-4.new ea1
      (emits_seq way.borrow-emit-in-RotateLeft.new way.borrow-emit-in-RotateLeft-2.new way.borrow-emit-in-RotateLeft-4.new emz
        (emits_seq way.borrow-emit-in-RotateLeft-2.new way.borrow-emit-in-RotateLeft-3.new way.borrow-emit-in-RotateLeft-4.new esr
          (emits_seq way.borrow-emit-in-RotateLeft-3.new way.borrow-load_imm-in-RotateLeft-2.new way.borrow-emit-in-RotateLeft-4.new eli2 ea2))))) in
let ew : EmitsWindow known.args.b.old known.args.b.new (binary_int_words BinaryOp.RotateLeft known.args.ity) = elim way.if-bits-eq64-in-RotateLeft.branch [
  | inl w ↦
      let hc : eqb (bits_spec known.args.ity) 64 ≡ true = grind_qf only (w.if-bits-eq64-in-RotateLeft.is, hb) in
      let er = subst (λ r. EmitsWords way.borrow-emit-in-RotateLeft-4.new known.args.b.new [ r ]) w.rorv.ensures.word w.emit-then-bits-eq64-5.ensures.value in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv 0 0 2 ] (cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 2 ] (rol_small_words known.args.ity))))
        (sym hc) (emits_window known.args.b.old known.args.b.new _ hpib (emits_seq known.args.b.old way.borrow-emit-in-RotateLeft-4.new known.args.b.new epre er))
  | inr w ↦
      let hc64 : eqb (bits_spec known.args.ity) 64 ≡ false = grind_qf only (w.if-bits-eq64-in-RotateLeft.is, hb) in
      let e32 : EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 2 ] (rol_small_words known.args.ity)) = elim w.if-bits-eq32.branch [
        | inl w2 ↦
            let hc32 : eqb (bits_spec known.args.ity) 32 ≡ true = grind_qf only (w2.if-bits-eq32.is, hb) in
            let er = subst (λ r. EmitsWords way.borrow-emit-in-RotateLeft-4.new known.args.b.new [ r ]) w2.rorv32.ensures.word w2.emit-then-bits-eq32.ensures.value in
            subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv32 0 0 2 ] (rol_small_words known.args.ity)))
              (sym hc32) (emits_window known.args.b.old known.args.b.new _ hpib (emits_seq known.args.b.old way.borrow-emit-in-RotateLeft-4.new known.args.b.new epre er))
        | inr w2 ↦
            let hc32 : eqb (bits_spec known.args.ity) 32 ≡ false = grind_qf only (w2.if-bits-eq32.is, hb) in
            let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = w2.new_label-done.ensures.value in
            let (bw, bp, bl, bf, ba, bx, bs) = w2.cbz.ensures.value in
            let el = subst (λ r. EmitsWords w2.borrow-cbz.new w2.borrow-emit-else-bits-eq32.new [ r ]) w2.lslv-else-bits-eq32.ensures.word w2.emit-else-bits-eq32.ensures.value in
            let er = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-2.new [ r ]) w2.lsrv-else-bits-eq32.ensures.word w2.emit-else-bits-eq32-2.ensures.value in
            let eo = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32-2.new w2.borrow-emit-else-bits-eq32-3.new [ r ]) w2.orr_reg-else-bits-eq32.ensures.word w2.emit-else-bits-eq32-3.ensures.value in
            let emid = emits_seq w2.borrow-cbz.new w2.borrow-emit-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-3.new el
              (emits_seq w2.borrow-emit-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-2.new w2.borrow-emit-else-bits-eq32-3.new er eo) in
            let (dw, da, dp, df, dx, ds, dlb) = w2.bind-else-bits-eq32.ensures.value in
            let emk = w2.mask_int-else-bits-eq32.ensures.value in
            let hpib1 = buf_app_patches_in_bounds known.args.b.old way.borrow-emit-in-RotateLeft-4.new hpib (buf_app_of_words known.args.b.old way.borrow-emit-in-RotateLeft-4.new pre_ws epre) in
            let ebr = emits_one_branch way.borrow-emit-in-RotateLeft-4.new w2.borrow-new_label-else-bits-eq32.new w2.borrow-new_label-else-bits-eq32.new
              w2.borrow-cbz.new w2.borrow-emit-else-bits-eq32-3.new w2.borrow-bind-else-bits-eq32.new known.args.b.new
              [] [ w_lslv 3 0 1, w_lsrv 4 0 2, w_orr_reg 0 3 4 ] (mask_words 0 0 known.args.ity)
              w2.new_label-done.result 0xb4000081 (BranchKind.Cbz 1)
              hpib1 nl n_l n_w n_p n_f n_x n_s (emits_none w2.borrow-new_label-else-bits-eq32.new w2.borrow-new_label-else-bits-eq32.new refl)
              bw bp bl bf bx bs emid dlb dw dp df dx ds emk refl in
            subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv32 0 0 2 ] (rol_small_words known.args.ity)))
              (sym hc32) (emits_win_prepend known.args.b.old way.borrow-emit-in-RotateLeft-4.new known.args.b.new pre_ws (rol_small_words known.args.ity) hpib epre ebr)
      ] in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv 0 0 2 ] (cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 2 ] (rol_small_words known.args.ity))))
        (sym hc64) e32
] in
fin_w BinaryOp.RotateLeft ew way.in-RotateLeft.is (subst (λ o. handled_binary_any o known.args.ity ≡ true) way.in-RotateLeft.is hhandled)"""


def ror_arm_proof():
    return """let hb = (known.int_bits-bits.ensures.value ∙ bits_agree known.args.ity) in
let em0 = way.mask_int-in-RotateRight.ensures.value in
let esub1 = wsub_eq way.wrapping_sub-in-RotateRight.result known.int_bits-bits.result (bits_spec known.args.ity) 1 way.wrapping_sub-in-RotateRight.ensures.exact hb (bits_ge8 known.args.ity) omega in
let eli1 = subst (λ v. EmitsWords way.borrow-mask_int-in-RotateRight.new way.borrow-load_imm-in-RotateRight.new (imm_words 9 v)) esub1
  (load_imm_emits way.borrow-mask_int-in-RotateRight.new way.borrow-load_imm-in-RotateRight.new 9 way.wrapping_sub-in-RotateRight.result way.load_imm-in-RotateRight.ensures.value way.load_imm-in-RotateRight.ensures.words) in
let ea1 = subst (λ r. EmitsWords way.borrow-load_imm-in-RotateRight.new way.borrow-emit-in-RotateRight.new [ r ]) way.and_reg-in-RotateRight.ensures.word way.emit-in-RotateRight.ensures.value in
let pre_ws = (mask_words 0 0 known.args.ity ++ (imm_words 9 (bits_spec known.args.ity - 1) ++ [ w_and_reg 1 1 9 ])) in
let epre = emits_seq known.args.b.old way.borrow-mask_int-in-RotateRight.new way.borrow-emit-in-RotateRight.new em0
  (emits_seq way.borrow-mask_int-in-RotateRight.new way.borrow-load_imm-in-RotateRight.new way.borrow-emit-in-RotateRight.new eli1 ea1) in
let ew : EmitsWindow known.args.b.old known.args.b.new (binary_int_words BinaryOp.RotateRight known.args.ity) = elim way.if-bits-eq64-in-RotateRight.branch [
  | inl w ↦
      let hc : eqb (bits_spec known.args.ity) 64 ≡ true = grind_qf only (w.if-bits-eq64-in-RotateRight.is, hb) in
      let er = subst (λ r. EmitsWords way.borrow-emit-in-RotateRight.new known.args.b.new [ r ]) w.rorv-then-bits-eq64.ensures.word w.emit-then-bits-eq64-6.ensures.value in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv 0 0 1 ] (cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 1 ] (ror_small_words known.args.ity))))
        (sym hc) (emits_window known.args.b.old known.args.b.new _ hpib (emits_seq known.args.b.old way.borrow-emit-in-RotateRight.new known.args.b.new epre er))
  | inr w ↦
      let hc64 : eqb (bits_spec known.args.ity) 64 ≡ false = grind_qf only (w.if-bits-eq64-in-RotateRight.is, hb) in
      let e32 : EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 1 ] (ror_small_words known.args.ity)) = elim w.if-bits-eq32-else-bits-eq64.branch [
        | inl w2 ↦
            let hc32 : eqb (bits_spec known.args.ity) 32 ≡ true = grind_qf only (w2.if-bits-eq32-else-bits-eq64.is, hb) in
            let er = subst (λ r. EmitsWords way.borrow-emit-in-RotateRight.new known.args.b.new [ r ]) w2.rorv32-then-bits-eq32.ensures.word w2.emit-then-bits-eq32-2.ensures.value in
            subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv32 0 0 1 ] (ror_small_words known.args.ity)))
              (sym hc32) (emits_window known.args.b.old known.args.b.new _ hpib (emits_seq known.args.b.old way.borrow-emit-in-RotateRight.new known.args.b.new epre er))
        | inr w2 ↦
            let hc32 : eqb (bits_spec known.args.ity) 32 ≡ false = grind_qf only (w2.if-bits-eq32-else-bits-eq64.is, hb) in
            let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = w2.new_label-done-else-bits-eq32.ensures.value in
            let (bw, bp, bl, bf, ba, bx, bs) = w2.cbz-else-bits-eq32.ensures.value in
            let emz = subst (λ r. EmitsWords w2.borrow-cbz-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-4.new [ r ]) (w2.movz-else-bits-eq32.ensures.word ∙ ap (λ n. w_movz 9 n 0) hb) w2.emit-else-bits-eq32-4.ensures.value in
            let esr = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32-4.new w2.borrow-emit-else-bits-eq32-5.new [ r ]) w2.sub_reg-else-bits-eq32.ensures.word w2.emit-else-bits-eq32-5.ensures.value in
            let er1 = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32-5.new w2.borrow-emit-else-bits-eq32-6.new [ r ]) w2.lsrv-else-bits-eq32-2.ensures.word w2.emit-else-bits-eq32-6.ensures.value in
            let el1 = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32-6.new w2.borrow-emit-else-bits-eq32-7.new [ r ]) w2.lslv-else-bits-eq32-2.ensures.word w2.emit-else-bits-eq32-7.ensures.value in
            let eo1 = subst (λ r. EmitsWords w2.borrow-emit-else-bits-eq32-7.new w2.borrow-emit-else-bits-eq32-8.new [ r ]) w2.orr_reg-else-bits-eq32-2.ensures.word w2.emit-else-bits-eq32-8.ensures.value in
            let emid = emits_seq w2.borrow-cbz-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-4.new w2.borrow-emit-else-bits-eq32-8.new emz
              (emits_seq w2.borrow-emit-else-bits-eq32-4.new w2.borrow-emit-else-bits-eq32-5.new w2.borrow-emit-else-bits-eq32-8.new esr
                (emits_seq w2.borrow-emit-else-bits-eq32-5.new w2.borrow-emit-else-bits-eq32-6.new w2.borrow-emit-else-bits-eq32-8.new er1
                  (emits_seq w2.borrow-emit-else-bits-eq32-6.new w2.borrow-emit-else-bits-eq32-7.new w2.borrow-emit-else-bits-eq32-8.new el1 eo1))) in
            let (dw, da, dp, df, dx, ds, dlb) = w2.bind-else-bits-eq32-2.ensures.value in
            let emk = w2.mask_int-else-bits-eq32-2.ensures.value in
            let hpib1 = buf_app_patches_in_bounds known.args.b.old way.borrow-emit-in-RotateRight.new hpib (buf_app_of_words known.args.b.old way.borrow-emit-in-RotateRight.new pre_ws epre) in
            let ebr = emits_one_branch way.borrow-emit-in-RotateRight.new w2.borrow-new_label-else-bits-eq32-2.new w2.borrow-new_label-else-bits-eq32-2.new
              w2.borrow-cbz-else-bits-eq32.new w2.borrow-emit-else-bits-eq32-8.new w2.borrow-bind-else-bits-eq32-2.new known.args.b.new
              [] [ w_movz 9 (bits_spec known.args.ity) 0, w_sub_reg 2 9 1, w_lsrv 3 0 1, w_lslv 4 0 2, w_orr_reg 0 3 4 ] (mask_words 0 0 known.args.ity)
              w2.new_label-done-else-bits-eq32.result 0xb40000c1 (BranchKind.Cbz 1)
              hpib1 nl n_l n_w n_p n_f n_x n_s (emits_none w2.borrow-new_label-else-bits-eq32-2.new w2.borrow-new_label-else-bits-eq32-2.new refl)
              bw bp bl bf bx bs emid dlb dw dp df dx ds emk refl in
            subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv32 0 0 1 ] (ror_small_words known.args.ity)))
              (sym hc32) (emits_win_prepend known.args.b.old way.borrow-emit-in-RotateRight.new known.args.b.new pre_ws (ror_small_words known.args.ity) hpib epre ebr)
      ] in
      subst (λ c. EmitsWindow known.args.b.old known.args.b.new (pre_ws ++ cond c [ w_rorv 0 0 1 ] (cond (eqb (bits_spec known.args.ity) 32) [ w_rorv32 0 0 1 ] (ror_small_words known.args.ity))))
        (sym hc64) e32
] in
fin_w BinaryOp.RotateRight ew way.in-RotateRight.is (subst (λ o. handled_binary_any o known.args.ity ≡ true) way.in-RotateRight.is hhandled)"""

def div_arm_proof():
    return """let hmode_all : (way.in-Div.field-0 ≡ Mode.Strict) ⊎ (way.in-Div.field-0 ≡ Mode.Wrapping) ⊎ (way.in-Div.field-0 ≡ Mode.Saturating) ⊎ (way.in-Div.field-0 ≡ Mode.AnyNan) = mode_cases way.in-Div.field-0 in
let hh_div : handled_div_rem (BinaryOp.Div way.in-Div.field-0) known.args.ity ≡ true = subst (λ o. handled_binary_any o known.args.ity ≡ true) way.in-Div.is hhandled in
elim hmode_all [
  | inr (inr (inr man)) ↦ absurd (false≢true (subst (λ mo. handled_div_rem (BinaryOp.Div mo) known.args.ity ≡ true) man hh_div))
  | inl m ↦
      let hmode : (way.in-Div.field-0 ≡ Mode.Strict) ⊎ (way.in-Div.field-0 ≡ Mode.Wrapping) ⊎ (way.in-Div.field-0 ≡ Mode.Saturating) = inl m in
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Div mo) known.args.ity ≡ true) m hh_div in
      let hs = known.is_int_signed-signed.ensures.value ∙ signed_agree known.args.ity in
      let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = way.new_label-nz.ensures.value in
      let (c4w, c4p, c4l, c4f, _, c4x, c4s) = way.cbnz.ensures.value in
      let hjm = subst (λ t. EmitsBranchTo way.borrow-cbnz.new way.borrow-jump_item.new t false) way.rt_key.ensures.value way.jump_item.ensures.value in
      let (c6w, _, c6p, c6f, c6x, c6s, c6lb) = way.bind-in-Div.ensures.value in
      let epost : EmitsWords way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) =
        elim way.after-if-signed-in-Div.branch [
          | inl satw ↦
              let hm_sat : way.in-Div.field-0 ≡ Mode.Saturating = elim satw.matches!after-match-op.branch [ | inl mw ↦ mw.matches!in-Saturating.is | inr mw ↦ absurd (false≢true (sym mw.value-is ∙ satw.matches!if.is)) ] in
              absurd (false≢true (grind_qf only (m, hm_sat)))
          | inr nsw ↦
              let ep : EmitsWords way.borrow-bind-in-Div.new nsw.if-signed-else-signed.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) = elim nsw.if-signed-else-signed.branch [
                | inl sw ↦
                    let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ sw.if-signed-else-signed.is in
                    let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new [ r ]) sw.sdiv.ensures.word sw.emit-then-signed.ensures.value in
                    subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym sw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym hsig) (subst (λ mo. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new (cond (is_sat_mode_dr mo) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ])) (sym m) e1))
                | inr uw ↦
                    let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ uw.if-signed-else-signed.is in
                    let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new [ r ]) uw.udiv.ensures.word uw.emit-else-signed-6.ensures.value in
                    subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym uw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym huns) e1)
              ] in
              subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym nsw.b-is) ep
        ] in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Div.is)
        (mk_div way.in-Div.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Div.new way.borrow-extend_int-in-Div-2.new way.borrow-new_label-in-Div.new way.borrow-cbnz.new way.borrow-jump_item.new way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b known.args.b.new way.new_label-nz.result hmode hsm hpib way.extend_int-in-Div.ensures.value way.extend_int-in-Div-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Div.ensures.value)
  | inr (inl m) ↦
      let hmode : (way.in-Div.field-0 ≡ Mode.Strict) ⊎ (way.in-Div.field-0 ≡ Mode.Wrapping) ⊎ (way.in-Div.field-0 ≡ Mode.Saturating) = inr (inl m) in
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Div mo) known.args.ity ≡ true) m hh_div in
      let hs = known.is_int_signed-signed.ensures.value ∙ signed_agree known.args.ity in
      let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = way.new_label-nz.ensures.value in
      let (c4w, c4p, c4l, c4f, _, c4x, c4s) = way.cbnz.ensures.value in
      let hjm = subst (λ t. EmitsBranchTo way.borrow-cbnz.new way.borrow-jump_item.new t false) way.rt_key.ensures.value way.jump_item.ensures.value in
      let (c6w, _, c6p, c6f, c6x, c6s, c6lb) = way.bind-in-Div.ensures.value in
      let epost : EmitsWords way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) =
        elim way.after-if-signed-in-Div.branch [
          | inl satw ↦
              let hm_sat : way.in-Div.field-0 ≡ Mode.Saturating = elim satw.matches!after-match-op.branch [ | inl mw ↦ mw.matches!in-Saturating.is | inr mw ↦ absurd (false≢true (sym mw.value-is ∙ satw.matches!if.is)) ] in
              absurd (false≢true (grind_qf only (m, hm_sat)))
          | inr nsw ↦
              let ep : EmitsWords way.borrow-bind-in-Div.new nsw.if-signed-else-signed.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) = elim nsw.if-signed-else-signed.branch [
                | inl sw ↦
                    let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ sw.if-signed-else-signed.is in
                    let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new [ r ]) sw.sdiv.ensures.word sw.emit-then-signed.ensures.value in
                    subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym sw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym hsig) (subst (λ mo. EmitsWords way.borrow-bind-in-Div.new sw.borrow-emit-then-signed.new (cond (is_sat_mode_dr mo) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ])) (sym m) e1))
                | inr uw ↦
                    let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ uw.if-signed-else-signed.is in
                    let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new [ r ]) uw.udiv.ensures.word uw.emit-else-signed-6.ensures.value in
                    subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym uw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym huns) e1)
              ] in
              subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym nsw.b-is) ep
        ] in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Div.is)
        (mk_div way.in-Div.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Div.new way.borrow-extend_int-in-Div-2.new way.borrow-new_label-in-Div.new way.borrow-cbnz.new way.borrow-jump_item.new way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b known.args.b.new way.new_label-nz.result hmode hsm hpib way.extend_int-in-Div.ensures.value way.extend_int-in-Div-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Div.ensures.value)
  | inr (inr (inl m)) ↦
      let hmode : (way.in-Div.field-0 ≡ Mode.Strict) ⊎ (way.in-Div.field-0 ≡ Mode.Wrapping) ⊎ (way.in-Div.field-0 ≡ Mode.Saturating) = inr (inr m) in
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Div mo) known.args.ity ≡ true) m hh_div in
      let hs = known.is_int_signed-signed.ensures.value ∙ signed_agree known.args.ity in
      let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = way.new_label-nz.ensures.value in
      let (c4w, c4p, c4l, c4f, _, c4x, c4s) = way.cbnz.ensures.value in
      let hjm = subst (λ t. EmitsBranchTo way.borrow-cbnz.new way.borrow-jump_item.new t false) way.rt_key.ensures.value way.jump_item.ensures.value in
      let (c6w, _, c6p, c6f, c6x, c6s, c6lb) = way.bind-in-Div.ensures.value in
      let epost : EmitsWords way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) =
        elim way.after-if-signed-in-Div.branch [
          | inl satw ↦
              let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ satw.if-signed-in-Div.is in
              let e1 = satw.emit_saturating_sdiv.ensures.value in
              subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym satw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new satw.borrow-emit_saturating_sdiv.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym hsig) (subst (λ mo. EmitsWords way.borrow-bind-in-Div.new satw.borrow-emit_saturating_sdiv.new (cond (is_sat_mode_dr mo) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ])) (sym m) e1))
          | inr nsw ↦
              let ep : EmitsWords way.borrow-bind-in-Div.new nsw.if-signed-else-signed.b (cond (is_signed_spec known.args.ity) (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ]) = elim nsw.if-signed-else-signed.branch [
                | inl sw ↦
                    let hnosat : way.in-Div.field-0 ≡ Mode.Saturating → ⊥ = λ hs0.
                      elim nsw.not-then-signed.branch [
                        | inl wf ↦ absurd (false≢true (sym wf.if-signed-in-Div.is ∙ sw.if-signed-else-signed.is))
                        | inr wt ↦ elim wt.matches!after-match-op.branch [
                            | inl mw ↦ absurd (false≢true (sym wt.matches!if.is ∙ mw.value-is))
                            | inr mw ↦ elim mw.matches!not-in-Div.branch [
                                | inl wd ↦ absurd (grind_qf only (wd.matches!in_default.is, way.in-Div.is))
                                | inr wd ↦ absurd (grind_qf only (wd.matches!in_default-op.is, hs0))
                              ]
                          ]
                      ] in
                    absurd (hnosat m)
                | inr uw ↦
                    let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ uw.if-signed-else-signed.is in
                    let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new [ r ]) uw.udiv.ensures.word uw.emit-else-signed-6.ensures.value in
                    subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym uw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Div.new uw.borrow-emit-else-signed-6.new (cond sg (cond (is_sat_mode_dr way.in-Div.field-0) (sat_sdiv_words known.args.ity) [ w_sdiv 0 0 1 ]) [ w_udiv 0 0 1 ])) (sym huns) e1)
              ] in
              subst (λ bb. EmitsWords way.borrow-bind-in-Div.new bb _) (sym nsw.b-is) ep
        ] in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Div.is)
        (mk_div way.in-Div.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Div.new way.borrow-extend_int-in-Div-2.new way.borrow-new_label-in-Div.new way.borrow-cbnz.new way.borrow-jump_item.new way.borrow-bind-in-Div.new way.after-if-signed-in-Div.b known.args.b.new way.new_label-nz.result hmode hsm hpib way.extend_int-in-Div.ensures.value way.extend_int-in-Div-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Div.ensures.value)
]"""


def rem_arm_proof():
    return """let hmode_all : (way.in-Rem.field-0 ≡ Mode.Strict) ⊎ (way.in-Rem.field-0 ≡ Mode.Wrapping) ⊎ (way.in-Rem.field-0 ≡ Mode.Saturating) ⊎ (way.in-Rem.field-0 ≡ Mode.AnyNan) = mode_cases way.in-Rem.field-0 in
let hh_rem : handled_div_rem (BinaryOp.Rem way.in-Rem.field-0) known.args.ity ≡ true = subst (λ o. handled_binary_any o known.args.ity ≡ true) way.in-Rem.is hhandled in
let hs = known.is_int_signed-signed.ensures.value ∙ signed_agree known.args.ity in
let (nl, n_l, n_w, n_p, n_f, n_a, n_x, n_s) = way.new_label-nz-in-Rem.ensures.value in
let (c4w, c4p, c4l, c4f, _, c4x, c4s) = way.cbnz-in-Rem.ensures.value in
let hjm = subst (λ t. EmitsBranchTo way.borrow-cbnz-in-Rem.new way.borrow-jump_item-in-Rem.new t false) way.rt_key-in-Rem.ensures.value way.jump_item-in-Rem.ensures.value in
let (c6w, _, c6p, c6f, c6x, c6s, c6lb) = way.bind-in-Rem.ensures.value in
let ediv : EmitsWords way.borrow-bind-in-Rem.new way.if-signed-in-Rem.b (cond (is_signed_spec known.args.ity) [ w_sdiv 2 0 1 ] [ w_udiv 2 0 1 ]) =
  elim way.if-signed-in-Rem.branch [
    | inl sw ↦
        let hsig : is_signed_spec known.args.ity ≡ true = sym hs ∙ sw.if-signed-in-Rem.is in
        let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Rem.new sw.borrow-emit-then-signed-2.new [ r ]) sw.sdiv-then-signed.ensures.word sw.emit-then-signed-2.ensures.value in
        subst (λ bb. EmitsWords way.borrow-bind-in-Rem.new bb _) (sym sw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Rem.new sw.borrow-emit-then-signed-2.new (cond sg [ w_sdiv 2 0 1 ] [ w_udiv 2 0 1 ])) (sym hsig) e1)
    | inr uw ↦
        let huns : is_signed_spec known.args.ity ≡ false = sym hs ∙ uw.if-signed-in-Rem.is in
        let e1 = subst (λ r. EmitsWords way.borrow-bind-in-Rem.new uw.borrow-emit-else-signed-7.new [ r ]) uw.udiv-else-signed.ensures.word uw.emit-else-signed-7.ensures.value in
        subst (λ bb. EmitsWords way.borrow-bind-in-Rem.new bb _) (sym uw.b-is) (subst (λ sg. EmitsWords way.borrow-bind-in-Rem.new uw.borrow-emit-else-signed-7.new (cond sg [ w_sdiv 2 0 1 ] [ w_udiv 2 0 1 ])) (sym huns) e1)
  ] in
let emsub = subst (λ r. EmitsWords way.if-signed-in-Rem.b way.borrow-emit-in-Rem.new [ r ]) way.msub.ensures.word way.emit-in-Rem.ensures.value in
let epost = emits_seq way.borrow-bind-in-Rem.new way.if-signed-in-Rem.b way.borrow-emit-in-Rem.new ediv emsub in
elim hmode_all [
  | inl m ↦
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Rem mo) known.args.ity ≡ true) m hh_rem in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Rem.is)
        (mk_rem way.in-Rem.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Rem.new way.borrow-extend_int-in-Rem-2.new way.borrow-new_label-in-Rem.new way.borrow-cbnz-in-Rem.new way.borrow-jump_item-in-Rem.new way.borrow-bind-in-Rem.new way.borrow-emit-in-Rem.new known.args.b.new way.new_label-nz-in-Rem.result (inl m) hsm hpib way.extend_int-in-Rem.ensures.value way.extend_int-in-Rem-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Rem.ensures.value)
  | inr (inl m) ↦
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Rem mo) known.args.ity ≡ true) m hh_rem in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Rem.is)
        (mk_rem way.in-Rem.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Rem.new way.borrow-extend_int-in-Rem-2.new way.borrow-new_label-in-Rem.new way.borrow-cbnz-in-Rem.new way.borrow-jump_item-in-Rem.new way.borrow-bind-in-Rem.new way.borrow-emit-in-Rem.new known.args.b.new way.new_label-nz-in-Rem.result (inr (inl m)) hsm hpib way.extend_int-in-Rem.ensures.value way.extend_int-in-Rem-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Rem.ensures.value)
  | inr (inr (inl m)) ↦
      let hsm : small_int_dr known.args.ity ≡ true = subst (λ mo. handled_div_rem (BinaryOp.Rem mo) known.args.ity ≡ true) m hh_rem in
      subst (λ o. EmitsBinaryIntOrDivRem known.args.b.old known.args.b.new o known.args.ity) (sym way.in-Rem.is)
        (mk_rem way.in-Rem.field-0 known.args.ity known.args.b.old way.borrow-extend_int-in-Rem.new way.borrow-extend_int-in-Rem-2.new way.borrow-new_label-in-Rem.new way.borrow-cbnz-in-Rem.new way.borrow-jump_item-in-Rem.new way.borrow-bind-in-Rem.new way.borrow-emit-in-Rem.new known.args.b.new way.new_label-nz-in-Rem.result (inr (inr m)) hsm hpib way.extend_int-in-Rem.ensures.value way.extend_int-in-Rem-2.ensures.value nl n_l n_w n_p n_f n_x n_s c4w c4p c4l c4f c4x c4s hjm c6lb c6w c6p c6f c6x c6s epost way.mask_int-in-Rem.ensures.value)
  | inr (inr (inr man)) ↦ absurd (false≢true (subst (λ mo. handled_div_rem (BinaryOp.Rem mo) known.args.ity ≡ true) man hh_rem))
]"""
