# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The proofs for the operations with one operand, on 128 bits, on floats, and for the casts."""

from proofs import BITS, done, proof, write_module


def words_list(ws):
    return "[ " + ", ".join(f"0x{w:08x}" for w in ws) + " ]" if ws else "[]"


def write_unary(W):
    out = []
    names = {"neg": "S.neg", "not": "S.UnaryOp.not", "leading_zeros": "S.leading_zeros"}
    names |= {"trailing_zeros": "S.trailing_zeros", "swap_bytes": "S.swap_bytes"}
    names |= {"reverse_bits": "S.reverse_bits", "count_ones": "S.count_ones"}
    names |= {f"abs:{m}": f"(S.abs {m})" for m in ("strict", "wrapping", "saturating")}

    def theorem(key, ty, value, extra=(), decide=None):
        ws, name = W[key, ty], key.replace(":", "_") + "_" + ty
        s = f"pub {name} : CorrectUnary (λ ty a. unary_value {names[key]} (int ty a)) {ty}\n"
        s += f"    {words_list(ws)}\n"
        s += f"{name} a v fit gives image rights cpu start code held =\n"
        out.append(s + proof(ws, value, extra, decide, done(0)) + "\n")

    read = "% 2 ^ 64 % 2 ^ 64 % 2 ^ 64"
    for t, w in BITS.items():
        theorem("neg", t, f"omega only (encoded-strict {t} (neg_ℤ a) v gives, modulo-neg (2 ^ {w}) omega a, held)")
        theorem("not", t, f"omega only (flipped_{t} a v gives, held)")
        if t[0] == "i":
            at = "cpu" if w == 64 else "c1"
            at2 = "c1" if w == 64 else "c2"
            whole = "x cpu 0" if w == 64 else f"sign_extend {w} 64 (x cpu 0)"
            same = f"let same : cond_holds ge (compared ({whole} % 2 ^ 64) 0) ≡ cond_holds ge (compared (x {at} 0 % 2 ^ 64) 0) = ap (λ n. cond_holds ge (compared n 0)) {{x = {whole} % 2 ^ 64}} {{y = x {at} 0 % 2 ^ 64}} omega in"
            for m in ("strict", "wrapping", "saturating"):
                abs_ = "(pos (magnitude a))"
                def value(tags, t=t, m=m, w=w, whole=whole):
                    way = {"strict": f"encoded-strict {t} {abs_} v gives", "wrapping": f"encoded-wrapping {t} {abs_} v gives"}
                    if tags[0]:
                        all_ = f"let all = is_kept_{t} (x cpu 0) a fit held (same ∙ up) in"
                        if m == "saturating":
                            return ((all_,), f"omega only (all.0, clamp_fits {t} {abs_} all.1, ap encoded_some gives)")
                        return ((all_,), f"omega only (all.0, {way[m]})")
                    all_ = f"let all = is_turned_{t} (x cpu 0) a fit held (same ∙ up) in"
                    if m != "saturating":
                        return ((all_,), f"omega only (all.0, {way[m]})")
                    if tags[1]:
                        fits = f"let fit_up = all.2 λ e. std.Bool.false≢true (grind_qf only (other, e)) in"
                        return ((all_, fits), f"omega only (all.0, clamp_fits {t} {abs_} fit_up, ap encoded_some gives)")
                    is_ = f"let least : {whole} % 2 ^ 64 ≡ 2 ^ 64 - 2 ^ {w - 1} = grind_qf only other in"
                    return ((all_, is_), f"sym (ap (to_bits {t}) (all.1 least)) ∙ ap encoded_some gives")
                theorem(f"abs:{m}", t, value, (), lambda i, c, same=same: ([same], "split", "up") if c == at2 else ([], "split", "other"))
        if w < 64:
            all_ = f"let all = lead_{t} (x cpu 0) a v held gives (x c2 0 {read}) omega in"
            theorem("leading_zeros", t, lambda tags, a=all_: ((a,), "grind_qf only (all, taken)"), (), lambda i, c: ([], "split"))
        else:
            all_ = f"let all = lead_{t} (x cpu 0) a v held gives (x cpu 0 {read}) omega in"
            theorem("leading_zeros", t, "grind_qf only all", (all_,))
        i = 0 if w == 64 else 3
        c = f"c{i}" if i else "cpu"
        n = f"(x {c} 0 {read})"
        is_ = "omega" if w == 64 else (
            f"(ap (λ m. bit_or m (2 ^ {w}) % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64) {{x = x c2 0 % 2 ^ 64}} {{y = x cpu 0 % 2 ^ {w}}} omega"
            f" ∙ omega only (bit_or-lt-two-pow 64 (x cpu 0 % 2 ^ {w}) (2 ^ {w}) omega omega))"
        )
        theorem("trailing_zeros", t, "omega only (found, all)", (
            f"let all = trail_{t} (x cpu 0) a v held gives {n} {is_} in",
            f"let found : leading 64 (x c{i + 1} 0 {read}) ≡ leading 64 (mirrored 64 {n} 0) = ap (leading 64) (omega only (mirrored-lt 64 {n})) in",
        ))
        low = {8: "omega only (swapped_8 (to_bits u8 a) (to_bits-lt u8 a), swap_u8 a v gives, held)"}
        word = {16: "(x cpu 0 % 2 ^ 64 % 2 ^ 32)", 32: "(x cpu 0 % 2 ^ 64 % 2 ^ 32)", 64: "(x cpu 0 % 2 ^ 64 % 2 ^ 64)"}
        law = {16: "rev16_low", 32: "rev32_low", 64: "rev64_all"}
        if w == 8:
            theorem("swap_bytes", t, low[8].replace("u8", t))
        else:
            theorem("swap_bytes", t, "omega only all", (
                f"let moved : bytes_swapped {w} ({word[w]} % 2 ^ {w}) ≡ bytes_swapped {w} (to_bits {t} a) = ap (bytes_swapped {w}) (omega only held) in",
                f"let all = {law[w]} {word[w]} ∙ moved ∙ sym (swap_{t} a v gives) in",
            ))
        c = "cpu" if w == 64 else "c1"
        theorem("reverse_bits", t, "omega only all", (f"let all = mirror_{t} (x cpu 0) a v held gives (x {c} 0 {read}) omega in",))
    write_module("Unary", "Operations with one operand.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Unary"]


BOOLS = "bit_and bit_or bit_xor bit_nand eq ne lt le gt ge".split()


def write_bools(W):
    """Each of the four pairs of operands is a case of its own, where the low bytes are numbers."""
    out = []
    for op in BOOLS:
        ws = W[op, "bool"]
        name = f"{op}_bool"
        s = f"pub {name} : CorrectBool (bool_binary S.{op}) {words_list(ws)}\nunfolding xor\n"
        for a in ("true", "false"):
            for b in ("true", "false"):
                m, n = int(a == "true"), int(b == "true")
                extra = []
                kind = {"bit_and": "bit_and", "bit_nand": "bit_and", "bit_or": "bit_or", "bit_xor": "bit_xor"}.get(op)
                if kind:
                    extra.append(
                        f"let bits : {kind} (x cpu 0 % 2 ^ 64) (x cpu 1 % 2 ^ 64) % 2 ^ 8 ≡ {kind} {m} {n} = "
                        f"low_{kind}_8 (x cpu 0) (x cpu 1) ∙ {kind}-mod-two-pow 8 (x cpu 0) (x cpu 1) ∙ ap₂ {kind} held.0 held.1 in"
                    )
                    value = "grind_qf only (bits, gives)"
                    if op == "bit_nand":
                        extra.append(
                            f"let turned : bit_xor (x c2 0 % 2 ^ 64) (1 % 2 ^ 64) % 2 ^ 8 ≡ {1 - m * n} = "
                            "low_bit_xor_8 (x c2 0) 1 ∙ bit_xor-mod-two-pow 8 (x c2 0) 1 ∙ ap (λ m. bit_xor m 1) {y = "
                            f"{m * n}}} (omega only bits) in"
                        )
                        value = "grind_qf only (turned, gives)"
                else:
                    value = "grind_qf only (held.0, held.1, gives)"
                s += f"{name} {a} {b} c gives image rights cpu start code held =\n"
                s += proof(ws, value, extra, None, done(0)) + "\n"
        out.append(s)
    ws = W["not", "bool"]
    s = f"pub not_bool : CorrectBool (λ a _. some (not a)) {words_list(ws)}\n"
    for a in ("true", "false"):
        m = int(a == "true")
        bits = (
            f"let bits : bit_xor (x cpu 0 % 2 ^ 64) (1 % 2 ^ 64) % 2 ^ 8 ≡ {1 - m} = "
            "low_bit_xor_8 (x cpu 0) 1 ∙ bit_xor-mod-two-pow 8 (x cpu 0) 1 ∙ ap (λ m. bit_xor m 1) held.0 in"
        )
        s += f"not_bool {a} b c gives image rights cpu start code held =\n"
        s += proof(ws, "grind_qf only (bits, gives)", (bits,), None, done(0)) + "\n"
    out.append(s)
    write_module("Bools", "Operations on `bool`.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Bools"]


def write_casts(W):
    out = []
    for f, wf in BITS.items():
        for t, wt in BITS.items():
            words = W["cast", f"{f}_{t}"]
            at = len(words) - 1 if wt > wf and wt < 64 else len(words)
            if wt > wf:
                whole = f"let whole = extended_{f} (x cpu 0) a fit held in"
                value = f"omega only (whole, low_word_{wt} a, encoded-wrapping {t} a v gives)"
            else:
                whole = f"let whole = narrow_{wf}_{wt} a in"
                value = f"omega only (whole, held, encoded-wrapping {t} a v gives)"
            name = f"{f}_{t}"
            out.append(
                f"pub truncated_{name} : CorrectUnary (λ ty a. truncated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"truncated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (whole,), None, done(0)) + "\n"
            )
            out.append(
                f"pub cast_{name} : CorrectUnary (λ ty a. cast_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"cast_{name} = plain {f} {t} {words_list(words)} truncated_{name}\n"
            )
            words = W["saturating_cast", f"{f}_{t}"]
            whole = f"let whole = extended_{f} (x cpu 0) a fit held in"
            arm = "(λ n is. let fit_is = rw is at fit in let low = rw is at whole in rw is (grind_qf only (fit_is, low)))"
            value = f"by_sign a {arm} {arm} ∙ ap encoded_some gives"
            out.append(
                f"pub saturated_{name} : CorrectUnary (λ ty a. saturated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\nunfolding xor\n"
                f"saturated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (whole,), None, done(0)) + "\n"
            )
    for t in BITS:
        words = W["cast", f"bool_{t}"]
        s = f"pub cast_bool_{t} : CorrectFromBool (λ a. cast_value (S.Ty.int {t}) (bool a))\n    {words_list(words)}\n"
        for a in ("true", "false"):
            s += f"cast_bool_{t} {a} v gives image rights cpu start code held =\n"
            s += proof(words, "omega only (held, ap encoded_some gives)", (), None, done(0)) + "\n"
        out.append(s)
    write_module("Casts", "Casts between integers of up to 64 bits.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Casts"]


def write_more(words):
    return write_unary(words) + write_bools(words) + write_casts(words)
