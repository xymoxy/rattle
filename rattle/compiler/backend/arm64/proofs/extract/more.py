# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The proofs for the operations with one operand, on 128 bits, on floats, and for the casts."""

import re

from atomics import write_atomics
from long_casts import write_long_casts
from instructions import desc, f
from proofs import BITS, done, proof, write_module, tag


def words_list(ws):
    return "[ " + ", ".join(f"0x{w:08x}" for w in ws) + " ]" if ws else "[]"


def write_unary(W):
    out = []
    names = {"neg": "S.neg", "not": "S.UnaryOp.not", "leading_zeros": "S.leading_zeros"}
    names |= {"trailing_zeros": "S.trailing_zeros", "swap_bytes": "S.swap_bytes"}
    names |= {"reverse_bits": "S.reverse_bits", "count_ones": "S.count_ones"}
    names |= {f"abs:{m}": f"(S.abs {m})" for m in ("strict", "wrapping", "saturating")}

    def theorem(key, ty, value, extra=(), decide=None, vectors=0):
        ws, name = W[key, ty], key.replace(":", "_") + "_" + ty
        stmt = "CorrectUnaryVec" if vectors else "CorrectUnary"
        s = f"pub {name} : {stmt} (λ ty a. unary_value {names[key]} (int ty a)) {ty}\n"
        s += f"    {words_list(ws)}\n"
        s += f"{name} a v fit gives image rights cpu start code held =\n"
        out.append(s + proof(ws, value, extra, decide, done(vectors)) + "\n")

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
        cv = "c1" if w == 64 else "c2"
        theorem("count_ones", t, f"ones_{t} (x cpu 0) ({cv}.registers.v 0) a v held gives omega", (), None, 1)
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


def write_two_results(W):
    out = []

    def theorem(key, ty, statement, name, value, extra):
        ws = W[key, ty]
        binders = "a b c first second fit_a fit_b gives" if not statement.startswith("CorrectWidening") else (
            "a b more first second fit_a fit_b fit_c fit_d gives"
        )
        s = f"pub {name}_{ty} : {statement} {words_list(ws)}\n".replace("TY", ty)
        s += f"{name}_{ty} {binders} image rights cpu start code held =\n"
        out.append(s + proof(ws, value, extra, None, done(0)) + "\n")

    for t, w in BITS.items():
        signed = t[0] == "i"
        near = "true" if signed else "false"
        for key, sign, results, way in (
            ("overflowing_add", "+ℤ", "sum", "word_add"),
            ("overflowing_sub", "-ℤ", "difference", "word_sub"),
            ("overflowing_mul", "*ℤ", None, "word_mul"),
        ):
            n = "(a *ℤ b)" if results is None else f"(a {sign} b {sign} pos (carry c))"
            gives = f"(product_results {t} a b c first second gives)" if results is None else f"({results}_results {t} a b c (some [ first, second ]) gives)"
            extra = [f"let results = overflow_results {t} {n} first second {gives} in"]
            c = "cpu" if w == 64 else "c2"
            for i, z in ((0, "a"), (1, "b")):
                whole = f"extended_{t} (x cpu {i}) {z} fit_{z} held.{i}"
                whole = f"reduced ({whole})" if w < 64 else whole
                extra.append(f"let h{z} : x {c} {i} % 2 ^ 64 ≡ word_of {z} = {whole} in")
            statement = f"CorrectOverflowing S.{key} TY"
            if w < 64:
                last = "c3" if results is None else "c4"
                if results is None:
                    extra.append(f"let s1 : x c3 9 % 2 ^ 64 ≡ word_of {n} = word_mul (x c2 0) (x c2 1) a b ha hb in")
                    extra.append(f"let is_near = near_product_{t} a b fit_a fit_b in")
                else:
                    extra.append(f"let s0 : x c3 9 % 2 ^ 64 ≡ word_of (a {sign} b) = {way} (x c2 0) (x c2 1) a b ha hb in")
                    extra.append("let hc : x c3 3 % 2 ^ 64 ≡ word_of (pos (carry c)) = omega only (held.2, carry-le c) in")
                    extra.append(f"let s1 : x c4 9 % 2 ^ 64 ≡ word_of {n} = {way} (x c3 9) (x c3 3) (a {sign} b) (pos (carry c)) s0 hc in")
                    extra.append(f"let is_near = (near_sum_{t} a b (carry c) fit_a fit_b (carry-le c)).{0 if key == 'overflowing_add' else 1} in")
                extra.append(f"let all = over_{t} (x {last} 9) {n} s1 is_near in")
                value = "(omega only (all.0, results.0), grind_qf only (all.1, results.1))"
            else:
                f64 = "% 2 ^ 64"
                turned = "ap (λ p. cond p 0 1 % 2 ^ 64 % 2 ^ 64)"
                if results is None:
                    extra.append("let s1 = word_mul (x cpu 0) (x cpu 1) a b ha hb in")
                    if signed:
                        flag = "mul_flag (x cpu 0) (x cpu 1) a b ha hb fit_a fit_b"
                    else:
                        for i in (0, 1):
                            extra.append(f"let m{i} : x cpu {i} % 2 ^ 64 % 2 ^ 64 ≡ x cpu {i} % 2 ^ 64 = omega in")
                        extra.append(
                            "let high : x c2 10 % 2 ^ 64 ≡ x cpu 0 % 2 ^ 64 * (x cpu 1 % 2 ^ 64) / 2 ^ 64 % 2 ^ 64 ="
                            " ap₂ (λ p q. p * q / 2 ^ 64 % 2 ^ 64 % 2 ^ 64) m0 m1"
                            " ∙ omega in"
                        )
                        flag = "high_is_zero (x cpu 0 % 2 ^ 64) (x cpu 1 % 2 ^ 64) (x c2 10 % 2 ^ 64) a b ha hb fit_a fit_b high"
                    value = f"(omega only (s1, results.0), {turned} ({flag}) ∙ grind_qf only results.1)"
                else:
                    add = key == "overflowing_add"
                    one, two = ("c3", "c5") if signed else ("c1", "c3")
                    low = 0 if signed else 9
                    before = "c4" if signed else "c2"
                    extra.append(f"let s0 : x {one} {low} % 2 ^ 64 ≡ word_of (a {sign} b) = {way} (x cpu 0) (x cpu 1) a b ha hb in")
                    extra.append("let hc : x cpu 3 % 2 ^ 64 ≡ word_of (pos (carry c)) = omega only (held.2, carry-le c) in")
                    extra.append(f"let s1 : x {two} 0 % 2 ^ 64 ≡ word_of {n} = {way} (x {before} {low}) (x {before} 3) (a {sign} b) (pos (carry c)) s0 hc in")
                    if signed:
                        for i, at, reg in ((0, "cpu", 9), (1, "c1", 10)):
                            extra.append(f"let g{i} : x c2 {reg} % 2 ^ 64 ≡ sign_of (x cpu {i} % 2 ^ 64) = sign_is (x cpu {i}) in")
                        extra.append("let g2 : x c7 10 % 2 ^ 64 ≡ sign_of (x c5 0 % 2 ^ 64) = sign_is (x c5 0) in")
                        law = "long_sum" if add else "long_difference"
                        flag = (
                            f"{law} (x cpu 0 {f64}) (x cpu 1 {f64}) (x cpu 3 {f64}) (x c3 0 {f64}) (x c4 9 {f64}) (x c6 9 {f64}) (x c5 0 {f64}) (carry c)"
                            " a b ha hb fit_a fit_b held.2 (carry-le c) omega (grind_qf only (g0, g1)) omega grind_qf"
                        )
                        value = (
                            "(omega only (s1, results.0), "
                            "ap (λ n. cond (cond_holds eq (compared (x c6 9 % 2 ^ 64) n)) 0 1 % 2 ^ 64 % 2 ^ 64) g2"
                            f" ∙ {turned} ({flag}) ∙ grind_qf only results.1)"
                        )
                    else:
                        law = "no_carry" if add else "no_borrow"
                        flag = (
                            f"{law} (x cpu 0 {f64}) (x cpu 1 {f64}) (x cpu 3 {f64}) (x c1 9 {f64}) (carry c)"
                            " a b ha hb fit_a fit_b held.2 (carry-le c) omega"
                        )
                        value = f"(omega only (s1, results.0), or_flags _ _ ∙ ap (λ p. cond p 0 1) ({flag}) ∙ sym results.1)"
            theorem(key, t, statement, key, value, extra)
        extra = [
            f"let n : ℤ = a *ℤ b +ℤ third more +ℤ fourth more in",
            f"let results = half_results {t} n first second (widening_results {t} a b more (some [ first, second ]) gives) in",
        ]
        start = "cpu" if w == 64 else "c4"
        for i, z, fit, held in ((0, "a", "fit_a", "held.0"), (1, "b", "fit_b", "held.1"), (3, "(third more)", "fit_c", "held.2"), (4, "(fourth more)", "fit_d", "held.3")):
            whole = f"extended_{t} (x cpu {i}) {z} {fit} {held}"
            whole = f"reduced ({whole})" if w < 64 else whole
            extra.append(f"let h{i} : x {start} {i} % 2 ^ 64 ≡ word_of {z} = {whole} in")
        if w < 64:
            extra += [
                "let s0 : x c5 9 % 2 ^ 64 ≡ word_of (a *ℤ b) = word_mul (x c4 0) (x c4 1) a b h0 h1 in",
                "let s1 : x c6 9 % 2 ^ 64 ≡ word_of (a *ℤ b +ℤ third more) = word_add (x c5 9) (x c5 3) (a *ℤ b) (third more) s0 h3 in",
                "let s2 : x c7 9 % 2 ^ 64 ≡ word_of n = word_add (x c6 9) (x c6 4) (a *ℤ b +ℤ third more) (fourth more) s1 h4 in",
                f"let is_near = near_widening_{t} a b (third more) (fourth more) fit_a fit_b fit_c fit_d in",
                f"let low = (over_{t} (x c7 9) n s2 is_near).0 in",
                f"let high = upper_{t} (x c7 9) n s2 is_near in",
            ]
            value = "(omega only (low, results.0), omega only (high, results.1))"
        elif not signed:
            extra.append(
                "let all = wide_sum (x cpu 0 % 2 ^ 64) (x cpu 1 % 2 ^ 64) (x cpu 3 % 2 ^ 64) (x cpu 4 % 2 ^ 64)"
                " a b (third more) (fourth more) h0 h1 h3 h4 fit_a fit_b fit_c fit_d in"
            )
            value = "(omega only (all.0, results.0), grind_qf only (all.1, results.1))"
        else:
            extra += [
                "let s0 : x c1 9 % 2 ^ 64 ≡ word_of (a *ℤ b) = word_mul (x cpu 0) (x cpu 1) a b h0 h1 in",
                "let t0 : x c2 2 % 2 ^ 64 ≡ word_of (floor_div (a *ℤ b) (2 ^ 64)) = reduced (ap₂ smulh_op h0 h1 ∙ smulh_word a b fit_a fit_b) in",
                "let g0 : x c3 10 % 2 ^ 64 ≡ sign_of (x cpu 3 % 2 ^ 64) = sign_is (x cpu 3) in",
                "let g1 : x c6 10 % 2 ^ 64 ≡ sign_of (x cpu 4 % 2 ^ 64) = sign_is (x cpu 4) in",
                "let one = long_add (x c1 9 % 2 ^ 64) (x c2 2 % 2 ^ 64) (x cpu 3 % 2 ^ 64) (a *ℤ b) (third more) s0 t0 h3 fit_c in",
                "let s1 : x c4 9 % 2 ^ 64 ≡ word_of (a *ℤ b +ℤ third more) = omega only one.0 in",
                "let t1 : x c5 2 % 2 ^ 64 ≡ word_of (floor_div (a *ℤ b +ℤ third more) (2 ^ 64)) = grind_qf only (one.1, g0) in",
                "let two = long_add (x c4 9 % 2 ^ 64) (x c5 2 % 2 ^ 64) (x cpu 4 % 2 ^ 64) (a *ℤ b +ℤ third more) (fourth more) s1 t1 h4 fit_d in",
            ]
            value = "(omega only (two.0, results.0), grind_qf only (two.1, g1, results.1))"
        theorem("widening_mul", t, "CorrectWidening TY", "widening_mul", value, extra)
    write_module("Wider", "Operations with two results.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Wider"]


LONG = ("u128", "i128")
WORD = ["(x cpu {0} % 2 ^ 64)".format(i) for i in range(4)]
SMALL = "omega omega omega omega"


def desc_jump(word):
    """How many words a conditional branch goes ahead."""
    return f(word, 5, 19)


def write_long(W):
    out = []

    def theorem(key, ty, statement, op, value, extra=(), decide=None, unfolds=""):
        ws, name = W[key, ty], key.replace(":", "_") + "_" + ty
        binders = {
            "CorrectLongUnary": "a v fit gives",
            "CorrectLong": "a b v fit_a fit_b gives",
            "CorrectLongTest": "a b v fit_a fit_b gives",
            "CorrectLongShift": "right a b v fit_a fit_b gives",
        }[statement]
        vectors = 1 if statement == "CorrectLongUnary" else 0
        s = f"pub {name} : {statement} {op} {ty} {words_list(ws)}\n{unfolds}"
        s += f"{name} {binders} image rights cpu start code held =\n"
        out.append(s + proof(ws, value, extra, decide, done(vectors)) + "\n")

    raw = "(x cpu 0) (x cpu 1) (x cpu 2) (x cpu 3)"
    both = "a b held.0 held.1"
    l0, h0, l1, h1 = WORD
    # Each branch is a case of its own, and `at<i>` says which way the one at instruction i went.
    split = lambda i, c: ([], "split", f"at{i}")
    went = lambda tags: "".join(f", {t.name}" for t in tags)
    some = "ap encoded_some gives"

    W64 = "% 2 ^ 64"
    for t in LONG:
        signed = t[0] == "i"
        for m in ("strict", "wrapping"):
            for o, sign in (("add", "+ℤ"), ("sub", "-ℤ"), ("mul", "*ℤ")):
                theorem(f"{o}:{m}", t, "CorrectLong", f"(S.{o} {m})",
                        f"grind_qf only (all, encoded-{m} {t} (a {sign} b) v gives)",
                        (f"let all = long_{o}_{t} {raw} {both} in",))
        for o, sign in (("add", "+ℤ"), ("sub", "-ℤ")):
            def value(tags, o=o, sign=sign, t=t, signed=signed):
                law = {"add": "no_long_carry", "sub": "no_long_borrow"}[o]
                sure = f"let sure = sym ({law}_{t} {raw} a b fit_a fit_b held.0 held.1) ∙ {tags[0].name} in"
                if tags[0]:
                    return ((sure, f"let all = long_{o}_{t} {raw} {both} in"),
                            f"grind_qf only (all, clamp_fits {t} (a {sign} b) sure, {some})")
                end = "(x cpu 2) (x cpu 3) a b fit_a fit_b sure held.1" if signed else "a b fit_a fit_b sure"
                return ((sure,), f"grind_qf only (long_end_{o}_{t} {end}, {some})")
            theorem(f"{o}:saturating", t, "CorrectLong", f"(S.{o} saturating)", value, (), split)
        p00, p01, p10, p11 = f"{l0} * {l1}", f"{l0} * {h1}", f"{h0} * {l1}", f"{h0} * {h1}"
        one = f"({p00} / 2 ^ 64 + 2 ^ 64 * ({p01} / 2 ^ 64) + 2 ^ 128 * ({p11} / 2 ^ 64) + ({p01} {W64} + 2 ^ 64 * ({p10} / 2 ^ 64))) % 2 ^ 192"
        product = [
            f"let low4 : x c14 4 {W64} ≡ {l0} * {l1} {W64} = omega in",
            f"let w5 : x c8 5 {W64} ≡ {l0} * {l1} / 2 ^ 64 = omega only (umulh_is {l0} {l1} omega omega) in",
            f"let w6 : x c8 6 {W64} ≡ {l0} * {h1} / 2 ^ 64 = omega only (umulh_is {l0} {h1} omega omega) in",
            f"let w7 : x c8 7 {W64} ≡ {h0} * {h1} / 2 ^ 64 = omega only (umulh_is {h0} {h1} omega omega) in",
            f"let w11 : x c8 11 {W64} ≡ {h0} * {l1} / 2 ^ 64 = omega only (umulh_is {h0} {l1} omega omega) in",
            f"let w9 : x c8 9 {W64} ≡ {l0} * {h1} {W64} = omega in",
            f"let w10 : x c8 10 {W64} ≡ {h0} * {l1} {W64} = omega in",
            f"let w12 : x c8 12 {W64} ≡ {h0} * {h1} {W64} = omega in",
            f"let first : triple (x c11 5) (x c11 6) (x c11 7) ≡ {one} ="
            f" omega only (triple_plus (x c8 5 {W64}) (x c8 6 {W64}) (x c8 7 {W64}) (x c8 9 {W64}) (x c8 11 {W64}) omega omega omega omega omega, w5, w6, w7, w9, w11) in",
            f"let second : triple (x c14 5) (x c14 6) (x c14 7) ≡ ({one} + ({p10} {W64} + 2 ^ 64 * ({p11} {W64}))) % 2 ^ 192 ="
            f" omega only (triple_plus (x c11 5 {W64}) (x c11 6 {W64}) (x c11 7 {W64}) (x c11 10 {W64}) (x c11 12 {W64}) omega omega omega omega omega, first, w10, w12) in",
            f"let whole = four_words {l0} {h0} {l1} {h1} (x c14 4) (x c14 5) (x c14 6) (x c14 7) omega omega omega omega low4 second in",
            f"let all : long (x c14 4) (x c14 5) + 2 ^ 128 * long (x c14 6) (x c14 7) ≡ to_bits {t} a * to_bits {t} b = whole ∙ ap₂ (λ m n. m * n) held.0 held.1 in",
        ]
        if t == "u128":
            def value(tags):
                zero = "let zero_of = both_zero (x c14 6) (x c14 7) in"
                end = "let end = saturated_product_u128 (long (x c14 4) (x c14 5)) (long (x c14 6) (x c14 7)) a b fit_a fit_b omega all in"
                if tags[0]:
                    none = "let none_ : long (x c14 6) (x c14 7) ≡ 0 = grind_qf only (at15, zero_of) in"
                    return product + [zero, end, none], f"omega only (end.0 none_, {some})"
                more = "let some_ : 0 < long (x c14 6) (x c14 7) = grind_qf only (at15, zero_of) in"
                return product + [zero, end, more], f"omega only (end.1 some_, {some})"
            theorem("mul:saturating", t, "CorrectLong", "(S.mul saturating)", value, (), split)
        else:
            A, B = f"({l0} + 2 ^ 64 * {h0})", f"({l1} + 2 ^ 64 * {h1})"
            H = f"(x c14 6 {W64} + 2 ^ 64 * (x c14 7 {W64}))"
            take = lambda i, l, h, n: f"taken_once (x c{i} 6 {W64}) (x c{i} 7 {W64}) (x c{i} 10 {W64}) (x c{i} 11 {W64}) {l} {h} ({n} / 2 ^ 63) omega omega omega omega"
            mask = lambda i, r, o, n, at, sign: (
                f"let m{i}_{r} : x c{i} {r} {W64} ≡ {n} / 2 ^ 63 * {o} = masked_word {o} {n} (x c{at} 9 {W64}) omega omega {sign} in"
            )
            signed_ = [
                f"let s15 : x c15 9 {W64} ≡ sign_of {h0} = sign_is (x cpu 1) in",
                f"let s20 : x c20 9 {W64} ≡ sign_of {h1} = sign_is (x cpu 3) in",
                mask(17, 10, l1, h0, 15, "s15"), mask(17, 11, h1, h0, 15, "s15"),
                mask(22, 10, l0, h1, 20, "s20"), mask(22, 11, h0, h1, 20, "s20"),
                f"let one_off : long (x c19 6) (x c19 7) ≡ ({H} + (2 ^ 128 - {h0} / 2 ^ 63 * {B})) % 2 ^ 128 = omega only ({take(17, l1, h1, h0)} m17_10 m17_11) in",
                f"let two_off : long (x c24 6) (x c24 7) ≡ (({H} + (2 ^ 128 - {h0} / 2 ^ 63 * {B})) % 2 ^ 128 + (2 ^ 128 - {h1} / 2 ^ 63 * {A})) % 2 ^ 128 = omega only ({take(22, l0, h0, h1)} m22_10 m22_11, one_off) in",
                f"let high_is : signed_high {H} a b ≡ long (x c24 6) (x c24 7) = signed_is (long (x c24 6) (x c24 7)) {H} {A} {B} ({h0} / 2 ^ 63) ({h1} / 2 ^ 63) a b (sym held.0) (sym held.1) omega omega two_off in",
                f"let end = saturated_signed (long (x c24 4) (x c24 5)) {H} a b fit_a fit_b omega omega all in",
            ]
            low, high = "(long (x c24 4) (x c24 5))", "(long (x c24 6) (x c24 7))"
            signed_ += [
                f"let s25 : x c25 9 {W64} ≡ sign_of (x c24 5 {W64}) = sign_is (x c24 5) in",
                f"let test = sym (repeats_word (x c24 4) (x c24 5) (x c24 6) (x c24 7) (x c25 9 {W64}) s25) in",
            ]
            def value(tags):
                if tags[0]:
                    return product + signed_, f"omega only (when_fits (a *ℤ b) {low} (signed_high {H} a b) {high} (signed_end a b) end high_is (test ∙ at28), {some})"
                small = f"let small = native.Bits.bit_xor-lt-two-pow 64 {h0} {h1} omega omega in"
                over = (
                    f"let over = when_over a b {low} (signed_high {H} a b) {high} {h0} {h1} end high_is (test ∙ at28) omega omega"
                    " (omega only held.0) (omega only held.1) in"
                )
                flags = f"let same : x c30 9 {W64} ≡ bit_xor {h0} {h1} = omega only small in"
                moved = f"let moved = ap (λ n. cond (cond_holds ge (compared n 0)) (2 ^ 127 - 1) (2 ^ 127)) same ∙ over ∙ {some} in"
                return product + signed_ + [small, over, flags, moved], "grind_qf only moved"
            theorem("mul:saturating", t, "CorrectLong", "(S.mul saturating)", value, (), split)
        for o in ("and", "or", "xor"):
            theorem(f"bit_{o}", t, "CorrectLong", f"S.bit_{o}", f"omega only (long_{o}_{t} {raw} a b v held.0 held.1 gives)")
        theorem("bit_nand", t, "CorrectLong", "S.bit_nand", f"omega only (long_nand_{t} {raw} a b v held.0 held.1 gives)")
        theorem("neg", t, "CorrectLongUnary", "S.neg",
                f"grind_qf only (long_neg_{t} (x cpu 0) (x cpu 1) a held, encoded-strict {t} (neg_ℤ a) v gives)")
        theorem("not", t, "CorrectLongUnary", "S.UnaryOp.not", f"omega only (long_not_{t} (x cpu 0) (x cpu 1) a v held gives)")
        theorem("swap_bytes", t, "CorrectLongUnary", "S.swap_bytes", 
                f"omega only (swapped0, swapped1, long_swap_{t} (x cpu 0) (x cpu 1) a v held gives)", tuple(
                    f"let swapped{i} : rev64_op (x cpu {i} % 2 ^ 64 % 2 ^ 64) ≡ bytes_swapped 64 (x cpu {i} % 2 ^ 64) ="
                    f" rev64_all (x cpu {i} % 2 ^ 64 % 2 ^ 64) ∙ ap (bytes_swapped 64) omega in" for i in (0, 1)))
        theorem("reverse_bits", t, "CorrectLongUnary", "S.reverse_bits", 
                f"omega only (turned0, turned1, long_mirror_{t} (x cpu 0) (x cpu 1) a v held gives)", tuple(
                    f"let turned{i} : mirrored 64 (x cpu {i} % 2 ^ 64 % 2 ^ 64 % 2 ^ 64) 0 ≡ mirrored 64 (x cpu {i} % 2 ^ 64) 0 ="
                    f" ap (λ n. mirrored 64 n 0) omega in" for i in (0, 1)))
        theorem("count_ones", t, "CorrectLongUnary", "S.count_ones",
                f"long_ones_{t} (x cpu 0) (x cpu 1) (c1.registers.v 0) (c5.registers.v 0) a v held gives omega omega")
        def value(tags, t=t):
            i = 1 if tags[0] else 0
            found = f"let found : leading 64 (x cpu {i} % 2 ^ 64 % 2 ^ 64 % 2 ^ 64) ≡ leading 64 (x cpu {i} % 2 ^ 64) = ap (leading 64) omega in"
            zero = "let some_ : 0 < x cpu 1 % 2 ^ 64 = grind_qf only at0 in" if i else "let none_ : x cpu 1 % 2 ^ 64 ≡ 0 = grind_qf only at0 in"
            all_ = f"let all = long_lead_{t} (x cpu 0) (x cpu 1) a v held gives in"
            return ((found, zero, all_), "omega only (found, all.1 some_, all.2)" if i else "omega only (found, all.0 none_, all.2)")
        theorem("leading_zeros", t, "CorrectLongUnary", "S.leading_zeros", value, (), split)

        def value(tags, t=t):
            i = 0 if tags[0] else 1
            n = f"(x cpu {i} % 2 ^ 64 % 2 ^ 64 % 2 ^ 64)"
            found = (
                f"let found : leading 64 (mirrored 64 {n} 0 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64) ≡ trailing 64 (x cpu {i} % 2 ^ 64) ="
                f" ap (leading 64) {{y = mirrored 64 {n} 0}} (omega only (mirrored-lt 64 {n}))"
                f" ∙ leading_mirrored 64 {n} ∙ ap (trailing 64) omega in"
            )
            zero = "let none_ : x cpu 0 % 2 ^ 64 ≡ 0 = grind_qf only at0 in" if i else "let some_ : 0 < x cpu 0 % 2 ^ 64 = grind_qf only at0 in"
            all_ = f"let all = long_trail_{t} (x cpu 0) (x cpu 1) a v held gives in"
            return ((found, zero, all_), "omega only (found, all.0 none_, all.2)" if i else "omega only (found, all.1 some_, all.2)")
        theorem("trailing_zeros", t, "CorrectLongUnary", "S.trailing_zeros", value, (), split)
        if signed:
            for m in ("strict", "wrapping", "saturating"):
                def value(tags, m=m):
                    sign = f"let sign = sym (not_negative (x cpu 0) (x cpu 1) a fit held) ∙ {tags[0].name} in"
                    given = {
                        "strict": "encoded-strict i128 (pos (magnitude a)) v gives",
                        "wrapping": "encoded-wrapping i128 (pos (magnitude a)) v gives",
                        "saturating": "ap encoded_some gives",
                    }[m]
                    if tags[0]:
                        same = "let same = ap (to_bits i128) ((magnitude_is a).0 sign) in"
                        if m == "saturating":
                            same = "let same = ap (λ n. to_bits i128 (clamp i128 n)) ((magnitude_is a).0 sign) ∙ clamp_fits i128 a fit in"
                        return ((sign, same), f"omega only (same, held, {given})")
                    turned = "let turned = long_neg_i128 (x cpu 0) (x cpu 1) a held in"
                    if m != "saturating":
                        return ((sign, "let same = ap (to_bits i128) ((magnitude_is a).1 sign) in", turned),
                                f"grind_qf only (same, turned, {given})")
                    same = "let same = ap (λ n. to_bits i128 (clamp i128 n)) ((magnitude_is a).1 sign) in"
                    least = "let least = least_long (x cpu 0) (x cpu 1) a fit held sign in"
                    if len(tags) == 3 and not tags[2]:
                        over = f"let over : fits i128 (neg_ℤ a) ≡ false = grind_qf only (least{went(tags[1:])}) in"
                        return ((sign, same, least, over), f"omega only (same, negated_least a fit over, {given})")
                    sure = f"let sure : fits i128 (neg_ℤ a) ≡ true = grind_qf only (least{went(tags[1:])}) in"
                    return ((sign, same, least, sure, turned),
                            f"grind_qf only (same, turned, clamp_fits i128 (neg_ℤ a) sure, {given})")
                theorem(f"abs:{m}", t, "CorrectLongUnary", f"(S.abs {m})", value, (), split)
        # ---- comparisons
        for o, test in (("eq", "eqb_ℤ a b"), ("ne", "not (eqb_ℤ a b)")):
            theorem(o, t, "CorrectLongTest", f"S.{o}", f"grind_qf only (same, {some})", (
                f"let same = differ_bits {raw} ∙ ap₂ eqb held.0 held.1 ∙ equal_{t} a b fit_a fit_b in",))
        order = {"lt": "ltb_ℤ a b", "le": "leb_ℤ a b", "gt": "ltb_ℤ b a", "ge": "leb_ℤ b a", "three_way": None}
        for o in order:
            def value(tags, t=t):
                law = "low" if tags[0] else "high"
                return ((f"let all = {law}_{t} {raw} a b fit_a fit_b held.0 held.1 {tags[0].name} in",),
                        f"grind_qf only (all, not_ltb a b, not_ltb b a, {some})")
            theorem(o, t, "CorrectLongTest", f"S.{o}", value, (), split, "unfolding xor\n")
        for o in ("min", "max"):
            def value(tags, t=t):
                law = "low" if tags[0] else "high"
                return ((f"let all = {law}_{t} {raw} a b fit_a fit_b held.0 held.1 {tags[0].name} in",),
                        f"grind_qf only (all, held.0, held.1, {some}{went(tags)})")
            theorem(f"{o}:strict", t, "CorrectLong", f"(S.{o} strict)", value, (), split, "unfolding xor\n")
        # ---- shifts and rotations

        def turn_block(i, n):
            """The facts about the nine instructions from i on, which turn X0 and X1 by n, below 64."""
            l, h, two = f"(x c{i} 0)", f"(x c{i} 1)", f"(x c{i} 2 {W64})"
            over = f"(x c{i + 2} 9 {W64})"
            rest = f"(64 - {n})"
            facts = [f"let rest_is : {over} ≡ {rest} = omega only (n_is, low) in"]
            for name, reg, at, law, v, amount, k, is_ in (
                ("a1", 4, i + 3, "lsl_is", l, two, n, "n_is"), ("a2", 5, i + 4, "lsr_is", h, over, rest, "rest_is"),
                ("b1", 5, i + 6, "lsl_is", h, two, n, "n_is"), ("b2", 6, i + 7, "lsr_is", l, over, rest, "rest_is"),
            ):
                end = f"{v} {W64} * 2 ^ {n} {W64}" if law == "lsl_is" else f"{v} {W64} / 2 ^ {k}"
                bound = "" if law == "lsl_is" else f", div-le_self ({v} {W64}) (2 ^ {k})"
                facts.append(f"let {name} : x c{at} {reg} {W64} ≡ {end} = omega only ({law} {v} {amount} {k} {is_} (omega only (low, some_)){bound}) in")
            facts += ["let a3 = ap₂ bit_or a1 a2 in", "let b3 = ap₂ bit_or b1 b2 in"]
            return facts, l, h

        def shift_final(op, mode):
            def value(tags, t=t):
                amount = "let amount : x c2 2 % 2 ^ 64 ≡ modulo b 128 = omega only (long_amount right (x cpu 2) b held.1, few_bits b) in"
                facts = [amount, "let few = few_bits b in", "let whole : long (x cpu 0) (x cpu 1) % 2 ^ 128 ≡ long (x cpu 0) (x cpu 1) = omega in"]
                A = f"(long (x cpu 0) (x cpu 1))"
                if op == "shl":
                    end = f"shl_bits {mode[1:]} {t} {A} a b v (whole ∙ held.0) gives"
                elif op == "shr":
                    end = f"shr_bits {mode[1:]} {t} a b v gives"
                else:
                    end = f"{'left' if op == 'rotate_left' else 'right'}_bits {t} a b v gives"
                facts.append(f"let end = {end} in")
                K = {"rotate_left": "((128 - modulo b 128) % 128)", "rotate_right": "(modulo b 128)"}.get(op)
                if tags[0]:
                    facts.append(f"let none_ : modulo b 128 ≡ 0 = grind_qf only (amount, {tags[0].name}) in")
                    if op == "shl":
                        return facts, "omega only (end, ap (λ k. long (x cpu 0) (x cpu 1) % 2 ^ 128 * 2 ^ k % 2 ^ 128) none_)"
                    if op == "shr":
                        law = f"ap (λ k. to_bits {t} (floor_div a (2 ^ k))) none_ ∙ floor_by_one {t} a"
                        return facts, f"omega only (end, {law}, held.0)"
                    return facts, f"omega only (end, turned_by_zero 128 (to_bits {t} a) {K} (omega only none_), held.0)"
                facts.append(f"let some_0 : 0 < modulo b 128 = grind_qf only (amount, {tags[0].name}) in")
                n = "(modulo b 128)" if op != "rotate_right" else "(128 - modulo b 128)"
                branch = int(tags[1].name[2:])
                facts.append(f"let all_is : x c{branch} 2 % 2 ^ 64 ≡ {n} = omega only (amount, few, some_0) in")
                if not tags[1]:
                    i = branch + 1
                    facts += [f"let low : {n} < 64 = grind_qf only (all_is, {tags[1].name}) in", "let n_is = all_is in", f"let some_ : 0 < {n} = omega only (some_0, few) in"]
                    if op.startswith("rotate"):
                        more_, l, h = turn_block(i, n)
                        return facts + more_, (
                            f"omega only (a3, b3, turns_below {l} {h} {n} {K} some_ low (omega only (some_0, few)),"
                            f" ap (λ m. turned 128 m {K}) held.0, end)"
                        )
                    over, rest = f"(x c{i + 2} 9 {W64})", f"(64 - {n})"
                    facts.append(f"let rest_is : {over} ≡ {rest} = omega only (n_is, low) in")
                    l, h, two = "(x cpu 0)", "(x cpu 1)", f"(x c{i} 2 {W64})"
                    sure = "(omega only (low, some_))"
                    if op == "shl":
                        facts += [
                            f"let p : x c{i + 4} 10 {W64} ≡ {l} {W64} / 2 ^ {rest} = omega only (lsr_is {l} {over} {rest} rest_is {sure}, div-le_self ({l} {W64}) (2 ^ {rest})) in",
                            f"let q : x c{i + 4} 1 {W64} ≡ {h} {W64} * 2 ^ {n} {W64} = omega only (lsl_is {h} {two} {n} n_is low) in",
                            "let joined = ap₂ bit_or q p in",
                        ]
                        return facts, f"omega only (joined, lsl_is {l} {two} {n} n_is low, left_below {l} {h} {n} some_ low, ap (λ m. m * 2 ^ {n} % 2 ^ 128) whole, end)"
                    facts += [
                        f"let p : x c{i + 4} 10 {W64} ≡ {h} {W64} * 2 ^ {rest} {W64} = omega only (lsl_is {h} {over} {rest} rest_is {sure}) in",
                        f"let q : x c{i + 4} 0 {W64} ≡ {l} {W64} / 2 ^ {n} = omega only (lsr_is {l} {two} {n} n_is low, div-le_self ({l} {W64}) (2 ^ {n})) in",
                        "let joined = ap₂ bit_or q p in",
                    ]
                    if t[0] == "i":
                        return facts, f"grind_qf only (joined, asr_is {h} {two} {n} n_is low, signed_word ({h} {W64}) {n} omega low, signed_below {l} {h} {n} a fit_a held.0 some_ low, end)"
                    return facts, (
                        f"omega only (joined, lsr_is {h} {two} {n} n_is low, div-le_self ({h} {W64}) (2 ^ {n}), right_below {l} {h} {n} some_ low,"
                        f" ap (λ m. m / 2 ^ {n}) held.0, floor_natural a {n} fit_a, end)"
                    )
                i = int(branch)  # the branch goes to `ge64`
                facts.append(f"let high : 64 ≤ {n} = grind_qf only (all_is, {tags[1].name}) in")
                ws = W[op + mode, t]
                i += desc_jump(ws[branch])
                less = f"({n} - 64)"
                back = f"let back : {less} + 64 ≡ {n} = omega only high in"
                if op.startswith("rotate"):
                    i += 4  # past the swap of the halves and `sub`
                    facts.append(f"let n_is : x c{i} 2 {W64} ≡ {less} = omega only (all_is, high, few) in")
                    swapped = f"let swapped : long (x c{i} 1) (x c{i} 0) ≡ to_bits {t} a = omega only held.0 in"
                    facts += [back, swapped]
                    if tags[2]:
                        facts.append(f"let half : {n} ≡ 64 = grind_qf only (n_is, high, {tags[2].name}) in")
                        return facts, f"omega only (turns_half (x cpu 0) (x cpu 1) {K} (omega only (half, few, some_0)), ap (λ m. turned 128 m {K}) held.0, end)"
                    i += 1
                    facts += [f"let some_ : 0 < {less} = grind_qf only (n_is, {tags[2].name}) in", f"let low : {less} < 64 = omega only (few, some_0) in"]
                    more_, l, h = turn_block(i, less)
                    return facts + more_, (
                        f"omega only (a3, b3, turns_above {h} {l} {less} {K} some_ low (omega only (some_0, few, high)),"
                        f" ap (λ m. turned 128 m {K}) swapped, end)"
                    )
                two = f"(x c{i + 1} 2 {W64})"
                facts += [f"let n_is : {two} ≡ {less} = omega only (all_is, high, few) in", back, f"let low : {less} < 64 = omega only few in"]
                l, h = "(x cpu 0)", "(x cpu 1)"
                if op == "shl":
                    return facts, (
                        f"omega only (lsl_is {l} {two} {less} n_is low, left_above {l} {h} {less} low,"
                        f" ap (λ k. long {l} {h} * 2 ^ k % 2 ^ 128) back, ap (λ m. m * 2 ^ {n} % 2 ^ 128) whole, end)"
                    )
                if t[0] == "i":
                    return facts, (
                        f"grind_qf only (asr_is {h} {two} {less} n_is low, signed_word ({h} {W64}) {less} omega low, sign_is {h},"
                        f" signed_above {l} {h} {less} a fit_a held.0 low, ap (λ k. to_bits i128 (floor_div a (2 ^ k))) back, end)"
                    )
                return facts, (
                    f"omega only (lsr_is {h} {two} {less} n_is low, div-le_self ({h} {W64}) (2 ^ {less}), right_above {l} {h} {less} low,"
                    f" ap (λ k. long {l} {h} / 2 ^ k) back, ap (λ m. m / 2 ^ {n}) held.0, floor_natural a {n} fit_a, end)"
                )
            return value

        for op, modes in (("shl", (":strict", ":wrapping")), ("shr", (":strict", ":wrapping")), ("rotate_left", ("",)), ("rotate_right", ("",))):
            for mode in modes:
                name = f"(S.{op} {mode[1:]})" if mode else f"S.{op}"
                theorem(op + mode, t, "CorrectLongShift", name, shift_final(op, mode), (), split)
    write_module("Longer", "Operations on 128 bits.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Longer"]


def piece(name, over, words, needs, gives, value, decide=None, free="is_wide_scratch", again=False):
    """A proof about a part of an operation's words, to be put together with the others."""
    types = "".join(f"({n} : {t}) → " for n, t in over)
    text = f"pub {name} : {types}{'Returns' if again else 'Computes'} {words_list(words)} {free} 0\n"
    text += f"        (λ cpu. {needs}) (λ after. {gives})\n"
    text += f"{name} {' '.join(n for n, _ in over)} image rights cpu start code held =\n"
    return text + proof(words, value, (), decide, done(0)) + "\n"


def write_carryless(W):
    out = []
    W64 = "% 2 ^ 64"
    for t in BITS:
        w, ws = BITS[t], W["widening_carryless_mul", t]
        loop = next(i for i, word in enumerate(ws) if word >> 24 == 0xF1)
        end = next(i for i, word in enumerate(ws) if word >> 26 == 5) + 1
        masks, loops, rest = ws[:loop], ws[loop:end], ws[end:]
        over = [("A", "ℕ"), ("B", "ℕ")]
        below = ("small", f"A < 2 ^ {w}")
        ints = [("a", "ℤ"), ("b", "ℤ")]
        s = len(masks)
        out.append(piece(f"carryless_start_{t}", ints, masks, f"Holds {t} (x cpu 0) a × Holds {t} (x cpu 1) b",
                        f"Adding {w} (to_bits {t} a) (to_bits {t} b) {w} after.registers.x",
                        lambda tags: ([], f"adding_starts {w} (to_bits {t} a) (to_bits {t} b) c{s}.registers.x omega omega (omega only held.0) (omega only held.1) omega omega"),
                        None, "is_scratch"))
        k = f"({w} - suc n)"
        base = ["let is_place : x c2 10 % 2 ^ 64 ≡ " + k + " = held.place in"]

        def value(tags):
            facts = base + [
                f"let shifted : x c3 11 {W64} ≡ B / 2 ^ {k} = omega only (lsr_is (x cpu 1) (x c2 10 {W64}) {k} is_place (omega only held.few), held.second, native.Nat.div-le_self (x cpu 1 {W64}) (2 ^ {k}), ap (λ m. m / 2 ^ {k}) held.second) in",
                f"let test = bit_test B {k} (x c4 11 {W64}) (x c4 12 {W64}) shifted refl in",
                f"let place : x again 10 {W64} ≡ {w} - n = omega only (held.place, held.few) in",
            ]
            if tags[0]:
                return facts + [f"let clear : test_bit B {k} ≡ false = grind_qf only (test, at5) in"], (
                    f"next_clear {w} A B n cpu.registers.x again.registers.x small held clear place omega omega omega omega")
            facts += [
                f"let set_ : test_bit B {k} ≡ true = grind_qf only (test, at5) in",
                f"let moved : x c7 11 {W64} ≡ A * 2 ^ {k} {W64} = omega only (lsl_is (x c6 0) (x c6 10 {W64}) {k} is_place (omega only held.few), ap (λ m. m * 2 ^ {k} {W64}) held.first) in",
                f"let low_is : x c8 9 % 2 ^ {w} ≡ bit_xor (x cpu 9 % 2 ^ {w}) (A * 2 ^ {k} % 2 ^ {w}) ="
                f" omega only (low_part {w} (x c7 9 {W64}) (x c7 11 {W64}), ap₂ bit_xor {{x = x c7 9 {W64} % 2 ^ {w}}} {{y = x cpu 9 % 2 ^ {w}}} {{u = x c7 11 {W64} % 2 ^ {w}}} {{v = A * 2 ^ {k} % 2 ^ {w}}} omega (omega only moved)) in",
            ]
            if tags[1]:
                facts += [
                    f"let first_one : {k} ≡ 0 = grind_qf only (is_place, at8) in",
                    f"let none_ : A * 2 ^ {k} / 2 ^ {w} ≡ 0 = ap (λ e. A * 2 ^ e / 2 ^ {w}) first_one ∙ omega only small in",
                    f"let high_is : x again 2 {W64} ≡ bit_xor (x cpu 2 {W64}) (A * 2 ^ {k} / 2 ^ {w}) = omega only (ap (bit_xor (x cpu 2 {W64})) none_, native.Bits.bit_xor-zero (x cpu 2 {W64})) in",
                ]
            else:
                facts += [
                    f"let later : 0 < {k} = grind_qf only (is_place, at8) in",
                    f"let back_by : x c11 12 {W64} ≡ {w} - {k} = omega only (is_place, held.few) in",
                    f"let over : x c12 11 {W64} ≡ A * 2 ^ {k} / 2 ^ {w} ="
                    f" omega only (lsr_is (x c11 0) (x c11 12 {W64}) ({w} - {k}) back_by (omega only (later, held.few)), ap (λ m. m / 2 ^ ({w} - {k})) held.first,"
                    f" native.Nat.div-le_self (x c11 0 {W64}) (2 ^ ({w} - {k})), raised A {k} {w} (omega only held.few)) in",
                    f"let high_is : x again 2 {W64} ≡ bit_xor (x cpu 2 {W64}) (A * 2 ^ {k} / 2 ^ {w}) ="
                    f" omega only (ap (bit_xor (x cpu 2 {W64})) over, native.Bits.bit_xor-lt-two-pow 64 (x cpu 2 {W64}) (x c12 11 {W64}) omega omega) in",
                ]
            return facts, (f"next_set {w} A B n cpu.registers.x again.registers.x small held set_ place omega omega"
                           " (omega only low_is) high_is")

        def decide(i, c):
            if i == 1:
                return ["let more_ : cond_holds cs c1.registers.nzcv ≡ false = grind_qf only (held.place, held.few) in"], "more_", "stay"
            return [], "split", f"at{i}"
        out.append(piece(f"carryless_round_{t}", over + [below, ("n", "ℕ")], loops, f"Adding {w} A B (suc n) cpu.registers.x",
                        f"Adding {w} A B n after.registers.x", value, decide, "is_scratch", True))
        product = f"carryless_product {2 * w} A B"
        out.append(piece(f"carryless_leaves_{t}", over, loops, f"Adding {w} A B 0 cpu.registers.x", f"Adding {w} A B 0 after.registers.x",
                        lambda tags: ([], f"record {{ few = held.few; place = held.place; first = held.first; second = held.second; low = held.low; high = held.high }}"),
                        lambda i, c: (["let over_ : cond_holds cs c1.registers.nzcv ≡ true = grind_qf only held.place in"], "over_"), "is_scratch"))
        P = f"(carryless_product (2 * {w}) (to_bits {t} a) (to_bits {t} b % 2 ^ ({w} - 0)))"
        whole = [
            f"let whole : {P} ≡ carryless_product (2 * width {t}) (to_bits {t} a) (to_bits {t} b) = ap (carryless_product (2 * {w}) (to_bits {t} a)) (omega only (to_bits-lt {t} b)) in",
            f"let results = half_results {t} (pos (carryless_product (2 * width {t}) (to_bits {t} a) (to_bits {t} b))) first second gives in",
        ]
        results = [("a", "ℤ"), ("b", "ℤ"), ("first", "Value"), ("second", "Value"),
                   ("gives", f"int_wide S.widening_carryless_mul {t} a b [] ≡ some [ first, second ]")]
        out.append(piece(f"carryless_end_{t}", results, rest, f"Adding {w} (to_bits {t} a) (to_bits {t} b) 0 cpu.registers.x", "TwoResults first second after",
                        lambda tags: (whole, "(omega only (held.low, ap (λ p. p % 2 ^ " + str(w) + ") whole, results.0), omega only (held.high, ap (λ p. p / 2 ^ " + str(w) + ") whole, results.1))"),
                        None, "is_scratch"))
        n = f"widening_carryless_mul_{t}"
        out.append(f"""pub {n} : CorrectCarryless {t} {words_list(ws)}
{n} a b first second fit_a fit_b gives =
    one_then {words_list(masks)} {words_list(loops + rest)} (carryless_start_{t} a b)
      (one_then {words_list(loops)} {words_list(rest)}
        (around {words_list(loops)} (Adding {w} (to_bits {t} a) (to_bits {t} b))
          (carryless_round_{t} (to_bits {t} a) (to_bits {t} b) (to_bits-lt {t} a)) (carryless_leaves_{t} (to_bits {t} a) (to_bits {t} b)) {w})
        (carryless_end_{t} a b first second gives))
""")
    write_module("CarrylessProducts", "Products without carries.", out, uses=["RattleLanguage.Syntax as S"])
    return ["CarrylessProducts"]


def write_division(W):
    """The loop of the 128-bit division, which is the same for each operation that divides."""
    ws = W["div:strict", "u128"]
    last = next(i for i, w in enumerate(ws) if w >> 24 == 0xB5 and desc_jump(w) >> 18)
    start = last + desc_jump(ws[last]) - 2**19
    body = ws[start:last]
    W64 = "% 2 ^ 64"
    top = lambda i, r, j: f"let t{i} : x c{i} {r} {W64} ≡ {j} {W64} / 2 ^ 63 = grind_qf in"
    facts = [
        "let next = after_shifts N D signs n cpu.registers.x small divides held in",
        top(1, 9, "x cpu 1"), top(2, 10, "x cpu 6"), top(7, 9, "x cpu 0"), top(11, 9, "x cpu 4"),
    ]
    for i, r, t in ((4, 7, "t2"), (6, 6, "t1"), (9, 1, "t7"), (13, 5, "t11")):
        reg = {7: 10}.get(r, 9)
        at = int(t[1:])
        facts.append(
            f"let j{i} : x c{i} {r} {W64} ≡ x cpu {r} {W64} * 2 {W64} + x c{at} {reg} {W64} ="
            f" shift_in (x cpu {r}) (x c{i - 1} {r} {W64}) (x c{at} {reg} {W64}) omega (omega only {t}) in"
        )
    was = lambda r: f"(long (x cpu {r}) (x cpu {r + 1}))"
    V, Q, R = was(0), was(4), was(6)
    facts += [
        f"let left_is : long (x c14 0) (x c14 1) ≡ {V} * 2 % 2 ^ 128 = omega only (j9, t7) in",
        f"let rest_is : long (x c14 6) (x c14 7) ≡ {R} * 2 + {V} / 2 ^ 127 = omega only (j4, j6, t1, t2, next.rest_small) in",
        f"let quotient_is : long (x c14 4) (x c14 5) ≡ {Q} * 2 = omega only (j13, t11, next.quotient_small) in",
    ]
    n = len(body)
    words = "(x c14 6) (x c14 7) (x cpu 2) (x cpu 3)"

    def value(tags):
        taken = next((t for t in tags if t and t.name != "at16"), None)
        rest = []
        if tags[0]:
            rest.append(f"let under = long_under {words} at15 in")
        elif tags[1]:
            rest.append(f"let over = long_over {words} at16 in")
        else:
            side = ("under", "0") if tags[2] else ("over", "1")
            rest.append(f"let {side[0]} = (long_same {words} at15 at16).{side[1]} at18 in")
        stays = tags[0] or (len(tags) > 2 and tags[2])
        t = 0 if stays else 1
        end = f"(long (x c{n} 6) (x c{n} 7))"
        if stays:
            rest += [
                f"let q_is : long (x c{n} 4) (x c{n} 5) ≡ {Q} * 2 + 0 = omega only quotient_is in",
                f"let r_is : {end} + 0 * D ≡ {R} * 2 + {V} / 2 ^ 127 = omega only rest_is in",
                f"let less : {end} < D = omega only (under, held.divisor) in",
            ]
        else:
            rest += [
                f"let q_is : long (x c{n} 4) (x c{n} 5) ≡ {Q} * 2 + 1 = omega only (quotient_is, next.quotient_small) in",
                f"let minus = less_by {words} over in",
                f"let r_is : {end} + 1 * D ≡ {R} * 2 + {V} / 2 ^ 127 = omega only (minus, rest_is, held.divisor) in",
                f"let less : {end} < D = omega only (r_is, next.rest_less) in",
            ]
        ends = (
            f"next_round N D signs n {t} {V} {Q} {R} c{n}.registers.x next (omega only held.few) (omega only (held.rounds, held.few))"
            " held.divisor held.kept (omega only left_is) q_is r_is less"
        )
        return facts + rest, ends
    out = []

    def block(*of):
        out.append(piece(*of))

    split = lambda i, c: ([], "split", f"at{i}")
    numbers = [("N", "ℕ"), ("D", "ℕ"), ("signs", "ℕ"), ("small", "N < 2 ^ 128"), ("divides", "0 < D")]
    block("divide_round", numbers + [("n", "ℕ")], body,
          "Halfway N D signs (suc n) cpu.registers.x", "Halfway N D signs n after.registers.x", value, split)
    first = ws[:start]
    block("divide_start", numbers, first, "Dividing N D signs cpu.registers.x", "Halfway N D signs 128 after.registers.x",
          f"first_round N D signs c{start}.registers.x small divides (omega only held.number) (omega only held.divisor) held.kept omega omega omega",
          lambda i, c: ([], "(not_zero D (x cpu 2) (x cpu 3) held.divisor divides)"))
    back = ws[last]
    out.append(
        f"""abbrev pub divide_words : List ℕ
divide_words = {words_list(ws[:last + 1])}

pub divide : (N D signs : ℕ) → N < 2 ^ 128 → 0 < D
    → Computes divide_words is_wide_scratch 0 (λ cpu. Dividing N D signs cpu.registers.x) (λ after. Divided N D signs after.registers.x)
divide N D signs small divides =
    one_then {words_list(first)} {words_list(ws[start:last + 1])}
      (divide_start N D signs small divides)
      (so_also {words_list(ws[start:last + 1])} (λ cpu held. held) (λ after at. last_round N D signs after.registers.x divides at)
        (loop {words_list(body)} 0x{back:08x} 12 {desc_jump(back) - 2**19 + 2**64} (Halfway N D signs) refl refl does_{back:08x}
          (counted N D signs) (divide_round N D signs small divides) 127))
""")
    # ---- What comes before the loop and after it
    signed, whole = W["div:strict", "i128"], len(ws[:last + 1])
    at = next(i for i in range(len(signed)) if signed[i:i + whole] == ws[:whole])
    before = signed[:at]
    ints = [("a", "ℤ"), ("b", "ℤ"), ("fit_a", "fits i128 a ≡ true"), ("fit_b", "fits i128 b ≡ true")]

    def value(tags):
        i, j = (int(t.name[2:]) for t in tags)
        a = f"made_positive (x cpu 0) (x cpu 1) a fit_a held.0"
        b = f"made_positive (x cpu 2) (x cpu 3) b fit_b held.1"
        c = f"c{len(before)}"
        return ([
            f"let sign_a : x c1 13 {W64} ≡ cond (is_negative a) 1 0 = grind_qf only (sign_bit (x cpu 0) (x cpu 1) a fit_a held.0).0 in",
            f"let sign_b : x c2 14 {W64} ≡ cond (is_negative b) 1 0 = grind_qf only (sign_bit (x cpu 2) (x cpu 3) b fit_b held.1).0 in",
            f"let number : long (x {c} 0) (x {c} 1) ≡ magnitude a = omega only (({a}).{0 if tags[0] else 1} {tags[0].name}) in",
            f"let divisor : long (x {c} 2) (x {c} 3) ≡ magnitude b = omega only (({b}).{0 if tags[1] else 1} {tags[1].name}) in",
        ], f"record {{ number = number; divisor = divisor; kept = signs_built a b (x c1 13 {W64}) (x c2 14 {W64}) sign_a sign_b }}")
    block("make_positive", ints, before, "HoldsLong i128 (x cpu 0) (x cpu 1) a × HoldsLong i128 (x cpu 2) (x cpu 3) b",
          "Dividing (magnitude a) (magnitude b) (signs_of a b) after.registers.x", value, split)
    after = {key: W[key, "i128"][at + whole:] for key in ("div:strict", "div:saturating", "rem:strict")}
    divided = "Divided (magnitude a) (magnitude b) (signs_of a b) cpu.registers.x"

    def ends(q, part, few, test, same, differ, goal, result):
        def value(tags):
            n = len(after["div:saturating"]) if goal == "clamp" else 11 if part == "quotient" else 11
            facts = [f"let few = {few} in"]
            if not tags[0]:
                law = f"as_negative (x c2 0) (x c2 1) ({q}) ({result}) (omega only held.{part}) few ({differ} (sym {test} ∙ {tags[0].name}))"
                facts.append(f"let all = {law} in")
                if goal == "clamp":
                    facts.append(f"let end = ap (λ n. to_bits i128 (clamp i128 n)) ({differ} (sym {test} ∙ {tags[0].name})) ∙ clamped_negative ({q}) few ∙ ap (to_bits i128) (sym ({differ} (sym {test} ∙ {tags[0].name}))) in")
                    return facts, "omega only (all, end)"
                return facts, "omega only all"
            if goal == "clamp":
                facts.append(f"let end = ap (λ n. to_bits i128 (clamp i128 n)) ({same} (sym {test} ∙ {tags[0].name})) ∙ clamped_pos (x c2 0) (x c2 1) ({q}) (omega only held.{part}) few in")
                return facts, f"grind_qf only (end, held.{part}, {tags[1].name})"
            return facts, f"omega only (as_it_is (x c2 0) (x c2 1) ({q}) ({result}) (omega only held.{part}) few ({same} (sym {test} ∙ {tags[0].name})))"
        return value

    Q, R = "magnitude a / magnitude b", "magnitude a % magnitude b"
    few = "less_still (magnitude a) (magnitude b) (2 ^ 127) (magnitude_i128 a fit_a).0"
    test = "(quotient_test a b (cpu.registers.x 13) held.kept)"
    for name, key, goal in (("give_quotient", "div:strict", ""), ("give_clamped", "div:saturating", "clamp")):
        result = "a /ℤ b"
        wanted = "clamp i128 (a /ℤ b)" if goal else "a /ℤ b"
        block(name, ints, after[key], divided, f"long (x after 0) (x after 1) ≡ to_bits i128 ({wanted})",
              ends(Q, "quotient", few, test, "quotient_same a b", "quotient_differ a b", goal, result), split)
    block("give_rest", ints, after["rem:strict"], divided, "long (x after 0) (x after 1) ≡ to_bits i128 (a %ℤ b)",
          ends(R, "rest", "rest_few a b fit_a", "(rest_test a b (cpu.registers.x 13) held.kept)", "rest_same a b", "rest_differ a b", "", "a %ℤ b"), split)
    unsigned = {part: W[key, "u128"][whole:] for part, key in (("quotient", "div:strict"), ("rest", "rem:strict"))}
    for part, words in unsigned.items():
        block(f"move_{part}", numbers[:3], words, "Divided N D signs cpu.registers.x",
              f"long (x after 0) (x after 1) ≡ {'N / D' if part == 'quotient' else 'N % D'}", f"omega only held.{part}")
    write_module("Rounds", "The loops.", out)

    # ---- The operations
    out = []
    for o in ("div", "rem"):
        for t in LONG:
            for m in ("strict", "wrapping", "saturating"):
                key, s = f"{o}:{m}", t[0] == "i"
                ws = W[key, t]
                tail = ws[len(before) * s + whole:]
                name = f"{o}_{m}_{t}"
                if o == "div":
                    nonzero = f"divisor {m} {t} a b v gives"
                    given = {"strict": f"encoded-strict {t} (a /ℤ b) v (quotient_result strict {t} a b v gives)",
                             "wrapping": f"encoded-wrapping {t} (a /ℤ b) v (quotient_result wrapping {t} a b v gives)",
                             "saturating": f"ap encoded_some (quotient_result saturating {t} a b v gives)"}[m]
                    if m == "saturating" and not s:
                        given = f"(sym (quotient_u128 a b fit_a fit_b).1 ∙ {given})"
                    elif m != "saturating":
                        given = f"sym ({given})"
                    end = ("give_clamped" if m == "saturating" else "give_quotient") if s else "move_quotient"
                    law = "(quotient_u128 a b fit_a fit_b).0"
                else:
                    nonzero = f"(rem_result {m} {t} a b v gives).0"
                    given = f"sym (rem_result {m} {t} a b v gives).1"
                    end = "give_rest" if s else "move_rest"
                    law = "rest_u128 a b fit_a"
                text = f"pub {name} : CorrectLong (S.{o} {m}) {t} {words_list(ws)}\n"
                some = f"(magnitude_pos b ({nonzero}))"
                if s:
                    text += (
                        f"{name} a b v fit_a fit_b gives =\n    one_then {words_list(before)} {words_list(ws[len(before):])}\n"
                        f"      (make_positive a b fit_a fit_b)\n      (one_then divide_words {words_list(tail)}\n"
                        f"        (divide (magnitude a) (magnitude b) (signs_of a b) (small_i128 a fit_a) {some})\n"
                        f"        (so_also {words_list(tail)} (λ cpu held. held) (λ after is. is ∙ {given}) ({end} a b fit_a fit_b)))\n"
                    )
                else:
                    text += (
                        f"{name} a b v fit_a fit_b gives image rights cpu start code held =\n    one_then divide_words {words_list(tail)}\n"
                        f"      (divide (magnitude a) (magnitude b) (x cpu 13) (small_u128 a fit_a) {some})\n"
                        f"      (so_also {words_list(tail)} (λ cpu held. held) (λ after is. is ∙ {law} ∙ {given}) (move_{'quotient' if o == 'div' else 'rest'} (magnitude a) (magnitude b) (x cpu 13)))\n"
                        "      image rights cpu start code (record {\n"
                        "        number = held.0 ∙ magnitude_u128 a fit_a;\n        divisor = held.1 ∙ magnitude_u128 b fit_b;\n        kept = refl;\n      })\n"
                    )
                out.append(text)
    write_module("LongDivision", "Division on 128 bits.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Rounds", "LongDivision"]


def write_floats(W):
    out = []
    formats = {"f32": ("binary32", 32), "f64": ("binary64", 64)}
    W64 = "% 2 ^ 64"

    def theorem(key, t, statement, op, value, vectors):
        ws, name = W[key, t], key.replace(":", "_") + "_" + t
        fmt = formats[t][0]
        one = statement in ("CorrectFloatUnary", "CorrectIsNan")
        s = f"pub {name} : {statement} {op + ' ' if op else ''}{fmt} {words_list(ws)}\n"
        s += f"{name} {'a v gives' if one else 'a b v gives'} image rights cpu start code held =\n"
        out.append(s + proof(ws, value, (), None, done(vectors)) + "\n")

    for t, (fmt, w) in formats.items():
        size = f"% 2 ^ {w}"
        # ---- one float: it is moved to V0 first
        x0, one = "(c1.registers.v 0)", f"(moved {fmt} (x cpu 0) (c1.registers.v 0) omega held)"
        for key, op, law in (
            [("neg", "S.neg", "neg_holds"), ("abs:strict", "(S.abs strict)", "abs_holds"), ("sqrt:strict", "(S.sqrt strict)", "sqrt_holds strict")]
            + [(f"to_whole:{way}", f"(S.to_whole strict {way})", f"whole_holds strict {way}")
               for way in ("toward_zero", "toward_negative", "toward_positive", "ties_away", "ties_even")]
        ):
            last = len(W[key, t])
            theorem(key, t, "CorrectFloatUnary", op,
                    f"{law} {fmt} {x0} (x c{last} 0) v {one} gives " + (f"(omega only ({key[:3]}-lt {fmt} {x0}))" if key[:3] in ("neg", "abs") else "omega"), 1)
        theorem("is_nan", t, "CorrectIsNan", "",
                f"grind_qf only (float_flags {fmt} {x0} {x0}, is_nan_gives {fmt} {x0} v {one} gives)", 1)
        last = len(W["canonical", t])
        theorem("canonical", t, "CorrectFloatUnary", "S.canonical",
                lambda tags, x0=x0, one=one, fmt=fmt, last=last: (
                    [f"let which = (float_flags {fmt} {x0} {x0}).5 in"],
                    f"canonical_holds {fmt} {x0} (x c{last} 0) v (is_nan (in_register {fmt} {x0})) {one} gives refl (grind_qf only which)"), 1)
        # ---- two floats, in V0 and V1
        x1 = "(c2.registers.v 1)"
        x0 = "(c2.registers.v 0)"
        two = f"(moved {fmt} (x cpu 0) {x0} omega held.0) (moved {fmt} (x cpu 1) {x1} omega held.1)"
        for o in ("add", "sub", "mul", "div"):
            theorem(f"{o}:strict", t, "CorrectFloat", f"(S.{o} strict)",
                    f"{o}_holds strict {fmt} {x0} {x1} (x c4 0) v {two} gives omega", 2)
        for o in ("eq", "ne", "lt", "le", "gt", "ge"):
            theorem(o, t, "CorrectFloatTest", f"S.{o}",
                    f"{o}_flag {fmt} {x0} {x1} ∙ sym ({o}_gives {fmt} {x0} {x1} v {two} gives)" if o in ("gt", "ge") else
                    f"grind_qf only (float_flags {fmt} {x0} {x1}, {o}_gives {fmt} {x0} {x1} v {two} gives)", 2)
        for o, idx in (("min", 3), ("max", 1)):
            theorem(f"{o}:strict", t, "CorrectFloat", f"(S.{o} strict)",
                    f"{o}_holds strict {fmt} (x cpu 0) (x cpu 1) (x c6 0) v held.0 held.1 gives"
                    f" (grind_qf only ((float_flags {fmt} {x0} {x1}).{idx}, (float_flags {fmt} {x0} {x0}).5))", 2)
        for o in ("minimum", "maximum"):
            theorem(f"{o}:strict", t, "CorrectFloat", f"(S.{o} strict)",
                    f"{o}_holds strict {fmt} {x0} {x1} (x c4 0) v {two} gives (omega only ({o}-lt {fmt} {x0} {x1}))", 2)
        last = len(W["copy_sign", t])
        theorem("copy_sign", t, "CorrectFloat", "S.copy_sign",
                f"copy_holds {fmt} (x cpu 0) (x cpu 1) (x c{last} 0) v held.0 held.1 gives"
                f" (joined_word {fmt} (x cpu 0) (x cpu 1))", 2)
    write_module("FloatOperations", "Operations on floats.", out, uses=["RattleLanguage.Syntax as S"])
    return ["FloatOperations"]


def write_float_casts(W):
    out = []
    formats = {"f32": "binary32", "f64": "binary64"}
    W64 = "% 2 ^ 64"
    for f, fmt in formats.items():
        for t, w in BITS.items():
            # ---- from an integer
            ws, name = W["cast", f"{t}_{f}"], f"{t}_to_{f}"
            assert ws == W["saturating_cast", f"{t}_{f}"]
            n = len(ws)
            law = "signed_to_float" if t[0] == "i" else "unsigned_to_float"
            whole = f"extended_{t} (x cpu 0) a fit held"
            start = "cpu" if w == 64 else "c1"
            fits_ = "fit" if w == 64 else f"(wide_{t} a fit)"
            s = f"pub {name} : CorrectIntToFloat {t} {fmt} {words_list(ws)}\n{name} forgets a v fit turns image rights cpu start code held =\n"
            value = (f"{law} {fmt} forgets {t} a v (x {start} 0) (x c{n} 0) {fits_}"
                     f" ({'reduced_once' if w < 64 else 'same_word'} ({whole})) turns omega")
            out.append(s + proof(ws, value, (), None, done(1)) + "\n")
        for sign in ("signed", "unsigned"):
            ws = W["cast", f"{f}_{'i64' if sign == 'signed' else 'u64'}"]
            wide = "i64" if sign == "signed" else "u64"
            number = f"({sign}_of {fmt} r0)" if sign == "signed" else f"(pos (unsigned_of {fmt} r0))"
            name = f"{f}_to_{sign}_word"
            s = (f"{name} : (r0 : ℕ) → Computes {words_list(ws)} is_scratch 1 (λ cpu. x cpu 0 ≡ r0) (λ after. Holds {wide} (x after 0) {number})\n"
                 f"{name} r0 image rights cpu start code held =\n")
            value = f"read_{sign} {fmt} r0 (c1.registers.v 0) (x c2 0) (omega only held) refl"
            out.append(s + proof(ws, value, (), None, done(1)) + "\n")
        for t, w in BITS.items():
            # ---- to an integer
            sign = "signed" if t[0] == "i" else "unsigned"
            wide = "i64" if sign == "signed" else "u64"
            first = W["cast", f"{f}_{wide}"]
            number = f"({sign}_of {fmt} (x cpu 0))" if sign == "signed" else f"(pos (unsigned_of {fmt} (x cpu 0)))"
            for key, statement, law, rest in (("cast", "CorrectFloatToInt", "casts", "cast"), ("saturating_cast", "CorrectSaturatingToInt", "saturates", "saturated")):
                ws = W[key, f"{f}_{t}"]
                tail = ws[len(first):]
                assert ws[:len(first)] == first
                name = f"{f}_to_{t}" + ("_saturated" if key != "cast" else "")
                if tail == W[key, f"{wide}_{t}"]:
                    second = f"with_vectors 1 {words_list(tail)} ({rest}_{wide}_{t} {number} v ({sign}_fits {fmt} (x cpu 0)) ({law}_{t} {fmt} (x cpu 0) a v held gives))"
                else:
                    raise SystemExit(f"{key} {f}_{t}: its end is not the cast from {wide}")
                out.append(
                    f"pub {name} : {statement} {fmt} {t} {words_list(ws)}\n{name} a v gives image rights cpu start code held =\n"
                    f"    one_then {words_list(first)} {words_list(tail)} ({f}_to_{sign}_word (x cpu 0))\n      ({second})\n"
                    f"      image rights cpu start code refl\n")
        # ---- between floats
        for g, to in formats.items():
            ws, name = W["cast", f"{f}_{g}"], f"{f}_to_{g}"
            assert ws == W["saturating_cast", f"{f}_{g}"]
            n = len(ws)
            s = f"pub {name} : CorrectFloatToFloat {fmt} {to} {words_list(ws)}\n{name} forgets a v turns image rights cpu start code held =\n"
            value = (f"float_to_float {fmt} {to} forgets (x cpu 0) (c1.registers.v 0) (x c{n} 0) a v held turns omega omega" if ws
                     else f"float_to_itself {fmt} forgets (x cpu 0) a v held turns")
            out.append(s + proof(ws, value, (), None, done(1)) + "\n")
    write_module("CastsOfFloats", "Casts to and from floats.", out, uses=["RattleLanguage.Syntax as S"])
    return ["CastsOfFloats"]


def emit_part(ws, start, stops, decide):
    """The proof of the words from `start` on, up to where `stops` says what to do with the state."""
    def at(i, c, tags, first=False):
        if i in stops and not first:
            return f"    {stops[i](tags, c, i)}"
        w = ws[i]
        k, v = desc(w)
        head = f"(fetch_at code {i} 0x{w:08x} refl p{i}) refl"

        def go(j, nxt, ran, t):
            return (f"    let c{j} = {nxt} in\n    let p{j} : c{j}.registers.pc ≡ trunc 64 (base + 4 * {j}) = omega only p{i} in\n"
                    f"    step 0x{w:08x} c{j} {head} {ran} (\n{at(j, f'c{j}', t)})")
        if k in ("cb", "bcond", "b"):
            flag = re.match(r"jump (\(.*\)|true) (\d+) cpu$", v)
            test, off = re.sub(r"\bcpu\b", c, flag.group(1)), int(flag.group(2))
            away = i + (off if off < 2**63 else off - 2**64)

            def arm(t, e, tags):
                ran = f"(does_{w:08x} rights {c} ∙ ap (λ t. some (jump t {off} {c})) {e})"
                return go(away if t else i + 1, f"jump {str(t).lower()} {off} {c}", ran, tags)
            if k == "b":
                return go(away, f"jump true {off} {c}", f"(does_{w:08x} rights {c})", tags)
            n = f"at{i}"
            return (f"    by_cases {test} (λ {n}.\n{arm(True, n, tags + (tag(True, n),))}) (λ {n}.\n{arm(False, n, tags + (tag(False, n),))})")
        return go(i + 1, re.sub(r"\bcpu\b", c, v), f"(does_{w:08x} rights {c})", tags)
    return f"    let p{start} : cpu.registers.pc ≡ trunc 64 (base + 4 * {start}) = here in\n" + at(start, "cpu", (), True)


def write_remainder(W):
    out = []
    W64 = "% 2 ^ 64"
    same = "; ".join(f"same_{k} = refl" for k in "memory sp fpcr fpsr tpidrro exclusive".split())
    keeps = f"record {{ untouched = λ i other. grind_qf only other; untouched_v = λ i above. grind_qf only above; {same} }}"
    for t, fmt in (("f32", "binary32"), ("f64", "binary64")):
        ws = W["rem:strict", t]
        kinds = [desc(w) for w in ws]
        done_ = len(ws) - 1
        add = next(i for i, d in enumerate(kinds) if d[0] == "fp_add")
        double, enter = add - 2, add + 4
        mul_, sub_ = (next(i for i, d in enumerate(kinds) if d[0] == k) for k in ("fp_mul", "fp_sub"))
        halve, subtract = mul_ - 4, sub_ - 4
        places = f"{double} {enter} {halve} {subtract} {done_}"
        moved = lambda i: f"(record {{ there = p{i}; keeps = {keeps}; divisor = refl; sign = refl }})"
        seen = lambda i, r: f"(c{i}.registers.v {r})"
        fields = []

        def field(name, start, pattern, stops):
            fields.append(f"  {name} = λ image rights base P code cpu here {pattern}.\n{emit_part(ws, start, stops, None)};\n")

        # ---- the checks
        masks = [i for i, d in enumerate(kinds) if d[0] == "and"]
        sizes = (f"let size_0 : x c{masks[1] + 1} 0 ≡ size_of {fmt} (x cpu 0) = sized {fmt} (x cpu 0) in "
                 f"let size_1 : x c{masks[2] + 1} 1 ≡ size_of {fmt} (x cpu 1) = sized {fmt} (x cpu 1) in "
                 f"let own_sign : x c{masks[0] + 1} 4 ≡ own_sign_of {fmt} (x cpu 0) = sign_masked {fmt} (x cpu 0) in "
                 f"let few_0 = size-lt {fmt} (x cpu 0) in let few_1 = size-lt {fmt} (x cpu 1) in ")
        checked = lambda i, tail="": (f"(record {{ there = p{i}; keeps = {keeps}; divisor = {{}}; sign = omega only (own_sign, "
                                      f"native.Bits.bit_and-le_right (x cpu 0 % 2 ^ fp_bits {fmt}) (sign_pattern {fmt})) }})")
        branches = [i for i, d in enumerate(kinds) if d[0] in ("bcond", "cb") and i < double]

        def bad(tags, c, i):
            b, last = branches, int(tags[-1].name[2:])
            if last == b[0]:
                why = f"(large (grind_qf only ({tags[-1].name}, size_0, few_0)))"
            elif last == b[1]:
                why = f"(not_a_number (grind_qf only ({tags[-1].name}, size_1, few_1)))"
            else:
                why = f"(nothing (grind_qf only ({tags[-1].name}, size_1, few_1)))"
            return sizes + f"invalid {c} {checked(i).replace('{}', 'omega only (size_1, few_1)')} refl {why}"

        def good(tags, c, i):
            a, b, z = (t.name for t in tags)
            facts = f"(grind_qf only ({a}, size_0, few_0), grind_qf only ({z}, size_1, few_1), grind_qf only ({b}, size_1, few_1))"
            return sizes + (f"valid {c} {checked(i).replace('{}', 'omega only (size_1, few_1)')} (omega only (size_0, few_0))"
                            f" (omega only (size_1, few_1)) {facts}")
        field("checks", 0, "(invalid, valid)", {done_: bad, double: good})

        # ---- the loops
        s_ = seen(add, 0)
        one = lambda i, r: f"{seen(i, r)}"
        field("doubles", double, "(small_0, small_2, again, out)", {
            double: lambda tags, c, i: f"again {c} {moved(i)} refl {s_} omega omega (up_to (x c{enter - 2} 0) (x cpu 2) omega small_2 {tags[-1].name})",
            enter: lambda tags, c, i: f"out {c} {moved(i)} refl (omega only small_0) {s_} (x c{enter - 2} 0) omega omega (above (x c{enter - 2} 0) (x cpu 2) omega small_2 {tags[-1].name})",
        })
        field("enters", enter, "go", {subtract: lambda tags, c, i: f"go {c} {moved(i)} refl refl refl"})
        field("halves", halve, "(small_1, small_3, out, go)", {
            done_: lambda tags, c, i: f"out {c} {moved(i)} refl (alike (x cpu 3) (x cpu 1) small_3 small_1 {tags[-1].name})",
            subtract: lambda tags, c, i: (f"go {c} {moved(i)} refl refl {seen(mul_, 0)} {seen(mul_, 1)} omega omega omega"
                                          f" (unlike (x cpu 3) (x cpu 1) small_3 small_1 {tags[-1].name})"),
        })

        def after(tags, c, i):
            if tags[0]:
                return f"stays {c} {moved(i)} refl refl refl (below (x cpu 2) (x cpu 3) small_2 small_3 {tags[0].name})"
            return (f"takes {c} {moved(i)} refl refl {seen(sub_, 0)} {seen(sub_, 1)} omega omega omega"
                    f" (from_on (x cpu 2) (x cpu 3) small_2 small_3 {tags[0].name})")
        field("subtracts", subtract, "(small_2, small_3, stays, takes)", {halve: after})
        fields.append(f"  ends = λ image rights base P code cpu here go.\n{emit_part(ws + [0], done_, {done_ + 1: lambda tags, c, i: f'go {c} p{i} ({keeps}) refl'}, None)};\n")
        words = words_list(ws)
        out.append(f"steps_{t} : Steps {fmt} {words} {places}\nsteps_{t} = record {{\n{''.join(fields)}}}\n")
        out.append(f"pub rem_strict_{t} : CorrectFloat (S.rem strict) {fmt} {words}\n"
                   f"rem_strict_{t} = remainder_is_right {fmt} {words} {places} refl steps_{t}\n")
    write_module("RemaindersOfFloats", "The remainder of floats.", out, uses=["RattleLanguage.Syntax as S"])
    return ["RemaindersOfFloats"]


def write_more(words):
    return write_unary(words) + write_bools(words) + write_casts(words) + write_two_results(words) + write_floats(words) + write_float_casts(words) + write_remainder(words) + write_atomics(words) + write_carryless(words) + write_division(words) + write_long(words) + write_long_casts(words)
