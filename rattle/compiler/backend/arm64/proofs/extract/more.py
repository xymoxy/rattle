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
    write_module("Longer", "Operations on 128 bits.", out, uses=["RattleLanguage.Syntax as S"])
    return ["Longer"]


def write_more(words):
    return write_unary(words) + write_bools(words) + write_casts(words) + write_two_results(words) + write_long(words)
