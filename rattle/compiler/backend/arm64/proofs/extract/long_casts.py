# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The proofs for the casts with a 128-bit side: `emit_cast_128`."""

from proofs import BITS, done, proof, write_module

BIG = ("u128", "i128")


def words_list(ws):
    return "[ " + ", ".join(f"0x{w:08x}" for w in ws) + " ]" if ws else "[]"


PARAMS = {"f32": dict(fb=23, eb=8, bias=127, bits=32, low=149), "f64": dict(fb=52, eb=11, bias=1023, bits=64, low=1074)}


def float_facts(f, t, words):
    """What each register holds, one instruction after another, until the sign and the NaN are looked at."""
    p = PARAMS[f]
    fb, eb, bias, bits = p["fb"], p["eb"], p["bias"], p["bits"]
    signed = t == "i128"
    B = f"(x cpu 0 % 2 ^ {bits})"
    E = f"({B} / 2 ^ {fb} % 2 ^ {eb})"
    T = f"({B} % 2 ^ {fb})"
    M = f"(2 ^ {fb} + {T})"
    U = "(x c2 2 % 2 ^ 64)"
    k = f"({U} % 64)"
    kc = f"((({E} + (2 ^ 64 - {bias})) % 2 ^ 64) % 64)"
    sign_word = B if bits == 64 else f"({B} * 2 ^ 32)"
    n_ = [i for i, w in enumerate(words)]
    facts = [
        f"let b_small : {B} < 2 ^ {bits} = omega in",
        f"let t_small : {T} < 2 ^ {fb} = omega in",
        f"let f1 : x c1 2 % 2 ^ 64 ≡ {E} = grind_qf in",
        f"let f2 : {U} ≡ ({E} + (2 ^ 64 - {bias})) % 2 ^ 64 = grind_qf only f1 in",
        f"let f3 : x c3 3 % 2 ^ 64 ≡ {T} * 2 ^ {63 - fb} = grind_qf in",
        f"let f4 : x c4 11 % 2 ^ 64 ≡ {sign_word} = grind_qf in",
        f"let f6 : x c6 3 % 2 ^ 64 ≡ {M} * 2 ^ {63 - fb} = grind_qf only (f3, with_leading {fb} {T} omega t_small, bit_or-lt-two-pow 64 (x c5 3 % 2 ^ 64) (x c5 4 % 2 ^ 64)) in",
    ]
    X = f"({M} * 2 ^ {63 - fb})"
    facts += [
        f"let x_small : {X} < 2 ^ 64 = top_small {fb} {T} omega t_small in",
        f"let u_small : {U} < 2 ^ 64 = omega in",
        f"let f7 : x c7 5 % 2 ^ 64 ≡ 2 ^ 64 - 1 - {U} = grind_qf in",
        f"let kk : x c7 5 % 2 ^ 64 % 64 ≡ 63 - {k} = omega only (f7, u_small) in",
        f"let f8a : x c8 5 % 2 ^ 64 ≡ {X} / 2 ^ (63 - {k}) = grind_qf only (f6, kk, x_small) in",
        f"let f8 : x c8 5 % 2 ^ 64 ≡ {M} * 2 ^ {k} / 2 ^ {fb} = f8a ∙ shifted_down {fb} {k} {M} omega omega in",
    ]
    La = f"({M} * 2 ^ (64 + {k}) / 2 ^ {fb} % 2 ^ 64)"
    Hi = f"({M} * 2 ^ (64 + {k}) / 2 ^ {fb} / 2 ^ 64)"
    Lc = f"({M} * 2 ^ (64 + {kc}) / 2 ^ {fb} % 2 ^ 64)"
    Yc = f"({M} * 2 ^ {kc} / 2 ^ {fb})"
    Y = f"({M} * 2 ^ {k} / 2 ^ {fb})"
    G1, G2 = f"(leb {bias + 64} {E})", f"(ltb {E} {bias})"
    G3 = f"(leb {bias + 127 if signed else bias + 128} {E})"
    G4 = f"(leb (2 ^ {bits - 1}) {B})"
    G5 = f"(eqb {E} {2 ** eb - 1} && not (eqb {T} 0))"
    facts += [
        f"let f9 : x c9 6 % 2 ^ 64 ≡ ({X} % 2 ^ 63) * 2 = grind_qf only (f6, x_small) in",
        f"let f10 : x c10 6 % 2 ^ 64 ≡ ({X} % 2 ^ 63) * 2 * 2 ^ {k} % 2 ^ 64 = grind_qf only (f9, x_small) in",
        f"let fl : x c10 6 % 2 ^ 64 ≡ {La} = f10 ∙ bottom_half {fb} {k} {M} omega omega (omega only (t_small)) in",
        f"let fh : x c8 5 % 2 ^ 64 ≡ {Hi} = f8a ∙ top_half {fb} {k} {M} omega omega in",
        f"let g11 : cond_holds ge c11.registers.nzcv ≡ {G1} = grind_qf only f2 in",
        f"let g14 : cond_holds lt c14.registers.nzcv ≡ {G2} = grind_qf only f2 in",
    ]
    if not signed:
        facts += [
            f"let g18 : cond_holds ge c18.registers.nzcv ≡ {G3} = grind_qf only f2 in",
            f"let g21 : cond_holds lt c21.registers.nzcv ≡ {G4} = grind_qf only f4 in",
            f"let g26 : cond_holds hi c26.registers.nzcv ≡ {G5} = grind_qf in",
            f"let s0 : x c28 0 % 2 ^ 64 ≡ cond {G5} 0 (cond {G4} 0 (cond {G3} (2 ^ 64 - 1) (cond {G2} 0 (cond {G1} {Lc} {Yc})))) % 2 ^ 64 = grind_qf only (g11, g14, g18, g21, g26, fl, f8, f2) in",
            f"let s1 : x c28 1 % 2 ^ 64 ≡ cond {G5} 0 (cond {G4} 0 (cond {G3} (2 ^ 64 - 1) (cond {G2} 0 (cond {G1} {Yc} 0)))) % 2 ^ 64 = grind_qf only (g11, g14, g18, g21, g26, fl, f8, f2) in",
        ]
    if signed:
        lo, hi = "(x c16 7 % 2 ^ 64)", "(x c16 6 % 2 ^ 64)"
        r7 = f"cond {G2} 0 (cond {G1} {Lc} {Yc})"
        r6 = f"cond {G2} 0 (cond {G1} {Yc} 0)"
        n10 = f"((2 ^ 64 - 1 - {hi} + cond (eqb {lo} 0) 1 0) % 2 ^ 64)"
        n9 = f"((2 ^ 64 - {lo}) % 2 ^ 64)"
        facts += [
            f"let g29 : cond_holds ge c29.registers.nzcv ≡ {G3} = grind_qf only f2 in",
            f"let g19 : cond_holds lt c19.registers.nzcv ≡ {G4} = grind_qf only f4 in",
            f"let g34 : cond_holds hi c34.registers.nzcv ≡ {G5} = grind_qf in",
            f"let r7 : x c16 7 % 2 ^ 64 ≡ ({r7}) % 2 ^ 64 = grind_qf only (g11, g14, fl, f8, f2) in",
            f"let r6 : x c16 6 % 2 ^ 64 ≡ ({r6}) % 2 ^ 64 = grind_qf only (g11, g14, fl, f8, f2) in",
            f"let n9 : x c17 9 % 2 ^ 64 ≡ {n9} = grind_qf in",
            f"let n10 : x c18 10 % 2 ^ 64 ≡ {n10} = grind_qf in",
            f"let m13 : x c23 13 % 2 ^ 64 ≡ cond {G4} 0 (2 ^ 64 - 1) = grind_qf only f4 in",
            f"let m14 : x c28 14 % 2 ^ 64 ≡ cond {G4} (2 ^ 63) (2 ^ 63 - 1) = grind_qf only f4 in",
            f"let s0 : x c36 0 % 2 ^ 64 ≡ cond {G5} 0 (cond {G3} (cond {G4} 0 (2 ^ 64 - 1)) (cond {G4} {n9} {lo})) % 2 ^ 64 = grind_qf only (g19, g29, g34, m13, m14, n9, n10) in",
            f"let s1 : x c36 1 % 2 ^ 64 ≡ cond {G5} 0 (cond {G3} (cond {G4} (2 ^ 63) (2 ^ 63 - 1)) (cond {G4} {n10} {hi})) % 2 ^ 64 = grind_qf only (g19, g29, g34, m13, m14, n9, n10) in",
            f"let sem = reads_saturated {FMT[f]} (x cpu 0) a v {t} held gives in",
            f"let lo_small : {lo} < 2 ^ 64 = omega in",
            f"let hi_small : {hi} < 2 ^ 64 = omega in",
            f"let words : {G3} ≡ false → long {lo} {hi} ≡ cond {G2} 0 (({M}) * 2 ^ ({E} - {bias}) / 2 ^ {fb}) ="
            f" λ nb. grind only (r7, r6, core_i {fb} {bias} {E} {T} omega omega t_small omega omega (grind only nb)) in",
        ]
    if not signed:
        facts.append(
            f"let sem = reads_saturated {FMT[f]} (x cpu 0) a v {t} held gives in"
        )
        facts.append(
            f"let core = core_u {fb} {bias} {E} {T} omega omega t_small omega omega in"
        )
    return facts


def float_value(f, t):
    p = PARAMS[f]
    fb, eb, bias, bits = p["fb"], p["eb"], p["bias"], p["bits"]
    B = f"(x cpu 0 % 2 ^ {bits})"
    E = f"({B} / 2 ^ {fb} % 2 ^ {eb})"
    T = f"({B} % 2 ^ {fb})"
    sign_word = B if bits == 64 else f"({B} * 2 ^ 32)"
    G5 = f"(eqb {E} {2 ** eb - 1} && not (eqb {T} 0))"
    G4 = f"(leb (2 ^ {bits - 1}) {B})"
    if t != "u128":
        lo, hi = "(x c16 7 % 2 ^ 64)", "(x c16 6 % 2 ^ 64)"
        G3 = f"(leb {bias + 127} {E})"
        return (f"ap₂ (λ p q. p + 2 ^ 64 * q) s0 s1 ∙ outer_i {G5} {G3} {G4} {lo} {hi} _ lo_small hi_small words"
                f" ∙ sym (spec_bits{bits}i {B} b_small) ∙ ap encoded sem")
    return (f"ap₂ (λ p q. p + 2 ^ 64 * q) s0 s1 ∙ outer_u {G5} {G4} _ _ _ core"
            f" ∙ sym (spec_bits{bits} {B} b_small) ∙ ap encoded sem")


FMT = {"f32": "binary32", "f64": "binary64"}


def write_long_casts(W):
    out = []
    # ---- to a type of at most 64 bits: the low bits
    for f in BIG:
        for t, wt in BITS.items():
            words = W["cast", f"{f}_{t}"]
            name = f"{f}_{t}"
            whole = f"let whole = narrow_128_{wt} a in"
            value = f"omega only (whole, held, encoded-wrapping {t} a v gives)"
            out.append(
                f"pub truncated_{name} : CorrectLongToWord (λ ty a. truncated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"truncated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (whole,), None, done(0)) + "\n"
            )
            out.append(
                f"pub cast_{name} : CorrectLongToWord (λ ty a. cast_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"cast_{name} = plain_to_word {f} {t} {words_list(words)} truncated_{name}\n"
            )
    # ---- to a type of at most 64 bits, to the nearest end of its range
    for f in BIG:
        for t, wt in BITS.items():
            words = W["saturating_cast", f"{f}_{t}"]
            name = f"{f}_{t}"
            arm = "(λ n is. let fit_is = rw is at fit in let held_is = rw is at held in rw is (grind_qf only (fit_is, held_is)))"
            value = f"by_sign a {arm} {arm} ∙ ap encoded_some gives"
            out.append(
                f"pub saturated_{name} : CorrectLongToWord (λ ty a. saturated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\nunfolding xor\n"
                f"saturated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (), None, done(0)) + "\n"
            )
    # ---- between 128-bit types
    for f in BIG:
        for t in BIG:
            name = f"{f}_{t}"
            words = W["cast", name]
            value = "omega only (held, encoded-wrapping %s a v gives)" % t
            out.append(
                f"pub truncated_{name} : CorrectLongToLong (λ ty a. truncated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"truncated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (), None, done(0)) + "\n"
            )
            out.append(
                f"pub cast_{name} : CorrectLongToLong (λ ty a. cast_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"cast_{name} = plain_to_long {f} {t} {words_list(words)} truncated_{name}\n"
            )
            words = W["saturating_cast", name]
            arm = "(λ n is. let fit_is = rw is at fit in let held_is = rw is at held in rw is (grind_qf only (fit_is, held_is)))"
            value = f"by_sign a {arm} {arm} ∙ ap encoded_some gives"
            out.append(
                f"pub saturated_{name} : CorrectLongToLong (λ ty a. saturated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\nunfolding xor\n"
                f"saturated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (), None, done(0)) + "\n"
            )
    # ---- from a type of at most 64 bits
    for f, wf in BITS.items():
        for t in BIG:
            name = f"{f}_{t}"
            words = W["cast", name]
            if wf == 64:
                whole = f"let whole : x cpu 0 % 2 ^ 64 ≡ to_bits {f} a = held in"
            elif f[0] == "i":
                whole = f"let whole = extended_{f} (x cpu 0) a fit held in"
            else:
                whole = f"let whole = extended_{f} (x cpu 0) a fit held in"
            arm = "(λ n is. let fit_is = rw is at fit in let whole_is = rw is at whole in rw is (grind_qf only (fit_is, whole_is)))"
            value = f"by_sign a {arm} {arm} ∙ ap encoded_some gives"
            out.append(
                f"pub truncated_{name} : CorrectWordToLong (λ ty a. truncated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\nunfolding xor\n"
                f"truncated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (whole,), None, done(0)) + "\n"
            )
            out.append(
                f"pub cast_{name} : CorrectWordToLong (λ ty a. cast_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\n"
                f"cast_{name} = plain_from_word {f} {t} {words_list(words)} truncated_{name}\n"
            )
            words = W["saturating_cast", name]
            out.append(
                f"pub saturated_{name} : CorrectWordToLong (λ ty a. saturated_value (S.Ty.int {t}) (int ty a)) {f}\n"
                f"    {words_list(words)}\nunfolding xor\n"
                f"saturated_{name} a v fit gives image rights cpu start code held =\n"
                + proof(words, value, (whole,), None, done(0)) + "\n"
            )
    # ---- from a float
    for f, fmt in (("f32", "binary32"), ("f64", "binary64")):
        for t in BIG:
            name = f"{f}_{t}"
            words = W["saturating_cast", name]
            facts = float_facts(f, t, words)
            out.append(
                f"pub saturated_{name} : CorrectSaturatingToLong {fmt} {t}\n    {words_list(words)}\nunfolding xor\n"
                f"saturated_{name} a v gives image rights cpu start code held =\n"
                + proof(words, float_value(f, t), facts, None, done(0)) + "\n"
            )
            same = W["cast", name]
            assert same == words
            out.append(
                f"pub cast_{name} : CorrectFloatToLong {fmt} {t}\n    {words_list(words)}\n"
                f"cast_{name} a v turns image rights cpu start code held =\n"
                f"    saturated_{name} a v (turns_saturated {t} {fmt} (x cpu 0) a v refl trunc_stable_{t} held turns)\n"
                f"      image rights cpu start code held\n"
            )
    write_module("LongCasts", "Casts with a 128-bit side.", out, uses=["RattleLanguage.Syntax as S"])
    return ["LongCasts"]
