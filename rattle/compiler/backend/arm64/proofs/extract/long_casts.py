# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The proofs for the casts with a 128-bit side: `emit_cast_128`."""

from proofs import BITS, done, proof, write_module

BIG = ("u128", "i128")


def words_list(ws):
    return "[ " + ", ".join(f"0x{w:08x}" for w in ws) + " ]" if ws else "[]"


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
    write_module("LongCasts", "Casts with a 128-bit side.", out, uses=["RattleLanguage.Syntax as S"])
    return ["LongCasts"]
