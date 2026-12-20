# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact words of the encoders that `ops.rs` uses.

`stage2/encoders` proves for each encoder that the word it returns decodes right. Stage 1 proves
things about concrete words, so the connection needs the numbers: each encoder here gets a second
clause `ensures word { result ≡ specs.w_NAME args }`, with `w_NAME` a plain sum.

This file writes `encoders/specs/Words.antt` and `encoders/proofs/Words.antt`. It is run by
`prove_stage2.py`, and what it writes says that it is generated.
"""

import re
from pathlib import Path

# A register operand is below 32, an immediate below its limit.
BOUNDS = {
    "reg": "{n} < 32",
    "imm12": "{n} < 4096",
    "imm16": "{n} < 65536",
    "hw": "{n} < 4",
    "r64": "{n} < 64",
}


def requires(params):
    parts = [BOUNDS[k].format(n=n) for n, k in params if k in BOUNDS]
    return " × ".join(parts)


# name -> dict(params, formula, proof)
#   params: [(rust name, kind)] with kind in BOUNDS or "width" / "cond" / "bool"
#   formula: AnTT text of the word, in the parameter names
#   proof: AnTT text of the proof, or None when the default tactic proves it
#   needs_def: a spec definition to write by clauses instead of `formula` (list of (lhs, rhs))
ENCODERS = {}


def enc(name, params, formula=None, proof=None, clauses=None, new=False, bare=False):
    """`bare`: the encoder is only there so that the code compiles, and has no word clause."""
    ENCODERS[name] = dict(params=params, formula=formula, proof=proof, clauses=clauses, new=new, bare=bare)


# ---- Phase 1: the extensions and moves that `mask_int` and `extend_int` use, and the loads of constants
enc("ubfm64", [("rd", "reg"), ("rn", "reg"), ("immr", "r64"), ("imms", "r64")],
    "0xd3400000 + immr * 65536 + imms * 1024 + rn * 32 + rd",
    proof="""
      let (hrd, hrn, hir, his) = known.requires in
      ap (λ t. bit_or (bit_or (bit_or 0xd3400000 (((bit_and known.args.immr 63) * 65536) % 2 ^ 32))
            (((bit_and known.args.imms 63) * 1024) % 2 ^ 32)) t) known.rd_rn.ensures.value
      ∙ pack_bfm 0xd3400000 (known.args.rn * 32 + known.args.rd) known.args.immr known.args.imms omega (omega only (hrd, hrn)) hir his
      ∙ omega""")
enc("sbfm64", [("rd", "reg"), ("rn", "reg"), ("immr", "r64"), ("imms", "r64")],
    "0x93400000 + immr * 65536 + imms * 1024 + rn * 32 + rd",
    proof="""
      let (hrd, hrn, hir, his) = known.requires in
      ap (λ t. bit_or (bit_or (bit_or 0x93400000 (((bit_and known.args.immr 63) * 65536) % 2 ^ 32))
            (((bit_and known.args.imms 63) * 1024) % 2 ^ 32)) t) known.rd_rn.ensures.value
      ∙ pack_bfm 0x93400000 (known.args.rn * 32 + known.args.rd) known.args.immr known.args.imms omega (omega only (hrd, hrn)) hir his
      ∙ omega""")
enc("mov_reg", [("rd", "reg"), ("rm", "reg")], "0xaa0003e0 + rm * 65536 + rd",
    proof="""
      let (hrd, hrm) = known.requires in
      let h1 : ((bit_and known.args.rm 31) * 65536) % 2 ^ 32 ≡ known.args.rm * 65536 =
        ap (λ x. (x * 65536) % 2 ^ 32) (bit_and_lt known.args.rm 5 hrm) ∙ mod32_id _ (omega only hrm) in
      let h2 : bit_and known.args.rd 31 ≡ known.args.rd = bit_and_lt known.args.rd 5 hrd in
      let s1 : bit_or 0xaa0003e0 (known.args.rm * 65536) ≡ 0xaa0003e0 + known.args.rm * 65536 =
        bit_or_window_add 0xaa0003e0 known.args.rm 16 5 refl hrm in
      let s2 : bit_or (0xaa0003e0 + known.args.rm * 65536) known.args.rd ≡ 0xaa0003e0 + known.args.rm * 65536 + known.args.rd =
        bit_or_aligned (0xaa0003e0 + known.args.rm * 65536) known.args.rd 5 omega hrd in
      ap (λ x. bit_or (bit_or 0xaa0003e0 x) (bit_and known.args.rd 31)) h1
      ∙ ap (λ y. bit_or (bit_or 0xaa0003e0 (known.args.rm * 65536)) y) h2
      ∙ ap (λ t. bit_or t known.args.rd) s1
      ∙ s2""")
for _n, _c in (("movz", 0xd2800000), ("movk", 0xf2800000), ("movn", 0x92800000)):
    enc(_n, [("rd", "reg"), ("imm16", "imm16"), ("hw", "hw")],
        f"0x{_c:08x} + hw * 2 ^ 21 + imm16 * 32 + rd",
        proof=f"""
      let (hrd, himm, hhw) = known.requires in
      pack_mov_wide 0x{_c:08x} known.args.rd known.args.imm16 known.args.hw omega hrd himm hhw""")
def rrr(name, const, new=False):
    """`CONST | rd_rn_rm(rd, rn, rm)`."""
    enc(name, [("rd", "reg"), ("rn", "reg"), ("rm", "reg")],
        f"0x{const:08x} + rm * 65536 + rn * 32 + rd", new=new,
        proof=f"""
      let (hrd, hrn, hrm) = known.requires in
      ap (bit_or 0x{const:08x}) known.rd_rn_rm.ensures.value
      ∙ bit_or_op_rd_rn_rm 0x{const:08x} known.args.rd known.args.rn known.args.rm refl refl hrd hrn hrm""")


def rr(name, const, new=False, a="rd", b="rn"):
    """`CONST | rd_rn(a, b)`."""
    enc(name, [(a, "reg"), (b, "reg")], f"0x{const:08x} + {b} * 32 + {a}", new=new,
        proof=f"""
      let (hrd, hrn) = known.requires in
      ap (bit_or 0x{const:08x}) known.rd_rn.ensures.value
      ∙ bit_or_aligned 0x{const:08x} (known.args.{b} * 32 + known.args.{a}) 10 omega (omega only (hrd, hrn))
      ∙ omega""")


rrr("sub_reg", 0xCB000000)
rrr("orr_reg", 0xAA000000, new=True)
rrr("add_reg", 0x8B000000)
rrr("subs_reg", 0xEB000000)
rrr("mul", 0x9B007C00)
enc("msub", [("rd", "reg"), ("rn", "reg"), ("rm", "reg"), ("ra", "reg")],
    "0x9b008000 + rm * 65536 + ra * 1024 + rn * 32 + rd", new=True,
    proof="""
      let (hrd, hrn, hrm, hra) = known.requires in
      let h1 : ((bit_and known.args.rm 31) * 65536) % 2 ^ 32 ≡ known.args.rm * 65536 =
        ap (λ x. (x * 65536) % 2 ^ 32) (bit_and_lt known.args.rm 5 hrm) ∙ mod32_id _ (omega only hrm) in
      let h2 : ((bit_and known.args.ra 31) * 1024) % 2 ^ 32 ≡ known.args.ra * 1024 =
        ap (λ x. (x * 1024) % 2 ^ 32) (bit_and_lt known.args.ra 5 hra) ∙ mod32_id _ (omega only hra) in
      let s1 : bit_or 0x9b008000 (known.args.rm * 65536) ≡ 0x9b008000 + known.args.rm * 65536 =
        bit_or_window_add 0x9b008000 known.args.rm 16 5 refl hrm in
      let s2 : bit_or (0x9b008000 + known.args.rm * 65536) (known.args.ra * 1024) ≡ 0x9b008000 + known.args.rm * 65536 + known.args.ra * 1024 =
        bit_or_window_add (0x9b008000 + known.args.rm * 65536) known.args.ra 10 5 omega hra in
      let s3 : bit_or (0x9b008000 + known.args.rm * 65536 + known.args.ra * 1024) (known.args.rn * 32 + known.args.rd) ≡ 0x9b008000 + known.args.rm * 65536 + known.args.ra * 1024 + known.args.rn * 32 + known.args.rd =
        bit_or_aligned (0x9b008000 + known.args.rm * 65536 + known.args.ra * 1024) (known.args.rn * 32 + known.args.rd) 10 omega (omega only (hrd, hrn)) ∙ omega in
      ap (λ x. bit_or (bit_or (bit_or 0x9b008000 x) (((bit_and known.args.ra 31) * 1024) % 2 ^ 32)) known.rd_rn.result) h1
      ∙ ap (λ y. bit_or (bit_or (bit_or 0x9b008000 (known.args.rm * 65536)) y) known.rd_rn.result) h2
      ∙ ap (λ z. bit_or (bit_or (bit_or 0x9b008000 (known.args.rm * 65536)) (known.args.ra * 1024)) z) known.rd_rn.ensures.value
      ∙ ap (λ t. bit_or (bit_or t (known.args.ra * 1024)) (known.args.rn * 32 + known.args.rd)) s1
      ∙ ap (λ t. bit_or t (known.args.rn * 32 + known.args.rd)) s2
      ∙ s3""")
rrr("adds_reg", 0xAB000000, new=True)
rrr("adc_reg", 0x9A000000, new=True)
rrr("adcs_reg", 0xBA000000, new=True)
rrr("sbc_reg", 0xDA000000, new=True)
rrr("sbcs_reg", 0xFA000000, new=True)
rrr("and_reg", 0x8A000000, new=True)
rrr("eor_reg", 0xCA000000, new=True)
rrr("lslv", 0x9AC02000, new=True)
rrr("lsrv", 0x9AC02400, new=True)
rrr("asrv", 0x9AC02800, new=True)
rrr("rorv", 0x9AC02C00, new=True)
rrr("rorv32", 0x1AC02C00, new=True)
rrr("udiv", 0x9AC00800, new=True)
rrr("sdiv", 0x9AC00C00, new=True)
rrr("umulh", 0x9BC07C00, new=True)
rrr("smulh", 0x9B407C00, new=True)
rr("rbit", 0xDAC00000, new=True)
rr("clz", 0xDAC01000, new=True)
rr("rev64", 0xDAC00C00, new=True)
rr("rev32", 0x5AC00800, new=True)
rr("rev16", 0x5AC00400, new=True)
enc("neg_reg", [("rd", "reg"), ("rm", "reg")], "w_sub_reg rd 31 rm", new=True)
enc("mvn_reg", [("rd", "reg"), ("rm", "reg")], "0xaa2003e0 + rm * 65536 + rd", new=True,
    proof="""
      let (hrd, hrm) = known.requires in
      let h1 : ((bit_and known.args.rm 31) * 65536) % 2 ^ 32 ≡ known.args.rm * 65536 =
        ap (λ x. (x * 65536) % 2 ^ 32) (bit_and_lt known.args.rm 5 hrm) ∙ mod32_id _ (omega only hrm) in
      let h2 : bit_and known.args.rd 31 ≡ known.args.rd = bit_and_lt known.args.rd 5 hrd in
      let s1 : bit_or 0xaa2003e0 (known.args.rm * 65536) ≡ 0xaa2003e0 + known.args.rm * 65536 =
        bit_or_window_add 0xaa2003e0 known.args.rm 16 5 refl hrm in
      let s2 : bit_or (0xaa2003e0 + known.args.rm * 65536) known.args.rd ≡ 0xaa2003e0 + known.args.rm * 65536 + known.args.rd =
        bit_or_aligned (0xaa2003e0 + known.args.rm * 65536) known.args.rd 5 omega hrd in
      ap (λ x. bit_or (bit_or 0xaa2003e0 x) (bit_and known.args.rd 31)) h1
      ∙ ap (λ y. bit_or (bit_or 0xaa2003e0 (known.args.rm * 65536)) y) h2
      ∙ ap (λ t. bit_or t known.args.rd) s1
      ∙ s2""")
enc("lsr_imm", [("rd", "reg"), ("rn", "reg"), ("k", "any")], "w_ubfm64 rd rn (k % 64) 63", new=True,
    proof="""
      known.ubfm64.ensures.word
      ∙ ap (λ i. w_ubfm64 known.args.rd known.args.rn i 63) (bit_and_mask known.args.k 6)""")

rr("cnt_8b", 0x0E205800, new=True, a="vd", b="vn")
rr("addv_8b", 0x0E31B800, new=True, a="vd", b="vn")
rr("umov_b0", 0x0E013C00, new=True, b="vn")
enc("lsl_imm", [("rd", "reg"), ("rn", "reg"), ("k", "any")],
    "cond (eqb (k % 64) 0) (w_mov_reg rd rn) (w_ubfm64 rd rn (64 - k % 64) (63 - k % 64))", new=True,
    proof="""
      let hs : known.s.result ≡ known.args.k % 64 = known.s.is ∙ bit_and_mask known.args.k 6 in
      elim known.if-s-eq0.branch [
        | inl way ↦ grind_qf only (way.value-is, way.mov_reg.ensures.word, hs, way.if-s-eq0.is)
        | inr way ↦
            let h1 = way.wrapping_sub.ensures.exact (omega only hs) in
            let h2 = way.wrapping_sub-else-s-eq0.ensures.exact (omega only hs) in
            grind_qf only (way.value-is, way.ubfm64.ensures.word, hs, way.if-s-eq0.is, h1, h2)
      ]""")
enc("uxt", [("w", "width"), ("rd", "reg"), ("rn", "reg")],
    clauses=[("Width.B8", "w_ubfm64 rd rn 0 7"), ("Width.B16", "w_ubfm64 rd rn 0 15"),
             ("Width.B32", "w_ubfm64 rd rn 0 31"), ("Width.B64", "w_mov_reg rd rn")])
enc("sxt", [("w", "width"), ("rd", "reg"), ("rn", "reg")],
    clauses=[("Width.B8", "w_sbfm64 rd rn 0 7"), ("Width.B16", "w_sbfm64 rd rn 0 15"),
             ("Width.B32", "w_sbfm64 rd rn 0 31"), ("Width.B64", "w_mov_reg rd rn")])

# ---- Phase 2: comparisons, selections and the arithmetic shift
enc("subs_imm", [("rd", "reg"), ("rn", "reg"), ("imm", "imm12")], "0xf1000000 + imm * 1024 + rn * 32 + rd", new=False,
    proof="""
      let (hrd, hrn, himm) = known.requires in
      ap (bit_or 0xf1000000) known.rd_rn_imm12.ensures.value
      ∙ bit_or_aligned 0xf1000000 (known.args.imm * 1024 + known.args.rn * 32 + known.args.rd) 22 omega (omega only (hrd, hrn, himm))
      ∙ omega""")
enc("cmp_imm", [("rn", "reg"), ("imm", "imm12")], "w_subs_imm 31 rn imm", new=False)
enc("cmp_reg", [("rn", "reg"), ("rm", "reg")], "w_subs_reg 31 rn rm", new=False)
enc("asr_imm", [("rd", "reg"), ("rn", "reg"), ("k", "any")], "w_sbfm64 rd rn (k % 64) 63", new=False,
    proof="""
      known.sbfm64.ensures.word
      ∙ ap (λ i. w_sbfm64 known.args.rd known.args.rn i 63) (bit_and_mask known.args.k 6)""")
enc("csel", [("rd", "reg"), ("rn", "reg"), ("rm", "reg"), ("c", "cond")],
    "0x9a800000 + rm * 65536 + cond_code c * 4096 + rn * 32 + rd", new=False,
    proof="""
      let (hrd, hrn, hrm) = known.requires in
      let cc = cond_code known.args.c in
      let hcc : cc < 16 = omega only (cond_code_lt known.args.c) in
      let h1 : ((bit_and known.args.rm 31) * 65536) % 2 ^ 32 ≡ known.args.rm * 65536 =
        ap (λ x. (x * 65536) % 2 ^ 32) (bit_and_lt known.args.rm 5 hrm) ∙ mod32_id _ (omega only hrm) in
      let h2 : (known.code.result * 4096) % 2 ^ 32 ≡ cc * 4096 =
        ap (λ x. (x * 4096) % 2 ^ 32) known.code.ensures.value ∙ mod32_id _ (omega only hcc) in
      let s1 = bit_or_aligned 0x9a800000 (known.args.rm * 65536) 21 omega (omega only hrm) in
      let s2 = bit_or_aligned (0x9a800000 + known.args.rm * 65536) (cc * 4096) 16 omega (omega only hcc) in
      let s3 = bit_or_aligned (0x9a800000 + known.args.rm * 65536 + cc * 4096) (known.args.rn * 32 + known.args.rd) 12 omega (omega only (hrd, hrn)) in
      ap (λ x. bit_or (bit_or (bit_or 0x9a800000 x) ((known.code.result * 4096) % 2 ^ 32)) known.rd_rn.result) h1
      ∙ ap (λ y. bit_or (bit_or (bit_or 0x9a800000 (known.args.rm * 65536)) y) known.rd_rn.result) h2
      ∙ ap (λ z. bit_or (bit_or (bit_or 0x9a800000 (known.args.rm * 65536)) (cc * 4096)) z) known.rd_rn.ensures.value
      ∙ ap (λ t. bit_or (bit_or t (cc * 4096)) (known.args.rn * 32 + known.args.rd)) s1
      ∙ ap (λ t. bit_or t (known.args.rn * 32 + known.args.rd)) s2
      ∙ s3
      ∙ omega""")
enc("cset", [("rd", "reg"), ("c", "cond")], "0x9a9f07e0 + invert_code (cond_code c) * 4096 + rd", new=False,
    proof="""
      let hrd = known.requires in
      let ic = invert_code (cond_code known.args.c) in
      let hic : ic < 16 = omega only (cond_code_lt known.args.c) in
      let hcode : known.code.result ≡ ic = known.code.ensures.value ∙ known.invert.ensures.value in
      let h1 : (known.code.result * 4096) % 2 ^ 32 ≡ ic * 4096 =
        ap (λ x. (x * 4096) % 2 ^ 32) hcode ∙ mod32_id _ (omega only hic) in
      let h2 : bit_and known.args.rd 31 ≡ known.args.rd = bit_and_lt known.args.rd 5 hrd in
      let s1 : bit_or 0x9a9f07e0 (ic * 4096) ≡ 0x9a9f07e0 + ic * 4096 =
        bit_or_window_add 0x9a9f07e0 ic 12 4 refl hic in
      let s2 : bit_or (0x9a9f07e0 + ic * 4096) known.args.rd ≡ 0x9a9f07e0 + ic * 4096 + known.args.rd =
        bit_or_aligned (0x9a9f07e0 + ic * 4096) known.args.rd 5 omega hrd in
      ap (λ x. bit_or (bit_or 0x9a9f07e0 x) (bit_and known.args.rd 31)) h1
      ∙ ap (λ y. bit_or (bit_or 0x9a9f07e0 (ic * 4096)) y) h2
      ∙ ap (λ t. bit_or t known.args.rd) s1
      ∙ s2""")

enc("fmov_from_gpr", [("is_double", "bool"), ("fd", "reg"), ("rn", "reg")],
    "cond is_double (0x9e670000 + rn * 32 + fd) (0x1e270000 + rn * 32 + fd)",
    proof="""
      let (hfd, hrn) = known.requires in
      elim known.if-is_double.branch [
        | inl wt ↦
            let hpack : bit_or 0x9e670000 wt.rd_rn.result ≡ 0x9e670000 + known.args.rn * 32 + known.args.fd =
              ap (bit_or 0x9e670000) wt.rd_rn.ensures.value
              ∙ bit_or_aligned 0x9e670000 (known.args.rn * 32 + known.args.fd) 10 omega (omega only (hfd, hrn))
              ∙ omega in
            subst (λ d. known.if-is_double.value ≡ cond d (0x9e670000 + known.args.rn * 32 + known.args.fd) (0x1e270000 + known.args.rn * 32 + known.args.fd))
              (sym wt.if-is_double.is) (wt.value-is ∙ hpack)
        | inr wf ↦
            let hpack : bit_or 0x1e270000 wf.rd_rn-else-is_double.result ≡ 0x1e270000 + known.args.rn * 32 + known.args.fd =
              ap (bit_or 0x1e270000) wf.rd_rn-else-is_double.ensures.value
              ∙ bit_or_aligned 0x1e270000 (known.args.rn * 32 + known.args.fd) 10 omega (omega only (hfd, hrn))
              ∙ omega in
            subst (λ d. known.if-is_double.value ≡ cond d (0x9e670000 + known.args.rn * 32 + known.args.fd) (0x1e270000 + known.args.rn * 32 + known.args.fd))
              (sym wf.if-is_double.is) (wf.value-is ∙ hpack)
      ]""")


# ---- Phase 3: floating-point encoders (`emit_unary_float`, `emit_binary_float`)
enc("fmov_to_gpr", [("is_double", "bool"), ("rd", "reg"), ("fn_reg", "reg")],
    "cond is_double (0x9e660000 + fn_reg * 32 + rd) (0x1e260000 + fn_reg * 32 + rd)",
    proof="""
      let (hrd, hfn) = known.requires in
      elim known.if-is_double.branch [
        | inl wt ↦
            let hpack : bit_or 0x9e660000 wt.rd_rn.result ≡ 0x9e660000 + known.args.fn_reg * 32 + known.args.rd =
              ap (bit_or 0x9e660000) wt.rd_rn.ensures.value
              ∙ bit_or_aligned 0x9e660000 (known.args.fn_reg * 32 + known.args.rd) 10 omega (omega only (hrd, hfn))
              ∙ omega in
            subst (λ d. known.if-is_double.value ≡ cond d (0x9e660000 + known.args.fn_reg * 32 + known.args.rd) (0x1e260000 + known.args.fn_reg * 32 + known.args.rd))
              (sym wt.if-is_double.is) (wt.value-is ∙ hpack)
        | inr wf ↦
            let hpack : bit_or 0x1e260000 wf.rd_rn-else-is_double.result ≡ 0x1e260000 + known.args.fn_reg * 32 + known.args.rd =
              ap (bit_or 0x1e260000) wf.rd_rn-else-is_double.ensures.value
              ∙ bit_or_aligned 0x1e260000 (known.args.fn_reg * 32 + known.args.rd) 10 omega (omega only (hrd, hfn))
              ∙ omega in
            subst (λ d. known.if-is_double.value ≡ cond d (0x9e660000 + known.args.fn_reg * 32 + known.args.rd) (0x1e260000 + known.args.fn_reg * 32 + known.args.rd))
              (sym wf.if-is_double.is) (wf.value-is ∙ hpack)
      ]""")

enc("ftype", [("is_double", "bool")], "cond is_double 0x00400000 0",
    proof="""
      elim known.if-is_double.branch [
        | inl wt ↦ subst (λ d. known.if-is_double.value ≡ cond d 0x00400000 0) (sym wt.if-is_double.is) wt.value-is
        | inr wf ↦ subst (λ d. known.if-is_double.value ≡ cond d 0x00400000 0) (sym wf.if-is_double.is) wf.value-is
      ]""")

def fp_rrr(name, const, new=True):
    enc(name, [("d", "bool"), ("fd", "reg"), ("fn_r", "reg"), ("fm", "reg")],
        f"0x{const:08x} + cond d 0x00400000 0 + fm * 65536 + fn_r * 32 + fd", new=new,
        proof=f"""
      let (hfd, hfn, hfm) = known.requires in
      let hft = known.ftype.ensures.value in
      elim known.args.d as (λ db. known.args.d ≡ db → known.ftype.result ≡ cond db 0x00400000 0 → bit_or (bit_or 0x{const:08x} known.ftype.result) known.rd_rn_rm.result ≡ 0x{const:08x} + cond db 0x00400000 0 + known.args.fm * 65536 + known.args.fn_r * 32 + known.args.fd) [
        | true ↦ λ _ hf.
            ap (λ t. bit_or t known.rd_rn_rm.result) (ap (bit_or 0x{const:08x}) hf ∙ bit_or_window_add 0x{const:08x} 1 22 1 refl omega)
            ∙ ap (bit_or (0x{const:08x} + 0x00400000)) known.rd_rn_rm.ensures.value
            ∙ bit_or_op_rd_rn_rm (0x{const:08x} + 0x00400000) known.args.fd known.args.fn_r known.args.fm refl refl hfd hfn hfm
        | false ↦ λ _ hf.
            ap (λ t. bit_or t known.rd_rn_rm.result) (ap (bit_or 0x{const:08x}) hf ∙ bit_or_aligned 0x{const:08x} 0 0 omega omega ∙ omega)
            ∙ ap (bit_or 0x{const:08x}) known.rd_rn_rm.ensures.value
            ∙ bit_or_op_rd_rn_rm 0x{const:08x} known.args.fd known.args.fn_r known.args.fm refl refl hfd hfn hfm
      ] refl hft""")

def fp_rr(name, const, new=True):
    enc(name, [("d", "bool"), ("fd", "reg"), ("fn_r", "reg")],
        f"0x{const:08x} + cond d 0x00400000 0 + fn_r * 32 + fd", new=new,
        proof=f"""
      let (hfd, hfn) = known.requires in
      let hft = known.ftype.ensures.value in
      elim known.args.d as (λ db. known.args.d ≡ db → known.ftype.result ≡ cond db 0x00400000 0 → bit_or (bit_or 0x{const:08x} known.ftype.result) known.rd_rn.result ≡ 0x{const:08x} + cond db 0x00400000 0 + known.args.fn_r * 32 + known.args.fd) [
        | true ↦ λ _ hf.
            ap (λ t. bit_or t known.rd_rn.result) (ap (bit_or 0x{const:08x}) hf ∙ bit_or_window_add 0x{const:08x} 1 22 1 refl omega)
            ∙ ap (bit_or (0x{const:08x} + 0x00400000)) known.rd_rn.ensures.value
            ∙ bit_or_aligned (0x{const:08x} + 0x00400000) (known.args.fn_r * 32 + known.args.fd) 10 omega (omega only (hfd, hfn))
            ∙ omega
        | false ↦ λ _ hf.
            ap (λ t. bit_or t known.rd_rn.result) (ap (bit_or 0x{const:08x}) hf ∙ bit_or_aligned 0x{const:08x} 0 0 omega omega ∙ omega)
            ∙ ap (bit_or 0x{const:08x}) known.rd_rn.ensures.value
            ∙ bit_or_aligned 0x{const:08x} (known.args.fn_r * 32 + known.args.fd) 10 omega (omega only (hfd, hfn))
            ∙ omega
      ] refl hft""")

fp_rrr("fadd", 0x1E202800, new=False)
fp_rrr("fsub", 0x1E203800)
fp_rrr("fmul", 0x1E200800, new=False)
fp_rrr("fdiv", 0x1E201800)
fp_rrr("fmin", 0x1E205800)
fp_rrr("fmax", 0x1E204800)
fp_rr("fsqrt", 0x1E21C000)
fp_rr("fabs", 0x1E20C000)
fp_rr("fneg", 0x1E214000)
fp_rr("frintz", 0x1E25C000)
fp_rr("frintm", 0x1E254000)
fp_rr("frintp", 0x1E24C000)
fp_rr("frinta", 0x1E264000)
fp_rr("frintn", 0x1E244000)

enc("fcmp", [("d", "bool"), ("fn_r", "reg"), ("fm", "reg")],
    "0x1e202000 + cond d 0x00400000 0 + fm * 65536 + fn_r * 32", new=True,
    proof="""
      let (hfn, hfm) = known.requires in
      let hft = known.ftype.ensures.value in
      let h1 : ((bit_and known.args.fm 31) * 65536) % 2 ^ 32 ≡ known.args.fm * 65536 =
        ap (λ x. (x * 65536) % 2 ^ 32) (bit_and_lt known.args.fm 5 hfm) ∙ mod32_id _ (omega only hfm) in
      let h2 : ((bit_and known.args.fn_r 31) * 32) % 2 ^ 32 ≡ known.args.fn_r * 32 =
        ap (λ x. (x * 32) % 2 ^ 32) (bit_and_lt known.args.fn_r 5 hfn) ∙ mod32_id _ (omega only hfn) in
      elim known.args.d as (λ db. known.args.d ≡ db → known.ftype.result ≡ cond db 0x00400000 0 → bit_or (bit_or (bit_or 0x1e202000 known.ftype.result) (((bit_and known.args.fm 31) * 65536) % 2 ^ 32)) (((bit_and known.args.fn_r 31) * 32) % 2 ^ 32) ≡ 0x1e202000 + cond db 0x00400000 0 + known.args.fm * 65536 + known.args.fn_r * 32) [
        | true ↦ λ _ hf.
            ap (λ t. bit_or (bit_or t (((bit_and known.args.fm 31) * 65536) % 2 ^ 32)) (((bit_and known.args.fn_r 31) * 32) % 2 ^ 32)) (ap (bit_or 0x1e202000) hf ∙ bit_or_window_add 0x1e202000 1 22 1 refl omega)
            ∙ ap (λ x. bit_or (bit_or (0x1e202000 + 0x00400000) x) (((bit_and known.args.fn_r 31) * 32) % 2 ^ 32)) h1
            ∙ ap (λ y. bit_or (bit_or (0x1e202000 + 0x00400000) (known.args.fm * 65536)) y) h2
            ∙ ap (λ t. bit_or t (known.args.fn_r * 32)) (bit_or_window_add (0x1e202000 + 0x00400000) known.args.fm 16 5 refl hfm)
            ∙ bit_or_aligned (0x1e202000 + 0x00400000 + known.args.fm * 65536) (known.args.fn_r * 32) 10 omega (omega only hfn)
            ∙ omega
        | false ↦ λ _ hf.
            ap (λ t. bit_or (bit_or t (((bit_and known.args.fm 31) * 65536) % 2 ^ 32)) (((bit_and known.args.fn_r 31) * 32) % 2 ^ 32)) (ap (bit_or 0x1e202000) hf ∙ bit_or_aligned 0x1e202000 0 0 omega omega ∙ omega)
            ∙ ap (λ x. bit_or (bit_or 0x1e202000 x) (((bit_and known.args.fn_r 31) * 32) % 2 ^ 32)) h1
            ∙ ap (λ y. bit_or (bit_or 0x1e202000 (known.args.fm * 65536)) y) h2
            ∙ ap (λ t. bit_or t (known.args.fn_r * 32)) (bit_or_window_add 0x1e202000 known.args.fm 16 5 refl hfm)
            ∙ bit_or_aligned (0x1e202000 + known.args.fm * 65536) (known.args.fn_r * 32) 10 omega (omega only hfn)
            ∙ omega
      ] refl hft""")

HELPERS = ["cond_code_lt", "mod32_id", "bit_and_window_zero", "bit_or_window_add", "bit_or_op_rd_rn_rm", "pack_mov_wide", "pack_bfm"]


def antt_block(text, name):
    """A top-level declaration of an AnTT file, from its signature to the blank line after it."""
    m = re.search(rf"(?m)^{re.escape(name)} :", text)
    start = m.start()
    end = re.search(r"\n\n(?=\S)", text[start:])
    return text[start : start + end.start()]


def sig(params):
    return " ".join(n for n, _ in params)


def ant_type(params):
    parts = []
    for n, k in params:
        parts.append({"width": "Width", "cond": "Cond", "bool": "Bool"}.get(k, "ℕ"))
    return " → ".join(parts + ["ℕ"])


def contract_clause(name):
    """The clause that `build_encoders_source` adds to the contract of `name`."""
    e = ENCODERS[name]
    if e["bare"]:
        return ""
    return f"\n    ensures word {{ result ≡ words.w_{name} {sig(e['params'])} }}"


def new_contract(name):
    e = ENCODERS[name]
    req = requires(e["params"])
    pre = f"    requires {{ {req} }}" if req else ""
    return pre + contract_clause(name)


def specs_text():
    out = [
        "-- Copyright 2026 Anthropic PBC",
        "-- SPDX-License-Identifier: Apache-2.0",
        "",
        "-- GENERATED by `stage2/ops/words.py`. Do not edit.",
        "-- The word that each encoder of `arm64.rt` returns, as a sum.",
        "",
        "from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌",
        "from Rattle.arm64_encoders.types use Cond, Width",
        "from Rattle.arm64_encoders.specs use cond_code, invert_code",
        "from native.Bool use eqb",
        "from std.Bool use Bool, cond, false, true",
        "from std.Path use ◌≡◌",
        "",
    ]
    for name, e in ENCODERS.items():
        if e["bare"]:
            continue
        out.append(f"abbrev pub w_{name} : {ant_type(e['params'])}")
        if e["clauses"]:
            for pat, rhs in e["clauses"]:
                lhs = " ".join(pat if k == "width" else n for n, k in e["params"])
                out.append(f"w_{name} {lhs} = {rhs}")
        else:
            out.append(f"w_{name} {sig(e['params'])} = {e['formula']}")
        out.append("")
    return "\n".join(out)


def proofs_text(lib_text):
    goals = [f"{n}-returns-clause-word-goal" for n, e in ENCODERS.items() if e["proof"] and not e["bare"]]
    out = [
        "-- Copyright 2026 Anthropic PBC",
        "-- SPDX-License-Identifier: Apache-2.0",
        "",
        "-- GENERATED by `stage2/ops/words.py`. Do not edit.",
        "-- Each encoder returns the word that `specs.w_NAME` says.",
        "",
        "from Prim.Native.Nat use bit_and, bit_or, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌",
        "from Arm64Stage2.Bits use bit_and_lt, bit_and_mask, bit_or_aligned, bit_or_shift_add",
        "from Rattle.arm64_encoders.specs use cond_code, invert_code",
        "from Rattle.arm64_encoders.types use Cond",
        "from Rattle.arm64_encoders.specs.Words use w_ubfm64, w_sbfm64",
        "from native.Bits use bit_and-bit_or_distrib_left, bit_and-bit_or_distrib_right, bit_and-eq-zero, bit_and_comm, bit_or-eq-add, mul-two-pow-bit_and, two-pow-le-two-pow, two-pow-pos",
        "from native.Nat use mod-eq_of_lt, mod-lt, pow-add",
        "from RattleGenerated.Prelude use ThisTarget",
        "from std.Logic use inl, inr",
        "from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌",
        "from std.Bool use cond, false, true",
        "",
        "mod Words ⦃this_target : ThisTarget⦄ where",
        "",
        "-- Copied from `encoders/proofs/Lib.antt` when this file is written.",
        *[antt_block(lib_text, h) + "\n" for h in HELPERS],
        "mod _ where",
        "  from Rattle.arm64_encoders.crate.needs use",
        "      " + ", ".join(goals) if goals else "",
        "",
    ]
    for n, e in ENCODERS.items():
        if not e["proof"]:
            continue
        out.append(f"  pub {n}-returns-clause-word {{𝓁}} : {n}-returns-clause-word-goal {{𝓁}}")
        out.append(f"  {n}-returns-clause-word known =" + e["proof"].replace("\n", "\n  "))
        out.append("")
    return "\n".join(out)


def write(specs_path, proofs_path, lib_proofs):
    Path(specs_path).write_text(specs_text() + "\n", encoding="utf-8")
    Path(proofs_path).write_text(proofs_text(Path(lib_proofs).read_text(encoding="utf-8")) + "\n", encoding="utf-8")
