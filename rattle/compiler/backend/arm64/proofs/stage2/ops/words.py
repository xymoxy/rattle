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


def enc(name, params, formula=None, proof=None, clauses=None, new=False):
    ENCODERS[name] = dict(params=params, formula=formula, proof=proof, clauses=clauses, new=new)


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
enc("uxt", [("w", "width"), ("rd", "reg"), ("rn", "reg")],
    clauses=[("Width.B8", "w_ubfm64 rd rn 0 7"), ("Width.B16", "w_ubfm64 rd rn 0 15"),
             ("Width.B32", "w_ubfm64 rd rn 0 31"), ("Width.B64", "w_mov_reg rd rn")])
enc("sxt", [("w", "width"), ("rd", "reg"), ("rn", "reg")],
    clauses=[("Width.B8", "w_sbfm64 rd rn 0 7"), ("Width.B16", "w_sbfm64 rd rn 0 15"),
             ("Width.B32", "w_sbfm64 rd rn 0 31"), ("Width.B64", "w_mov_reg rd rn")])


HELPERS = ["mod32_id", "bit_and_window_zero", "bit_or_window_add", "bit_or_op_rd_rn_rm", "pack_mov_wide", "pack_bfm"]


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
        "from std.Bool use Bool, cond, false, true",
        "from std.Path use ◌≡◌",
        "",
    ]
    for name, e in ENCODERS.items():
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
    goals = [f"{n}-returns-clause-word-goal" for n, e in ENCODERS.items() if e["proof"]]
    out = [
        "-- Copyright 2026 Anthropic PBC",
        "-- SPDX-License-Identifier: Apache-2.0",
        "",
        "-- GENERATED by `stage2/ops/words.py`. Do not edit.",
        "-- Each encoder returns the word that `specs.w_NAME` says.",
        "",
        "from Prim.Native.Nat use bit_and, bit_or, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌",
        "from Arm64Stage2.Bits use bit_and_lt, bit_or_aligned, bit_or_shift_add",
        "from native.Bits use bit_and-bit_or_distrib_left, bit_and-bit_or_distrib_right, bit_and-eq-zero, bit_and_comm, bit_or-eq-add, mul-two-pow-bit_and, two-pow-le-two-pow, two-pow-pos",
        "from native.Nat use mod-eq_of_lt, mod-lt, pow-add",
        "from RattleGenerated.Prelude use ThisTarget",
        "from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌",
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
