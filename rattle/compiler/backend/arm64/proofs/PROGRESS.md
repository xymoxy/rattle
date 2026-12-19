# ARM64 Proof Progress

Updated: 2026-12-20 (local branch `experiment/arm64-proof`).

## Completed

### Step 1: Finish Stage 1 scalar operation gaps (DONE)
- **Model additions (`rattle/compiler/backend/refinement/arm64/`):**
  - Added scalar `fmin` / `fmax`, NEON `cnt` (`vec_cnt`, 8B & 16B), and NEON `addv` (`vec_addv`, 8B/16B/4H/8H/4S) to `Syntax.antt`, `Simd.antt`, `Decode.antt`, `Step.antt`, and `tests/src/Lib.antt`.
  - Fixed `fp_minnm` / `fp_maxnm` in `Simd.antt` per ARMv8-A manual (signaling NaNs return quiet NaN; `+0.0`/`-0.0` ties return `-0.0` for `fminnm` and `+0.0` for `fmaxnm`).
  - Documented local divergences from `anthropics/rattle#3` (`8e51fed9a`) in `refinement/arm64/README.md`.
- **Backend bug fix (separate commit for clean cherry-pick to `main`):**
  - Fixed `BinaryOp::Min` and `BinaryOp::Max` for floats in `rattle/compiler/backend/arm64/src/ops.rt` (`fcmp + csel + fcmp + csel` instead of `fminnm`/`fmaxnm`), closing both the `+0/-0` tie divergence and the signaling-NaN divergence.
- **Proofs (`rattle/compiler/backend/arm64/proofs/`):**
  - Removed `SameIfLevel` / `CorrectFloatExtreme` exception; re-proved `min`/`max` (`f32`, `f64`) under exact `CorrectFloat`.
  - Proved all 14 previously missing sequences: `minimum`/`maximum` (`f32`, `f64`, 4 theorems) and `count_ones` (`u8..u64`, `i8..i64`, `u128`, `i128`, 10 theorems).
  - Updated `build/arm64-proof-tools/mutate.py` (+4 new cases, updated `min:strict f64`) and removed the `known:` exception in `extract/run_on_arm.py`.
- **Verification (all 4 checks passed):**
  - `extract.py`: 931 lines, clean.
  - `antt check --no-cache src`: exit 0, 59 modules, 2,874 declarations admitted, 0 rejected, 0 holes (5.76 s).
  - `run_on_arm.py 3000`: 2,341,860 cases of 896 sequences, 0 differences (0 known); 48 4-thread atomic sequences, 0 differences.
  - `mutate.py`: 37/37 refused; `--control`: 36/36 admitted.

## Next

- **Step 2:** Establish Stage 2 proof workflow by proving `access` from `rattle/compiler/backend/arm64/src/buf/promote.rt` against `RattleArm64.Decode.decode` and measuring time/lines.
- **Step 3:** Stage 2 components (`buf.rt`, memory loops, `emit.rt`, optimizers, vectors).
- **Step 4:** Stage 3 (Linux runtime/ELF, macOS runtime/Mach-O).
