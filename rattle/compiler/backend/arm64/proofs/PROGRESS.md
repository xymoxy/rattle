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

### Step 2: Establish Stage 2 method (`promote.rt::access`) (DONE)
- **Model compatibility (`rattle/compiler/backend/refinement/arm64/`):**
  - Defined `apple_arm64` locally in `src/Memory.antt` (avoiding edits to `RattleLanguage.Target`) and updated `tests/src/{Lib.antt,Litmus.antt}` so `RattleArm64` compiles cleanly inside `rattle logic` alongside the 45 standard libraries.
- **Stage 2 runner (`rattle/compiler/backend/arm64/proofs/stage2/prove_stage2.py`, 289 lines):**
  - Builds and caches `checked_arm64_logic` (46 libraries, 4.6 s cold) and `core.{interface,contracts}` (4.2 s + 29.5 s cold) natively on macOS via `rattle logic`, `rattle interface`, `rattle contracts`, `rattle theorem`, and `rattle typing` — no Bazel needed.
  - Extracts `access` verbatim from `rattle/compiler/backend/arm64/src/buf/promote.rt` and proves it directly for arbitrary `word: u32` and `frame: usize` against `RattleArm64.Decode.decode` and `RattleArm64.Step.addr_of_mode`.
- **Proof (`stage2/access/specs/Lib.antt` 35 lines + `stage2/access/proofs/Lib.antt` 197 lines = 232 lines of AnTT for 25 lines of `.rt`):**
  - Proves `access-returns-goal` (0 holes, 0 axioms): whenever `access(word, frame)` returns `Some((depth, is_load, width))`, `width < 4`, `Decode.decode word` produces `some (load_store (decode_atomic_size width) (cond is_load load_u store_m) mode rn (word % 32))`, and for every register file with `sp = fp - frame (mod 2^64)`, `Step.addr_of_mode` computes `(fp - depth (mod 2^64), none)`.
- **Measured verification & mutation check:**
  - Cold-work `prove_stage2.py access`: theorem PROVED in 22.3 s, typing PASSED in 0.4 s.
  - Warm cached `prove_stage2.py access`: theorem PROVED in 1.4 s, typing PASSED in 0.4 s.
  - Mutation check (changing `0x3fA0_0c00` to `0x3f20_0c00` so signed loads would slip through): refused with type error (exit 1).
  - Stage 1 regression check (`antt check --no-cache src`): 59 modules, 2,874 declarations admitted, 0 rejected (5.80 s).
- **Updated Stage 2 effort observation:**
  - Infrastructure setup + first verbatim `.rt` proof took ~25 min total wall-clock and ~9× proof-to-source ratio for raw bit-slicing into `Decode.decode`. With shared `DecodeLemmas` for `arm64.rt` encoders and cached `alloc` contracts, emitter functions in `buf.rt`/`emit.rt` should stay fast (seconds per theorem).

## Next

- **Step 3:** Stage 2 components bottom-up (`arm64.rt` encoders & decode lemmas, `buf.rt`, memory loops, `emit.rt`, optimizers, vectors).
- **Step 4:** Stage 3 (Linux runtime/ELF, macOS runtime/Mach-O).
