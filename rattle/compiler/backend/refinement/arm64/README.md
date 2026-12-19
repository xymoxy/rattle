# User-space AArch64 model

This library defines a user-space ARMv8-A (A64) processor model for `apple_arm64`:

- `Words.antt`: fixed-width integer arithmetic, shifts, bitfields, bitmask immediates, widening multiplies, divides, condition flags, and little-endian byte packing.
- `Simd.antt`: 128-bit `V0..V31` vector lanes, scalar IEEE-754 `f32`/`f64` operations via `RattleIeee`, and NEON 128-bit integer, bitwise, shift, compare, permute, and floating-point operations.
- `Syntax.antt` and `Decode.antt`: typed A64 AST with 32-bit instruction decoding and encoding. `svc #imm16` is explicitly rejected so Darwin user-space code cannot issue raw kernel syscalls.
- `Step.antt` and `Processor.antt`: single-thread execution enforcing `X31` (`XZR` vs `SP`), 32-bit `W` upper-half zeroing, 16-byte `SP` base alignment, 4-byte `PC` alignment, and `RattleFunction.Processor` rights (`plain` and `atomic`).
- `Memory.antt` (added in Checkpoint 1B): multi-threaded weak-memory state with out-of-order plain stores, exclusive monitors, acquire/release, LL/SC, LSE atomics, and `dmb ish` proved sound against `RattleMachine.{History,World}`.

Assumptions:

- Little-endian 64-bit user-space execution (`EL0`), default IEEE-754 rounding (round-to-nearest-even, no trapping FP exceptions), and `TPIDRRO_EL0` read-only thread pointer supplied by Darwin.
- Unaligned `SP` used as a load/store base faults and is rejected by `MayRun`.
- Raw supervisor calls (`svc`) are rejected by `decode` and `MayRun`; OS services enter through `dyld`-bound `libSystem.B.dylib` trampolines modeled in `RattleDarwinProcess`.

## Local changes from anthropics/rattle#3 (`8e51fed9a`)

- Added scalar `fmin` and `fmax` (`FpBinOp`, `Decode`, `Simd`, `Step`, `tests`) with IEEE-754 / ARMv8-A signed-zero and NaN semantics.
- Added NEON `cnt` (`vec_cnt`, 8B and 16B) and `addv` (`vec_addv`, 8B/16B/4H/8H/4S) to `Syntax`, `Decode`, `Simd`, `Step`, and `tests`.
- Fixed `fp_minnm` and `fp_maxnm` in `Simd.antt` to match the ARMv8-A manual: signaling NaNs return a quiet NaN (instead of the other operand), and ties between `+0.0` and `-0.0` return `-0.0` for `fminnm` and `+0.0` for `fmaxnm`.
- Defined `apple_arm64` locally in `Memory.antt` (and imported it in `tests/`) so `RattleArm64` and `RattleArm64Tests` check cleanly without modifying `RattleLanguage.Target`.
