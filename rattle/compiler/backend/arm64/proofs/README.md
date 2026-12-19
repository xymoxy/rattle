# Proofs about the ARM64 backend's integer operations

An experiment. For 264 pairs of an operation and a type, it proves that the machine words that `emit_binary_scalar` (`../src/ops.rt`) gives are right: on the AArch64 model in `../../refinement/arm64`, every run from the first word reaches the end of the words, touches no memory, changes only scratch registers and flags, and leaves in X0 the value that `RattleLanguage.Operators.int_binary` gives. `Correct` in `src/Spec.antt` is the exact statement.

The types are `u8` to `u64` and `i8` to `i64`. The operations are addition, subtraction, multiplication, division, remainder, shifts and rotations, minimum, maximum, the bitwise ones and the comparisons, in each mode that the language defines.

The same holds, with `Computes` in `src/Results.antt` as the statement, for 271 more: the operations with one operand except `count_ones`, the operations on `bool`, and the casts between integers of up to 64 bits and from `bool`. `src/TwoResults.antt` has lemmas for the operations with two results, whose words aren't proved yet.

## What this does not say

- Nothing about the rest of the backend: 128-bit integers, floats, operations with two results, counting ones, atomics, memory, calls, control flow, the runtime, and the Mach-O and ELF writers.
- Nothing about `ops.rt` itself. `extract/extract.py` runs the emitter on every operation and type and proves the words that come out. That the compiler gives the same words inside a program is not proved.
- The model is taken from anthropics/rattle#3 (Eugene Bokhan, commit `8e51fed9a`), which is an unmerged draft. That a processor behaves as the model says is tested, not proved.
- The backend's float remainder is wrong: it computes `a - trunc(a / b) * b` with rounding, so `1e17 % 3.0` gives 0 where the language's `rem` gives 1. It is not fixed here.
- `div:saturating` is left out because the backend's code for it is wrong: it wraps at `MIN / -1`. The front end never asks for it, since `saturating_div` is written in the library.

## Checking

```
antt check --no-cache src
python3 extract/extract.py RATTLE_DIR RATTLE_BINARY    # writes the proofs again from the emitter
```

`extract/run_on_arm.py` runs the same words on a real processor against the language's rules.
