# Proofs about the ARM64 backend's scalar operations

An experiment. It proves that the machine words that the backend gives for an operation on integers, floats, `bool` or atomics are right, on the AArch64 model in `../../refinement/arm64`. There are 918 theorems, each for one operation on one type.

For all but the atomics, a theorem says that every run from the first word reaches the end of the words, touches no memory, changes only scratch registers and flags, and leaves the value that the language's semantics (`RattleLanguage.Operators`) give. `Correct` in `src/Spec.antt` and `Computes` in `src/Results.antt` are the exact statements.

| Operations | Theorems |
|---|---|
| On integers of up to 64 bits: arithmetic, shifts, rotations, bits, comparisons, `min` and `max` | 272 |
| With one integer, on `bool`, and casts between integers | 271 |
| With two results: overflowing and widening, also without carries | 40 |
| On 128 bits, with division and saturating products | 83 |
| On `f32` and `f64`, with the remainder | 48 |
| Casts to, from and between floats | 52 |
| Atomic loads, stores, swaps, exchanges and fetches, with and without LSE | 152 |

## Atomics

`Atomically` in `src/Atomic.antt` lets other threads change any memory between two instructions. It says that each instruction makes at most one atomic access, to the operation's own bytes, that the operation writes there at most once, and that the write is the right one for the number that the same step found there.

- It doesn't say that a loop ends. A processor may let a store-exclusive fail any number of times.
- For the loops with exclusive loads and stores, it takes for granted that another thread's write to the same bytes clears the monitor. The architecture promises that, and the model says nothing about other threads.
- It says nothing about the order in which other threads see accesses to different places.

## What this does not say

- Nothing about `count_ones`, or `minimum` and `maximum` on floats: the model has no `cnt` and no `fmin` or `fmax`.
- Nothing about the rest of the backend: memory, calls, control flow, vectors, casts to and from 128 bits, the runtime, and the Mach-O and ELF writers.
- Nothing about `ops.rt` itself. `extract/extract.py` runs the emitter on every operation and type and proves the words that come out. That the compiler gives the same words inside a program is not proved.
- The model is taken from anthropics/rattle#3 (Eugene Bokhan, commit `8e51fed9a`), which is an unmerged draft. That a processor behaves as the model says is tested, not proved.

## `min` and `max` on floats are not quite right

The language gives the first of two equal numbers, and lets a NaN give way to a number. The backend uses `fminnm` and `fmaxnm`, which differ from that twice:

- For zeros with different signs, they may give the other zero. The theorems leave that case out, and say so (`SameIfLevel`).
- For a number and a *signaling* NaN, a processor gives a NaN. The model gives the number, so here the theorems hold for the model and not for a processor.

`f32::min` and its like in the library are written with comparisons, so they don't use these instructions and give the right results.

## Checking

```
antt check --no-cache src
python3 extract/extract.py RATTLE_DIR RATTLE_BINARY    # writes the proofs again from the emitter
```

Look at the exit status, and at the line that counts the modules with errors: a module that stops early isn't counted as rejected.

`extract/run_on_arm.py` runs the same words on a real processor, with several threads for the atomics, and compares the results with the language's rules. It runs what has no proof too. On an Apple M-series processor, 2,341,860 cases show no difference but the two above.
