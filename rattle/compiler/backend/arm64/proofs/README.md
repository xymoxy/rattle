# Proofs about the ARM64 backend's scalar operations

An experiment. It proves that the machine words that the backend gives for an operation on integers, floats, `bool` or atomics are right, on the AArch64 model in `../../refinement/arm64`. There are 1,048 theorems, each for one operation on one type.

For all but the atomics, a theorem says that every run from the first word reaches the end of the words, touches no memory, changes only scratch registers and flags, and leaves the value that the language's semantics (`RattleLanguage.Operators`) give. `Correct` in `src/Spec.antt` and `Computes` in `src/Results.antt` are the exact statements.

| Operations | Theorems |
|---|---|
| On integers of up to 64 bits: arithmetic, shifts, rotations, bits, comparisons, `min` and `max` | 272 |
| With one integer (including `count_ones`), on `bool`, and casts between integers | 279 |
| With two results: overflowing and widening, also without carries | 40 |
| On 128 bits, with division, `count_ones` and saturating products | 85 |
| On `f32` and `f64`, with `min`/`max`, `minimum`/`maximum` and the remainder | 52 |
| Casts to, from and between floats | 52 |
| Casts with a 128-bit integer on either side, but for those to floats | 116 |
| Atomic loads, stores, swaps, exchanges and fetches, with and without LSE | 152 |

## State of this branch

Work in progress, paused on 2026-12-20 and shared as it is.

- It isn't merged with `main`, which has changed since then, also in `ops.rt`.
- **Don't build a compiler from it.** Here `min` and `max` on floats compare the operands first and test for a NaN after that. The words are right by themselves, as the theorems say, but `keep_doubles` then drops the moves that the second test needs. `main` has the other order (`25449b748`), and those theorems have to be proved again for it. This is also an example of what the proofs don't cover: they are about what the emitter gives, and an optimizer runs after it.
- Most of it was written with LLMs. The checker accepts it, but nobody outside has reviewed yet whether the statements say what they should. That's where a reader can help most.

`PROGRESS.md` has the details and what comes next.

## Atomics

`Atomically` in `src/Atomic.antt` lets other threads change any memory between two instructions. It says that each instruction makes at most one atomic access, to the operation's own bytes, that the operation writes there at most once, and that the write is the right one for the number that the same step found there.

- It doesn't say that a loop ends. A processor may let a store-exclusive fail any number of times.
- For the loops with exclusive loads and stores, it takes for granted that another thread's write to the same bytes clears the monitor. The architecture promises that, and the model says nothing about other threads.
- It says nothing about the order in which other threads see accesses to different places.

## Stage 2 (direct `.rt` source proofs)

`stage2/` proves real `.rt` backend source code directly against `RattleArm64` using `rattle theorem` and `rattle typing` (without extracting concrete instruction lists). Currently proved:
- `stage2/access`: `promote.rt::access` (arbitrary `word: u32` and `frame: usize` decoded via `RattleArm64.Decode.decode` and addressed via `RattleArm64.Step.addr_of_mode`).
- `stage2/encoders`: 47 verbatim encoders and helpers from `arm64.rt` (`Width`, `Cond`, `mask_signed`, `movz`/`movk`/`movn`, `add`/`sub`/`cmp`, `ubfm64`/`sbfm64`/`uxt`/`sxt`, `mul`, `cset`/`csel`, `ldr`/`str`/`ldur`/`stur`, `adr`, `b`/`bl`/`b_cond`/`cbz`/`cbnz`/`br`/`blr`).
- `stage2/buf`: all 31/31 verbatim `CodeBuf` methods on `alloc::vec::Vec<u32>` from `buf.rt` (100% of `buf.rt`: `new`, `emit`, `byte_len`, labels/branches, `load_imm`, `add_const`, `sub_const`, `add_index`, `stack_offset`, `forwarded`, `load_at`, `store_at`, `resolve_labels`, relocation helpers `load_item_offset`/`load_item_addr`/`branch_to`/`jump_item`/`call_item`/`call_import`, memory loops `emit_memcpy_up`/`emit_memmove`/`emit_memset`/`emit_memcmp`, and total `copy_fixed`).
- `stage2/emit_frame`: 12 verbatim frame & value functions/methods from `emit.rt` (`neg_off`, `align_up`, `FnCtx::{home, resolve_ty, operand_ty, load_word, load_128, store_word, store_128, write_operand_to, eval_place}`), proving byte-exact constant/wide/copy writes and projection-chain address evaluation against `RattleArm64`.
- `stage2/emit_helpers`: 11 verbatim helper/dispatch functions/methods from `emit.rt` (`rt_key`, `neg_off`, `home`, `scalar_ty_of`, `load_word`, `store_word`, `load_generic_table`, `emit_read_variant`, `resolve_callee`, `eval_function_pointer`, `emit_read_constant`), proving variant tag dispatch, callee/fn-pointer resolution, and recursive constant emission against `RattleArm64`.
- `stage2/ops`: part of `ops.rt`. `mask_int`, `extend_int`, the limits of the types, and of `emit_unary_int` and `emit_binary_int` the arms `Neg`, `Not`, `SwapBytes`, `ReverseBits`, strict and wrapping `Add`, `Sub` and `Mul`, and `BitAnd`, `BitOr`, `BitXor` and `BitNand`, for integers of up to 64 bits. The contract says that the function appends words for which the theorem of Stage 1 holds. The other arms aren't covered, and the contract asks callers to stay out of them (`handled_unary`, `handled_binary`).

`emit_frame` uses the real crates `mir`, `layout`, `foreign` and `base`, and the real `FnCtx`. It takes their contracts as given: upstream proves the crates of the library when it builds them, and those of the compiler only in `//compiler:proved`, a test that runs by hand. `write_operand_to` and `eval_place` call `Types::layout`, which needn't end, so their theorems say what follows if they end with `Ok`, and nothing of an `Err`.

`emit_helpers` takes the bodies as they are in `emit.rt`, but not the types around them. `prove_stage2.py` writes small stand-ins for `Types`, `Environment`, `Shape`, `Interner`, the lists of MIR and `FnCtx`, with contracts of their own. So these proofs say that the bodies are right if the real types behave like the stand-ins, and nothing shows that yet.

Run with `python3 stage2/prove_stage2.py all`.

## What this does not say

- Nothing yet about the unproved parts of the backend: the rest of `emit.rt` (assignments, calls, control flow, vectors), the rest of the optimizers, the runtime, and the Mach-O and ELF writers.
- Nothing about `ops.rt` itself (Stage 1 proves the concrete words `extract/extract.py` gets from running the emitter; Stage 2 will connect `emit_assign` to them).
- The model is taken from anthropics/rattle#3 (Eugene Bokhan, commit `8e51fed9a`), which is an unmerged draft, with local additions (`fmin`, `fmax`, `cnt`, `addv`) and ARMv8-A fixes (`fp_minnm`, `fp_maxnm`). That a processor behaves as the model says is tested, not proved.
- `shl:saturating` and `shr:saturating` (2 lines of `extract.py --words`) and unsigned `abs` (15 lines) have no semantics in the language, so they have no theorems; `run_on_arm.py` runs all 984 others, and 48 atomic ones with several threads.
- The 8 casts from `i128` and `u128` to `f32` and `f64` have no theorem. They run right on a processor, also for numbers halfway between two floats. What is missing is a lemma: that rounding the top 64 bits, with a one at the bottom for the rest, gives what rounding all 128 bits gives.

## Checking

```
antt check --no-cache src
python3 extract/extract.py RATTLE_DIR RATTLE_BINARY    # writes the proofs again from the emitter
```

Look at the exit status, and at the line that counts the modules with errors: a module that stops early isn't counted as rejected.

`extract/run_on_arm.py` runs the same words on a real processor, with several threads for the atomics, and compares the results with the language's rules. On an Apple M-series processor, 2,668,984 cases show 0 differences.
