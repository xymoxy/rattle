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

### Step 3.0 & 3.1: Shared Stage 2 library (`Arm64Stage2`) & verbatim `arm64.rt` encoders (DONE)
- **Backend UB cast fixes (separate cherry-pickable commit `ee9773158`):**
  - Proving `arm64.rt::mask_signed` uncovered real Rattle-semantics UB: `(v as u32)` requires `0 <= v < 2^32` in Rattle (`as` is exact, not truncating), failing on negative offsets/branches. Audited `arm64.rt` and `buf.rt` and replaced out-of-range casts with `cast_unsigned()` / `unsigned_abs()` (`arm64.rt:151`, `buf.rt:365,412,433,474,479`).
- **Shared logic library (`stage2/shared/src/`, 59 decls admitted in 13.2 s):**
  - `Bits.antt`: disjoint bit-packing helpers built on `native.Bits`.
  - `Decode.antt`: 34 parametric `RattleArm64.Decode.decode` lemmas covering move-wide, add/sub imm & reg & sp-ext, mul/madd, bitfields, cset/csel, ldr/str uoff, ldur/stur, branches, adr, br/blr/ret/nop.
  - `Exec.antt`: general deterministic `RattleArm64` execution (`Reaches`, `not_stxr`, `step_instr`, `Execs`, `exec_nil`, `exec_one`, `exec_seq`, `exec_conseq`).
- **Verbatim `arm64.rt` encoders (`stage2/encoders/`, 47 functions/methods proved):**
  - Extracted verbatim from `rattle/compiler/backend/arm64/src/arm64.rt`: `Width::{bits,bytes,from_bytes}`, `Cond::{code,invert}`, `rd_rn`, `rd_rn_rm`, `rd_rn_imm12`, `mask_signed`, `movz`, `movk`, `movn`, `add_imm`, `add_imm12`, `sub_imm`, `sub_imm12`, `adds_imm`, `subs_imm`, `cmp_imm`, `cmn_imm`, `mov_reg`, `mov_sp`, `add_reg`, `add_sp_reg`, `sub_sp_reg`, `sub_reg`, `subs_reg`, `cmp_reg`, `ubfm64`, `sbfm64`, `uxt`, `sxt`, `mul`, `cset`, `csel`, `ldr_uoff`, `str_uoff`, `ldur`, `stur`, `adr`, `b_rel`, `bl_rel`, `b_cond`, `cbz`, `cbnz`, `br`, `blr`.
  - Verified (`prove_stage2.py all`): `arm64_encoders` theorem PROVED in 1.6 s, typing PASSED in 0.4 s, interface + contracts exported for downstream `buf.rt` proofs.

### Step 3.2 & 3.2b: `buf.rt` core emitters, labels & `resolve_labels` (`stage2/buf/`, 20 `CodeBuf` methods) (DONE)
- **Shared execution lemmas (`stage2/shared/src/StepLemmas.antt`, 19 decls admitted):**
  - Added general framing (`Frame`, `frame_refl`, `frame_trans`, `frame_weaken`) and single-instruction execution lemmas (`exec_movz`, `exec_movn_zero`, `exec_movk_above`, `exec_add_sub_imm`, `exec_add_sub_sp_reg`, `exec_add_reg_lsl`, `exec_madd`, `exec_mov_reg`, `exec_ubfm_low`, `exec_ldr_uoff`, `exec_str_uoff`, `exec_ldur`, `exec_stur`) over `Rights`-aware `Execs`.
- **Standard library contracts (`prove_stage2.py`):**
  - Added cached `global.{interface,contracts}` (1.3 s cold) and `alloc.{interface,contracts}` (4.8 s cold) so verbatim `CodeBuf` methods operate directly on `alloc::vec::Vec<u32>`.
- **Verbatim `buf.rt` proofs (`stage2/buf/`, 20 methods proved against `RattleArm64`):**
  - Proved: `new`, `emit`, `byte_len`, `new_label`, `bind`, `b`, `b_cond`, `cbz`, `test`, `cbnz`, `adr_label`, `load_imm`, `add_const`, `sub_const`, `add_index`, `stack_offset`, `forwarded`, `load_at`, `store_at`, and `resolve_labels` (with separate `Invariants.antt` loop invariant covering all 6 `BranchKind` variants: `B`, `BCond`, `Flags`, `Cbz`, `Cbnz`, `Adr`).
  - Strengthened `stage2/encoders` `DecodesBCond` to expose the exact arithmetic encoding word so `BranchKind::Flags(bits)` (`b_cond(Cond::Eq, delta_words) | bits`) proves cleanly.
  - Preconditions surfaced by formal proof: `add_const`/`sub_const` require `rn ≠ X15` when `n >= 2^24`; `add_index` requires `base, index ∉ {X12, X31}`; `store_at` requires `rt ≠ X15` and `base ≠ X15` (since `X15` is address scratch); `resolve_labels` requires distinct patch word indices in bounds (`< 2^18`) and bound label targets `< 2^18` (guaranteeing exact signed ranges for `b_rel`/`b_cond`/`cbz`/`cbnz`/`adr`).
  - Verified (`prove_stage2.py all`): `arm64_access` (1.2 s + 0.4 s), `arm64_encoders` (1.6 s + 0.4 s), `arm64_buf` (1.9 s + 0.4 s) — all PROVED & TYPED, interface + contracts exported.

### Step 3.3: Complete `buf.rt` — relocation helpers, memory loops & `copy_fixed` (ALL 31/31 methods of `buf.rt` DONE!)
- **Loop execution library (`stage2/shared/src/LoopLemmas.antt`, `MemLoops.antt`):**
  - Added general memory-region predicates (`PlainRead`, `PlainWrite`, `in_range`), byte-copy/fill lemmas (`write_le_copy_byte`, `write_le_fill_8`, `write_le_fill_1`), PC-relative branch stepping (`pc_rel_target`, `pc_step_next`), and instruction step helpers (`exec_add_sub_imm_gpr`, `exec_mul`, `exec_sub_reg`, `exec_cmp_imm_step`, `exec_cmp_reg_step`, `exec_cset_step`, `exec_b_step`, `exec_bcond_step`, `exec_cbz_step`, `exec_single_at`).
  - Proved all 4 resolved-window ARM64 execution theorems by structural induction (`nat_ind`) in `MemLoops.antt`:
    1. `exec_memcpy_up_loop` (15 words, 8-byte loop + 1-byte tail, byte-exact `MemcpyPost`, valid for both disjoint AND downward overlap `d < s`).
    2. `exec_memmove_loop` (28 words, overlap test + `exec_memcpy_up_loop` + backward 1-byte loop, byte-exact `MemmovePost` with NO disjointness precondition).
    3. `exec_memset_loop` (`uxt` + `load_imm(0x0101_0101_0101_0101)` + `mul` + 11 loop words, byte-exact `MemsetPost`).
    4. `exec_memcmp_loop` (15 words, exact byte-lexicographical `memcmp_bytes` returning `0` / `1` / `255` = `-1i8` zero-extended, leaving memory untouched).
- **Verbatim `buf.rt` completion (`stage2/buf/`, 31/31 methods — 100% of `buf.rt`!):**
  - Proved all 6 link-time relocation helpers: `load_item_offset`, `load_item_addr`, `branch_to`, `jump_item`, `call_item`, `call_import` (verifying `BASE_REG = X27`, exact `FixupKind::{U32Offset, Branch}`, and `IMPORT_TABLE_ID = 102` slot addressing).
  - Proved all 4 memory-loop emitters: `emit_memcpy_up`, `emit_memmove`, `emit_memset`, `emit_memcmp` (composing buffer append, label binding, branch patching, and `ResolvedWindow` into `MemLoops.antt`).
  - Proved `copy_fixed` (both `size == 0`, `1 ≤ size ≤ 64` unrolled `load_at`/`store_at` loop with stack-store forwarding refutation via `LastStoreOk`, and `size > 64` prelude + `emit_memcpy_up` composition).
  - Preconditions surfaced by formal proof: `copy_fixed` requires `dst, src ∉ {X9, X15}`, `src == X10 → dst != X13` (since `mov_reg(X13, X10)` runs before `dst` address setup), and `(after_label == len(words)) ∨ (frame == 0) ∨ (src != FP)` at entry so the first `load_at` cannot forward a stale store before the copy.
  - Verified (`prove_stage2.py all`): 47 logic libraries (19.9 s cold), `arm64_access` (1.2 s + 0.4 s), `arm64_encoders` (1.6 s + 0.4 s), `arm64_buf` (2.4 s + 0.5 s) — all PROVED, TYPED, and exported as `.interface` + `.contracts`; 0 `postulate`/`sorry`/`admit`/`axiom`/`on_trust`.

### Step 3.4: `emit.rt` frame & values (`stage2/emit_frame`, 12 verbatim functions/methods) (DONE)
- **Backend UB & totality fixes (separate cherry-pickable commits):**
  - `78445d889`: replaced out-of-range `u128 as u64` casts (`emit.rt:215,234,302` — UB for any `u128 >= 2^64`) with `(bits & 0xffff_ffff_ffff_ffffu128) as u64` and `u64 as i64` casts (`emit.rt:33,296`) with `.cast_signed()`.
  - Removed unnecessary `#[partial]` from `CodeBuf::copy_fixed` in `buf.rt` (its `size - done` loop is trivially terminating) and proved totality in `stage2/buf/proofs/Invariants.antt`.
- **`stage2/buf` composability upgrade (`LastNotStore`):**
  - Added `LastNotStore` to `EmitsLoadImm`, `EmitsAddConst`, `EmitsSubConst`, `EmitsAddIndex`, and `EmitsLoadAt` (`inl` branch), and weakened `copy_fixed` requires to `LastNotStore self.old ⊎ (self.old.frame ≡ 0) ⊎ (src ≡ 29 → ⊥)` so `load_word`/`load_128`/`eval_place`/`write_operand_to` compose cleanly without stack-store forwarding interference.
- **Verbatim `emit.rt` frame & value proofs (`stage2/emit_frame/`, 12 functions/methods proved against `RattleArm64`):**
  - Proved: `neg_off`, `align_up`, `FnCtx::{home, resolve_ty, operand_ty, load_word, load_128, store_word, store_128, write_operand_to, eval_place}` (plus `Home` struct).
  - `write_operand_to`: covers `sz == 0`, `Operand::Copy` (via `copy_fixed`), `Operand::Constant` (1/2/4/8-byte single store AND `sz > 8` 8-byte low + zero-pad loop with termination measure `sz - done`), and `Operand::WideConstant` (16-byte split `lo`/`hi` stores), proving byte-exact `WriteOpPost`.
  - `eval_place`: proves exact final type (`place_final_ty`) and exact effective address (`eval_place_addr`) across arbitrary projection chains (`Field` including `MaybeUninit` and `Shape::field`, `Element` for `Array`/`Simd`, `Further`, and `Unaligned`) via continuation loop invariant `loop-proj`.
  - Preconditions surfaced by formal proof: `load_128` requires `lo ≠ X29` (loading `lo` must not clobber the frame pointer before loading `hi`); `eval_place` requires `dst_reg ≠ X29` (the running address register must not clobber the frame pointer before loading index operands).
  - Verified (`prove_stage2.py all`): `arm64_access` (1.3 s + 0.4 s), `arm64_encoders` (1.7 s + 0.4 s), `arm64_buf` (1.9 s + 0.4 s), `arm64_emit_frame` (2.0 s + 0.4 s) — all PROVED, TYPED, and exported as `.interface` + `.contracts`; 0 shortcuts.

### Step 3.5a: `emit.rt` helpers, variants, callees, fn pointers & constants (`stage2/emit_helpers`, 11 verbatim functions/methods) (DONE)
- **Backend UB/overflow fixes (separate cherry-pickable commit `16ce7808c`):**
  - Replaced `movz` with `load_imm` for variant indices (`emit.rt:405,431,439`) and `u64 as i64` with `.cast_signed()` for offsets (`emit.rt:412,994,1006,1029`), fixing 7 real UB/overflow bugs when variant indices exceed 16 bits or offsets exceed `i64::MAX`.
- **Shared loop step helpers (`stage2/shared/src/LoopLemmas.antt`):**
  - Added `exec_sub_at`, `exec_cbnz_step`, `exec_cmp_imm_zero_step`, `exec_csel`, `exec_cmp_reg`, and `exec_cset`.
- **Buffer extension predicate (`BufExtends` in `stage2/emit_helpers/specs/Lib.antt`):**
  - Distinguished `BufExtends` (preserves bound labels `some (some t)`) from `BufAppended` (preserves all labels including unbound `some none`), plus `buf_app_bind_fresh` (binding a freshly allocated label preserves `BufAppended` on the outer buffer).
- **Verbatim `emit.rt` helper proofs (`stage2/emit_helpers/`, 11 functions/methods proved against `RattleArm64`):**
  - Proved: `rt_key`, `neg_off`, `home`, `scalar_ty_of`, `load_word`, `store_word`, `load_generic_table`, `emit_read_variant` (including `tag_sz == 0`, identity tag table, and general tag-dispatch loop with continuation invariant `loop-vi-3` over `BufExtends` and `ResolvedWindow`), `resolve_callee` (all 6 `FunctionRef` arms, strict/lenient generic arg loops, foreign adapters, and indirect descriptor dereference), `eval_function_pointer` (all 6 arms), and `emit_read_constant` (depth-bounded recursive resolution over `InStatic`, `ConstParameter`, and `Forwarded` chains).
  - Verified (`prove_stage2.py all`): `arm64_access` (1.2 s + 0.4 s), `arm64_encoders` (1.6 s + 0.4 s), `arm64_buf` (1.9 s + 0.4 s), `arm64_emit_frame` (2.0 s + 0.4 s), `arm64_emit_helpers` (2.3 s + 0.5 s) — all PROVED, TYPED, and exported as `.interface` + `.contracts`; 0 shortcuts.

### Check of everything above (2026-12-20, from a clean checkout and an empty cache)
- Stage 1: 2,874 declarations admitted, 0 not; regeneration changes nothing; 2,341,860 cases on the processor, 0 differences.
- Stage 2: all 5 crates proved and typed. 11 deliberate errors in `arm64.rt`, `buf.rt` and `emit.rt` were all refused, and 2 unchanged controls admitted.
- The compiler builds itself with the changed backend, in two stages, and its native tests pass.

### 128-bit casts: fixed, and proved but for those to floats
- Float to `i128`/`u128` stopped at 64 bits, and 128 bits to a float rounded more than once. Both are in v0.1.3. Two saturating casts (`i128` to `u64` from 2^63 on, signed to `u128`) were wrong too, but no source program reaches them.
- `emit_cast_128` in `ops.rt` does all of them now (commit `f059c97c3`, which touches only the backend and its tests, so that it can go to `main` by itself). `tests/casts` compares with rustc.
- 116 theorems: 108 between integers, 8 from floats. Open: the 8 casts to floats (see `README.md`).
- Checked after the merge: 3,130 declarations admitted, 0 not; 2,668,984 cases on the processor, 0 differences; 48 deliberate errors refused, 46 controls admitted; stage 2 proved; the compiler builds itself twice and passes its native tests.

### Step 3.5b, first part: `ops.rt` tied to Stage 1 (`stage2/ops`)
- `Arm64Ops` (Stage 1) loads as a logic library of Stage 2. The encoders have a second clause with the exact word (`encoders/specs/Words.antt`, written by `ops/words.py`), and `ops/build.py` writes the table from (operation, type) to the theorem of Stage 1 (`Bridge.antt`).
- Covered: see `README.md`. `specs/Caller.antt` turns the contracts into `Execs` for `emit_assign`.
- Checked: all 6 crates from an empty cache; 20 deliberate errors refused, the unchanged control admitted.
- `prove_stage2.py ops` doesn't build the encoders again if they changed. Use `all` after a change to `ops/words.py`.

### `emit_frame` with the real types
- `ensure_real_crates` builds the interfaces and contracts of `mir`, `layout`, `foreign`, `base` and all below them without Bazel (about 3 minutes, then cached). `real_types/specs/RealTypes.antt` has what the proofs use of them.
- `write_operand_to` is `#[partial]` now, as `Types::layout` is.
- Checked after the merge with `stage2/ops`: all 6 crates from an empty cache, 11 deliberate errors refused, 2 controls admitted.

## Next

1. `ops.rt`, what the rest needs: numeric words for resolved branches (`resolve_labels` gives them only through `decode`), which needs word clauses for `b_rel`, `cbz`, `cbnz` and `b_cond`; and the exact words of `load_imm`. Then shifts, `Min`/`Max`, comparisons, saturation, division, casts, floats, 128 bits, atomics.
2. The rounding lemma for the casts from 128 bits to floats.
3. `emit_helpers` with the real types, as `emit_frame` has them. Open: `resolve_callee`, `eval_function_pointer`, `emit_read_constant` and `emit_read_variant`. The real `Types::declaration`, `arguments_of`, `instantiate` and `method` promise relations to the program (`Declares`, `Learns`, `Agrees`), not lookups, so the theorems have to speak of whatever these calls return. The real `Interner` and `HashMap` compile and prove with no contract of their own.
4. `emit_assign`, with the real types and the contracts of `ops`.
5. `emit_intrinsic`, `measure_body`, `emit_body`, `compile_function`, the optimizers (`copies.rt`, `copies/doubles.rt`, the rest of `promote.rt`), `emit_vector`, then Stage 3.
