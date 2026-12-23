# Rattle in WebAssembly

An experiment: `rattle build --target wasm64` writes a WebAssembly module, with no other tool or linker. The backend is in `rattle/compiler/backend/wasm`, and starts from the same MIR as the ARM64 one. It has no proofs, so it needs `--unproved`.

## Running a program

Build the compiler first, as `rattle/bootstrap/macos` does. These need [Deno](https://deno.com) 2, or Node for a program without threads.

```sh
python3 rattle/bootstrap/wasm/check_wasm.py --both    # a few small programs
python3 rattle/bootstrap/wasm/run_suite.py -j 4       # Rattle's own `program_test`s
deno run -A rattle/bootstrap/wasm/run_wasm.mjs app.wasm
```

## How it works

- **Memory** is 64-bit (memory64), as Rattle takes addresses to be 64 bits wide. The browser has to have memory64.
- **System calls** are Linux's, in `linux.mjs`, over a file system in memory. It touches no file of the host, so it is the same in a browser.
- **Threads** take turns on one thread, through JSPI. A program with threads runs, but not on several cores.
- **Deep recursion** goes on on a new stack when the estimated depth nears a browser's limit (`deep.rt`). The estimate isn't a guarantee.

## What the suite says

With `-O3`, 866 of the 907 tests pass, both in Deno and in Chrome 159 (2026-12-23). A test passes if its exit status and its output are exactly what upstream expects. The other 41:

| Tests | Why |
|---|---|
| 26 | They link C or Rust code of their own (24 in `ffi`, 2 of `programs/assuming`) |
| 9 | They need sockets, so they are skipped |
| 1 | It needs signals, so it is skipped |
| 2 | `config/tables_fit` and `tables_overflow`: the backend refuses a program with that many types behind `dyn`s |
| 2 | `config/large_code`: over V8's limit of 1 GiB for a module |
| 1 | `dialect/tree_model`: takes longer than the runner's 20 seconds to compile when other tests run beside it |

The runner for Chrome isn't in this folder yet; `run_suite.py` uses Deno.

## What is missing

- Linking C code.
- Sockets and signals.
- Threads on several cores.
- wasm32.
- Any proof about the backend.
