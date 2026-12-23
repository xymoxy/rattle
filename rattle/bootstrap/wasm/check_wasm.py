#!/usr/bin/env python3
"""Build and run wasm64 tests under Node v22.

Modes:
  (default)        Run the small core-only Stage 1 spike suite.
  --std-suite      Run real-stdlib tests (vec_test, string_fmt, dyn_box, u128_test, panic_test)
                   comparing (exit_code, stdout) against native arm64-macos.
  --native-suite   Run single-threaded, no-net/no-file check_native tests (smoke, features,
                   registers, remainder, extremes, casts, trait_objects) comparing against arm64-macos.
"""
from pathlib import Path
import argparse
import subprocess as sp
import tempfile
import sys

from run_suite import host_command

HERE = Path(__file__).resolve().parent
TESTS = HERE / "tests"
STD_TESTS = TESTS / "std"
NATIVE_TESTS = HERE.parent / "macos" / "tests"
LIB = HERE.parents[1] / "library"
RUNNER = HERE / "run_wasm.mjs"

REAL_CRATES = {
    "core": "",
    "os": ",core",
    "global": ",core",
    "access": ",core,os",
    "alloc": ",core,global",
    "heap": ",core,os,access,alloc",
    "std": ",core,os,access,heap,global,alloc",
}

SPIKE_CASES = [
    ("exit42", 42),
    ("arith_cf", 99),
    ("calls_rec", 175),
    ("structs_arr", 75),
    ("floats", 83),
]

STD_CASES = ["vec_test", "string_fmt", "dyn_box", "u128_test", "panic_test"]


def private_io_test(source: Path) -> str:
    data = source.read_text().replace("struct Big {", "#[derive(Drop)]\nstruct Big {")
    marker = "let path: [u8; 27] = ["
    start = data.index(marker) + len(marker)
    end = data.index("];", start)
    name = b"rattle_codegen_scratch.tmp\0"
    assert len(name) == 27
    return data[:start] + ", ".join(map(str, name)) + data[end:]


def run_spike_case(compiler: Path, tmp: Path, name: str, expected: int, flags: list[str]) -> bool:
    src = TESTS / f"{name}.rt"
    core = TESTS / "core.rt"
    out = tmp / f"{name}.wasm"
    cmd = [
        str(compiler), "build", "--unproved", "--target", "wasm64",
        "--library-crates", "core", *flags,
        "--crate-name", name, "--output", str(out),
        f"core={core}", f"{name}={src},core",
    ]
    res = sp.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(f"[FAIL BUILD] {name} ({' '.join(flags)}):\n{res.stderr.strip()}")
        return False
    run = sp.run([*host_command(), str(RUNNER), str(out)], capture_output=True, text=True)
    if run.returncode != expected:
        print(f"[FAIL RUN]   {name} ({' '.join(flags)}): got rc={run.returncode}, expected={expected}")
        return False
    print(f"[PASS]       {name} ({' '.join(flags)}) -> exit {run.returncode} ({out.stat().st_size} bytes)")
    return True


def run_pair(
    compiler: Path, folder: Path, name: str, lib_crates: str, inputs: list[str], flags: list[str]
) -> bool:
    arm_out = folder / f"{name}_arm"
    wasm_out = folder / f"{name}.wasm"
    ra = sp.run(
        [str(compiler), "build", "--unproved", "--target", "arm64-macos", *flags,
         "--library-crates", lib_crates, "--crate-name", "app", "--output", str(arm_out), *inputs],
        cwd=folder, capture_output=True, text=True,
    )
    if ra.returncode != 0:
        print(f"[ARM FAIL]   {name:14s} ({' '.join(flags)}): {ra.stderr.strip()[-120:]}")
        return False
    run_a = sp.run([str(arm_out)], cwd=folder, capture_output=True, timeout=20)
    rw = sp.run(
        [str(compiler), "build", "--unproved", "--target", "wasm64", *flags,
         "--library-crates", lib_crates, "--crate-name", "app", "--output", str(wasm_out), *inputs],
        cwd=folder, capture_output=True, text=True,
    )
    if rw.returncode != 0:
        err = rw.stderr.strip().splitlines()[-1][:140] if rw.stderr.strip() else ""
        print(f"[WASM BUILD] {name:14s} ({' '.join(flags)}): {err}")
        return False
    run_w = sp.run([*host_command(), str(RUNNER), str(wasm_out)], cwd=folder, capture_output=True, timeout=20)
    ok = (run_a.returncode == run_w.returncode) and (run_a.stdout == run_w.stdout)
    tag = "PASS" if ok else "DIFF"
    print(
        f"[{tag:10s}] {name:14s} ({' '.join(flags):10s}) "
        f"arm=({run_a.returncode},{run_a.stdout!r}) "
        f"wasm=({run_w.returncode},{run_w.stdout!r},{wasm_out.stat().st_size}B)"
    )
    if not ok and run_w.stderr:
        print("             stderr:", run_w.stderr.decode(errors="replace").strip().splitlines()[0][:120])
    return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", nargs="?", default=str(HERE.parents[2] / "build/rattle"))
    parser.add_argument("--o3", action="store_true")
    parser.add_argument("--both", action="store_true")
    parser.add_argument("--std-suite", action="store_true")
    parser.add_argument("--native-suite", action="store_true")
    args = parser.parse_args()
    compiler = Path(args.compiler).resolve()

    if args.both or args.std_suite or args.native_suite:
        flag_sets = [["--baseline"], ["-O3"]]
    elif args.o3:
        flag_sets = [["-O3"]]
    else:
        flag_sets = [["--baseline"]]

    real_inputs = [f"{n}={LIB}/{n}/src/lib.rt{u}" for n, u in REAL_CRATES.items()]
    real_lib_str = ",".join(REAL_CRATES)
    ok = True

    with tempfile.TemporaryDirectory(prefix="rattle-wasm-tests-") as tmp:
        d = Path(tmp)
        if not args.std_suite and not args.native_suite:
            for flags in flag_sets:
                for name, expected in SPIKE_CASES:
                    if not run_spike_case(compiler, d, name, expected, flags):
                        ok = False
        if args.std_suite:
            for flags in flag_sets:
                print(f"=== STD SUITE ({' '.join(flags)}) ===")
                for name in STD_CASES:
                    src = STD_TESTS / f"{name}.rt"
                    if not run_pair(compiler, d, name, real_lib_str, [*real_inputs, f"app={src},core,os,std"], flags):
                        ok = False
        if args.native_suite:
            for flags in flag_sets:
                print(f"=== NATIVE SUITE ({' '.join(flags)}) ===")
                for suite in ("smoke", "features", "registers"):
                    lib = NATIVE_TESTS / ("features" if suite == "registers" else suite)
                    main_rt = lib / "app/src/main.rt"
                    if suite == "features":
                        main_rt = d / "features_main.rt"
                        main_rt.write_text(private_io_test(lib / "app/src/main.rt"))
                    if suite == "registers":
                        main_rt = NATIVE_TESTS / "registers/main.rt"
                    core = lib / "core/src/lib.rt"
                    if suite != "smoke":
                        text = core.read_text().replace(
                            "spawn_thread(entry: fn(*mut u8), arg: *mut u8, stack: usize)",
                            "spawn_thread<T>(entry: unsafe fn(*mut T), arg: *mut T, stack: u64)",
                        )
                        core = d / f"{suite}_core.rt"
                        core.write_text('#[lang = "prelude"] pub mod prelude { pub use crate::Drop; }\n' + text)
                    if not run_pair(compiler, d, suite, "core,std", [f"core={core}", f"std={lib}/std/src/lib.rt,core", f"app={main_rt},core,std"], flags):
                        ok = False
                if not run_pair(compiler, d, "remainder", real_lib_str, [*real_inputs, f"app={NATIVE_TESTS}/remainder/src/main.rt,core,os,std"], flags):
                    ok = False
                if not run_pair(compiler, d, "extremes", "core,std", [f"core={LIB}/core/src/lib.rt", f"std={NATIVE_TESTS}/extremes/std/src/lib.rt,core", f"app={NATIVE_TESTS}/extremes/app/src/main.rt,core,std"], flags):
                    ok = False
                if not run_pair(compiler, d, "casts_rt", real_lib_str, [*real_inputs, f"app={NATIVE_TESTS}/casts/src/main.rt,core,os,std"], flags):
                    ok = False
                if not run_pair(compiler, d, "trait_objects", real_lib_str, [*real_inputs, f"app={NATIVE_TESTS}/trait_objects/src/main.rt,core,os,std"], flags):
                    ok = False
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
