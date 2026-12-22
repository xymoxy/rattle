#!/usr/bin/env python3
"""Build and run wasm64 spike tests under Node v22."""
from pathlib import Path
import argparse
import subprocess as sp
import tempfile
import sys

HERE = Path(__file__).resolve().parent
TESTS = HERE / "tests"
RUNNER = HERE / "run_wasm.mjs"

CASES = [
    ("exit42", 42),
    ("arith_cf", 99),
    ("calls_rec", 175),
    ("structs_arr", 75),
    ("floats", 83),
]


def run_case(compiler: Path, tmp: Path, name: str, expected: int, flags: list[str]) -> bool:
    src = TESTS / f"{name}.rt"
    core = TESTS / "core.rt"
    out = tmp / f"{name}.wasm"
    cmd = [
        str(compiler),
        "build",
        "--unproved",
        "--target",
        "wasm64",
        "--library-crates",
        "core",
        *flags,
        "--crate-name",
        name,
        "--output",
        str(out),
        f"core={core}",
        f"{name}={src},core",
    ]
    res = sp.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(f"[FAIL BUILD] {name} ({' '.join(flags)}):\n{res.stderr.strip()}")
        return False
    run = sp.run(["node", str(RUNNER), str(out)], capture_output=True, text=True)
    if run.returncode != expected:
        print(
            f"[FAIL RUN]   {name} ({' '.join(flags)}): got rc={run.returncode}, expected={expected}\n"
            f"  stderr: {run.stderr.strip()}"
        )
        return False
    print(f"[PASS]       {name} ({' '.join(flags)}) -> exit {run.returncode} ({out.stat().st_size} bytes)")
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("compiler", nargs="?", default=str(HERE.parents[2] / "build/rattle"))
    parser.add_argument("--o3", action="store_true")
    parser.add_argument("--both", action="store_true")
    args = parser.parse_args()
    compiler = Path(args.compiler).resolve()

    flag_sets = []
    if args.both:
        flag_sets = [["--baseline"], ["-O3"]]
    elif args.o3:
        flag_sets = [["-O3"]]
    else:
        flag_sets = [["--baseline"]]

    ok = True
    with tempfile.TemporaryDirectory(prefix="rattle-wasm-tests-") as tmp:
        tmp_path = Path(tmp)
        for flags in flag_sets:
            for name, expected in CASES:
                if not run_case(compiler, tmp_path, name, expected, flags):
                    ok = False
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
