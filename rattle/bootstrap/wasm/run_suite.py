#!/usr/bin/env python3
"""Run Rattle's own test suite (`rattle/tests/**/BUILD.bazel` `program_test`s) on WASM64.

Usage:
  python3 rattle/bootstrap/wasm/run_suite.py [--opt -O3|--baseline] [--limit N] [--filter SUBSTR] [--json OUT]
"""
from __future__ import annotations

import argparse
import ast
import json
import pathlib
import re
import subprocess
import tempfile
from collections import Counter

PANICKED = 132
OVERFLOWED = 133

ROOT = pathlib.Path(__file__).resolve().parents[3]
TESTS_DIR = ROOT / "rattle" / "tests"
LIB_DIR = ROOT / "rattle" / "library"
RATTLE = ROOT / "build" / "rattle"
RUN_WASM = ROOT / "rattle" / "bootstrap" / "wasm" / "run_wasm.mjs"


def find_matching_paren(text: str, pos: int) -> int:
    depth = 0
    in_str = None
    esc = False
    for i in range(pos, len(text)):
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == in_str:
                in_str = None
            continue
        if ch in ('"', "'"):
            in_str = ch
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i
    return -1


def parse_program_tests(build_file: pathlib.Path) -> list[dict]:
    text = build_file.read_text(errors="replace")
    # Strip line comments
    clean = "\n".join(line.split("#", 1)[0] if "#" in line and '"' not in line.split("#", 1)[0] else line for line in text.splitlines())
    out = []
    pos = 0
    while True:
        m = re.search(r"\bprogram_test\s*\(", clean[pos:])
        if not m:
            break
        p0 = pos + m.end() - 1
        p1 = find_matching_paren(clean, p0)
        if p1 < 0:
            break
        body = clean[p0 + 1 : p1]
        pos = p1 + 1
        # Parse top-level keyword args via Python ast by wrapping in a call
        try:
            call_ast = ast.parse(f"f({body})", mode="eval").body
        except SyntaxError:
            out.append({"build": build_file, "name": "<parse_error>", "skip_reason": "BUILD.bazel parse error"})
            continue
        kw = {}
        for k in call_ast.keywords:
            if k.arg is None:
                continue
            try:
                kw[k.arg] = ast.literal_eval(k.value)
            except Exception:
                if isinstance(k.value, ast.Name) and k.value.id == "PANICKED":
                    kw[k.arg] = PANICKED
                elif isinstance(k.value, ast.Name) and k.value.id == "OVERFLOWED":
                    kw[k.arg] = OVERFLOWED
                else:
                    kw[k.arg] = f"<expr:{ast.dump(k.value)[:30]}>"
        kw["build"] = build_file
        out.append(kw)
    return out


def classify_skip(t: dict) -> str | None:
    if t.get("skip_reason"):
        return t["skip_reason"]
    if t.get("signal"):
        return "N/A: POSIX signal delivery"
    if t.get("loopback"):
        return "N/A: loopback TCP/UDP socket"
    deps = t.get("deps") or []
    if isinstance(deps, list):
        non_std = [d for d in deps if d not in ("//library/std", "//library/core", "//library/os", "//library/alloc", "//library/heap", "//library/global", "//library/access")]
        if non_std:
            return f"external deps: {','.join(non_std[:2])}"
    root = t.get("root")
    if not isinstance(root, str):
        srcs = t.get("srcs") or []
        if isinstance(srcs, list) and len(srcs) == 1 and isinstance(srcs[0], str):
            root = srcs[0]
        else:
            return "no single root .rt"
    t["_root_path"] = t["build"].parent / root
    if not t["_root_path"].exists():
        return f"missing root: {root}"
    if t.get("input") or t.get("arguments") or t.get("variables"):
        return "N/A: runner needs stdin/args/env wiring"
    return None


def compile_wasm(crate_name: str, root_rt: pathlib.Path, out_wasm: pathlib.Path, opt_flag: str) -> tuple[bool, str]:
    L = LIB_DIR
    cmd = [
        str(RATTLE), "build", "--unproved", "--target", "wasm64", opt_flag,
        "--crate-name", crate_name, "--output", str(out_wasm),
        "--library-crates", "core,os,access,heap,global,alloc,std",
        f"core={L}/core/src/lib.rt",
        f"os={L}/os/src/lib.rt,core",
        f"global={L}/global/src/lib.rt,core",
        f"access={L}/access/src/lib.rt,core,os",
        f"alloc={L}/alloc/src/lib.rt,core,global",
        f"heap={L}/heap/src/lib.rt,core,os,access,alloc",
        f"std={L}/std/src/lib.rt,core,os,access,heap,global,alloc",
        f"{crate_name}={root_rt},core,os,std",
    ]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return False, "compile timeout"
    if r.returncode != 0:
        first_err = next((l.strip() for l in (r.stderr + r.stdout).splitlines() if l.strip().startswith("error")), "compile failed")
        return False, first_err[:120]
    return True, ""


def run_wasm(wasm_path: pathlib.Path) -> tuple[int, bytes, bytes]:
    try:
        r = subprocess.run(["node", str(RUN_WASM), str(wasm_path)], capture_output=True, timeout=10)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        return -9, b"", b"runtime timeout"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--opt", default="-O3", choices=["-O3", "--baseline"])
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--filter", default="")
    ap.add_argument("--json", default="")
    args = ap.parse_args()

    tests = []
    for bf in sorted(TESTS_DIR.rglob("BUILD.bazel")):
        tests.extend(parse_program_tests(bf))
    if args.filter:
        tests = [t for t in tests if args.filter in str(t["build"]) or args.filter in str(t.get("name", ""))]
    if args.limit > 0:
        tests = tests[: args.limit]

    counts = Counter()
    fail_reasons = Counter()
    skip_reasons = Counter()
    details = []

    with tempfile.TemporaryDirectory(prefix="rattle_suite_") as td:
        td_path = pathlib.Path(td)
        for t in tests:
            rel = str(t["build"].parent.relative_to(TESTS_DIR))
            name = str(t.get("name", "?"))
            label = f"{rel}:{name}"
            sk = classify_skip(t)
            if sk:
                counts["SKIP"] += 1
                skip_reasons[sk.split(":")[0] if sk.startswith("N/A") else sk[:40]] += 1
                details.append({"test": label, "status": "SKIP", "reason": sk})
                continue

            out_wasm = td_path / f"{rel.replace('/', '_')}_{name}.wasm"
            ok, err = compile_wasm(name, t["_root_path"], out_wasm, args.opt)
            if not ok:
                counts["COMPILE_ERR"] += 1
                fail_reasons[f"compile: {err[:70]}"] += 1
                details.append({"test": label, "status": "COMPILE_ERR", "reason": err})
                continue

            exp_status = t.get("status", 0)
            exp_out = b""
            if isinstance(t.get("output"), str):
                op = t["build"].parent / t["output"]
                if op.exists():
                    exp_out = op.read_bytes()

            rc, stdout, stderr = run_wasm(out_wasm)
            trapped = b"RuntimeError: unreachable" in stderr or b"panic" in stderr.lower()
            status_ok = (rc == exp_status) or (exp_status in (PANICKED, OVERFLOWED) and (rc != 0 or trapped))
            out_ok = (exp_status in (PANICKED, OVERFLOWED)) or (stdout == exp_out)

            if status_ok and out_ok:
                counts["PASS"] += 1
                details.append({"test": label, "status": "PASS"})
            else:
                counts["FAIL"] += 1
                if not status_ok:
                    err_line = next((l.decode(errors="replace").strip() for l in stderr.splitlines() if l.strip()), f"rc={rc} exp={exp_status}")
                    fail_reasons[f"status: {err_line[:70]}"] += 1
                    details.append({"test": label, "status": "FAIL", "reason": f"rc={rc} exp={exp_status} err={err_line[:100]}"})
                else:
                    fail_reasons["stdout mismatch"] += 1
                    details.append({"test": label, "status": "FAIL", "reason": f"stdout len={len(stdout)} exp={len(exp_out)}"})

    total = len(tests)
    ran = counts["PASS"] + counts["FAIL"] + counts["COMPILE_ERR"]
    print(f"=== RATTLE SUITE ON WASM64 ({args.opt}) ===")
    print(f"Total: {total} | Ran: {ran} | PASS: {counts['PASS']} | FAIL: {counts['FAIL']} | COMPILE_ERR: {counts['COMPILE_ERR']} | SKIP: {counts['SKIP']}")
    if ran:
        print(f"Pass rate (of ran): {counts['PASS'] / ran * 100:.1f}%")
    print("\nTop skip reasons:")
    for k, v in skip_reasons.most_common(8):
        print(f"  {v:4d}  {k}")
    print("\nTop fail / compile_err reasons:")
    for k, v in fail_reasons.most_common(12):
        print(f"  {v:4d}  {k}")

    if args.json:
        pathlib.Path(args.json).write_text(json.dumps({"opt": args.opt, "counts": dict(counts), "fail_reasons": dict(fail_reasons), "skip_reasons": dict(skip_reasons), "details": details}, indent=2))


if __name__ == "__main__":
    main()
