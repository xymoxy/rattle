#!/usr/bin/env python3
"""Run Rattle's own test suite (`rattle/tests/**/BUILD.bazel` `program_test`s) on WASM64.

Usage:
  python3 rattle/bootstrap/wasm/run_suite.py [--opt -O3|--baseline] [--limit N] [--filter SUBSTR] [--json OUT]
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed

PANICKED = 132
OVERFLOWED = 133

ROOT = pathlib.Path(__file__).resolve().parents[3]
TESTS_DIR = ROOT / "rattle" / "tests"
LIB_DIR = ROOT / "rattle" / "library"
RATTLE = ROOT / "build" / "rattle"
RUN_WASM = ROOT / "rattle" / "bootstrap" / "wasm" / "run_wasm.mjs"


class StarlarkNames(dict):
    """The names a `BUILD` file sees. What another file would have to define does nothing."""

    def __missing__(self, name):
        return lambda *args, **kwargs: []


def parse_program_tests(build_file: pathlib.Path, rule: str = "program_test") -> list[dict]:
    """The calls of `rule` in a `BUILD` file. Starlark is near enough to Python to run it, so
    comprehensions and constants come out as they would in Bazel."""
    calls = []

    def record(**kwargs):
        calls.append({**kwargs, "build": build_file})

    names = StarlarkNames({"__builtins__": {"range": range, "len": len, "str": str, "list": list, "dict": dict,
                                            "zip": zip, "enumerate": enumerate, "sorted": sorted},
                           "PANICKED": PANICKED, "OVERFLOWED": OVERFLOWED, rule: record})
    try:
        exec(compile(build_file.read_text(errors="replace"), str(build_file), "exec"), names)
    except Exception as error:
        return [{"build": build_file, "name": "<parse_error>", "skip_reason": f"BUILD.bazel parse error: {error}"}]
    return calls


STANDARD = ("core", "os", "access", "heap", "global", "alloc", "std")


def crate_flags(name: str, attributes: dict) -> list[str]:
    # As `crate_words` in bazel/proofs.bzl names a crate's conditions.
    words = []
    for feature in attributes.get("crate_features") or []:
        words += ["--feature", f"{name}/{feature}"]
    if attributes.get("debug_assertions", True) is False:
        words += ["--no-debug-assertions", name]
    if attributes.get("crate_edition"):
        words += ["--edition", f"{name}/{attributes['crate_edition']}"]
    for variable, value in (attributes.get("crate_env") or {}).items():
        words += ["--env", f"{name}/{variable}={value}"]
    return words


def dependency_crates(package: pathlib.Path, deps: list, found: dict) -> dict:
    """The crates under `deps` that aren't the standard library's, each after those that it needs."""
    if not isinstance(deps, list):
        raise LookupError("deps is an expression")
    for label in deps:
        path, _, target = label.partition(":")
        if path.startswith("//library/") and path.removeprefix("//library/") in STANDARD:
            continue
        directory = ROOT / "rattle" / path.removeprefix("//") if path else package
        name = target or directory.name
        if name in found:
            continue
        build = directory / "BUILD.bazel"
        rules = parse_program_tests(build, "rattle_library") if build.exists() else []
        rule = next((r for r in rules if r.get("name") == name), None)
        if rule is None:
            raise LookupError(label)
        root = rule.get("root")
        if not isinstance(root, str):
            candidates = [directory / "src" / "lib.rt", directory / "src" / "lib.rs", directory / "lib.rt",
                          directory / f"{name}.rt", directory / f"{name}.rs"]
            sources = rule.get("srcs")
            if isinstance(sources, list) and len(sources) == 1:
                candidates.insert(0, directory / sources[0])
            root_path = next((c for c in candidates if c.exists()), None)
        else:
            root_path = directory / root
        if root_path is None or not root_path.exists():
            raise LookupError(f"{label} has no root")
        own = rule.get("deps") or []
        dependency_crates(directory, own, found)
        found[name] = {
            "root": root_path,
            "deps": [d.partition(":")[2] or d.rsplit("/", 1)[-1] for d in own],
            "flags": crate_flags(name, rule),
            "library": path == f"//library/{name}",
        }
    return found


def build_command(target: str, crate_name: str, root_rt: pathlib.Path, output: pathlib.Path, opt_flag: str, t: dict) -> list[str]:
    L = LIB_DIR
    crates = t.get("_crates") or {}
    library = [*STANDARD, *(name for name, crate in crates.items() if crate["library"])]
    standard_deps = {
        "core": "", "os": ",core", "global": ",core", "access": ",core,os", "alloc": ",core,global",
        "heap": ",core,os,access,alloc", "std": ",core,os,access,heap,global,alloc",
    }
    command = [
        str(RATTLE), "build", "--unproved", "--target", target, opt_flag,
        "--crate-name", crate_name, "--output", str(output),
        "--library-crates", ",".join(library),
        *(f"{name}={L}/{name}/src/lib.rt{deps}" for name, deps in standard_deps.items()),
    ]
    for name, crate in crates.items():
        needed = dict.fromkeys(["core", *crate["deps"]])
        command.append(f"{name}={crate['root']},{','.join(needed)}")
        command += crate["flags"]
    named = [d.partition(":")[2] or d.rsplit("/", 1)[-1] for d in (t.get("deps") or [])]
    needed = dict.fromkeys(["core", "os", "access", "std", *named])
    command.append(f"{crate_name}={root_rt},{','.join(needed)}")
    if t.get("stack_size"):
        command += ["--stack-size", str(t["stack_size"])]
    return command + crate_flags(crate_name, t)


def generate(package: pathlib.Path, output: str, directory: pathlib.Path) -> pathlib.Path:
    """The file that a test names: from its package, or else from the `genrule` there that writes it."""
    path = package / output
    if path.exists():
        return path
    for rule in parse_program_tests(package / "BUILD.bazel", "genrule"):
        if output in (rule.get("outs") or []):
            command = re.sub(r"\$\(location ([^)]*)\)", lambda found: str(directory / found.group(1)), rule["cmd"])
            subprocess.run(["bash", "-c", command], check=True, timeout=10)
            return directory / output
    raise FileNotFoundError(path)


def classify_skip(t: dict) -> str | None:
    if t.get("skip_reason"):
        return t["skip_reason"]
    if isinstance(t.get("name"), str) and t["name"].startswith("<expr:"):
        return "N/A: Bazel comprehension"
    if t.get("signal"):
        return "N/A: POSIX signal delivery"
    if t.get("loopback"):
        return "N/A: loopback TCP/UDP socket"
    try:
        t["_crates"] = dependency_crates(t["build"].parent, t.get("deps") or [], {})
    except LookupError as error:
        return f"external deps: {error}"
    root = t.get("root")
    if not isinstance(root, str):
        srcs = t.get("srcs") or []
        if isinstance(srcs, list) and len(srcs) == 1 and isinstance(srcs[0], str):
            root = srcs[0]
        elif (t["build"].parent / "src" / "main.rt").exists():
            root = "src/main.rt"
        elif (t["build"].parent / "main.rt").exists():
            root = "main.rt"
        elif (t["build"].parent / f"{t.get('name', '')}.rt").exists():
            root = f"{t.get('name', '')}.rt"
        elif (t["build"].parent / "src" / "main.rs").exists():
            root = "src/main.rs"
        else:
            return "no single root .rt"
    t["_root_path"] = t["build"].parent / root
    if not t["_root_path"].exists():
        return f"missing root: {root}"
    return None


def compile_wasm(crate_name: str, root_rt: pathlib.Path, out: pathlib.Path, opt_flag: str, t: dict | None = None) -> tuple[bool, str]:
    cmd = build_command("wasm64", crate_name, root_rt, out, opt_flag, t or {})
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return False, "compile timeout"
    if r.returncode != 0:
        first_err = next((l.strip() for l in (r.stderr + r.stdout).splitlines() if l.strip().startswith("error")), "compile failed")
        return False, first_err[:120]
    return True, ""


def compile_native(crate_name: str, root_rt: pathlib.Path, out: pathlib.Path, opt_flag: str, t: dict | None = None) -> tuple[bool, str]:
    cmd = build_command("arm64-macos", crate_name, root_rt, out, opt_flag, t or {})
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return False, "compile timeout"
    if r.returncode != 0:
        first_err = next((l.strip() for l in (r.stderr + r.stdout).splitlines() if l.strip().startswith("error")), "compile failed")
        return False, first_err[:120]
    return True, ""


def host_command() -> list[str]:
    # Threads need JSPI, which Deno's V8 has and Node 22 doesn't. Deep recursion needs a large stack,
    # which only a stack that JSPI switches to can have.
    if shutil.which("deno"):
        return ["deno", "run", "-A", "--quiet", "--v8-flags=--stack-size=200000,--wasm-stack-switching-stack-size=200000"]
    return ["node"]


def run_wasm(wasm_path: pathlib.Path, args: list[str], stdin_data: bytes, env_vars: dict[str, str], ulimits: list[str]) -> tuple[int, bytes, bytes]:
    env = os.environ.copy()
    env["RATTLE_VARIABLES"] = json.dumps(env_vars)
    env["RATTLE_STDOUT_FILE"] = "1"  # upstream's `> output`
    env["RATTLE_ULIMITS"] = json.dumps(ulimits)  # the host stands for the shell's `ulimit`
    try:
        r = subprocess.run([*host_command(), str(RUN_WASM), str(wasm_path), *args], input=stdin_data, env=env, capture_output=True, timeout=10)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        return -9, b"", b"runtime timeout"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--opt", default="-O3", choices=["-O3", "--baseline"])
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--filter", default="")
    ap.add_argument("--only", default="", help="JSON file or comma-separated test labels")
    ap.add_argument("-j", "--jobs", type=int, default=6)
    ap.add_argument("--native", action="store_true", help="Also run each test on Mac ARM64")
    ap.add_argument("--json", default="")
    args = ap.parse_args()

    tests = []
    for bf in sorted(TESTS_DIR.rglob("BUILD.bazel")):
        tests.extend(parse_program_tests(bf))
    if args.only:
        op = pathlib.Path(args.only)
        if op.exists():
            allow = {x["test"] for x in json.loads(op.read_text()).get("details", []) if x.get("status") in ("FAIL", "COMPILE_ERR")}
        else:
            allow = {x.strip() for x in args.only.split(",") if x.strip()}
        tests = [t for t in tests if f"{t['build'].parent.relative_to(TESTS_DIR)}:{t.get('name', '?')}" in allow]
    if args.filter:
        tests = [t for t in tests if args.filter in str(t["build"]) or args.filter in str(t.get("name", ""))]
    if args.limit > 0:
        tests = tests[: args.limit]

    counts = Counter()
    fail_reasons = Counter()
    skip_reasons = Counter()
    details = []

    def run_one(t: dict, td_path: pathlib.Path) -> dict:
        rel = str(t["build"].parent.relative_to(TESTS_DIR))
        name = str(t.get("name", "?"))
        label = f"{rel}:{name}"
        sk = classify_skip(t)
        if sk:
            return {"test": label, "status": "SKIP", "reason": sk}
        safe = f"{rel.replace('/', '_')}_{name}"
        # A crate is named after its target, up to a dot.
        crate_name = name.partition(".")[0]
        out_wasm = td_path / f"{safe}.wasm"
        ok, err = compile_wasm(crate_name, t["_root_path"], out_wasm, args.opt, t)
        if not ok:
            return {"test": label, "status": "COMPILE_ERR", "reason": err}
        exp_status = t.get("status", 0)
        generated = td_path / f"{safe}_files"
        generated.mkdir(exist_ok=True)
        exp_out = b""
        if isinstance(t.get("output"), str):
            exp_out = generate(t["build"].parent, t["output"], generated).read_bytes()
        stdin_data = b""
        if isinstance(t.get("input"), str):
            stdin_data = generate(t["build"].parent, t["input"], generated).read_bytes()
        scratch_dir = td_path / f"{safe}_tmp"
        scratch_dir.mkdir(exist_ok=True)
        raw_args = t.get("arguments")
        prog_args = [str(a) for a in raw_args] if isinstance(raw_args, list) and len(raw_args) > 0 else [str(scratch_dir)]
        raw_vars = t.get("variables")
        env_vars = {str(k): str(v) for k, v in raw_vars.items()} if isinstance(raw_vars, dict) else {}
        ulimits = t.get("ulimits", ["-s 8192"])  # upstream's `program_test` default
        rc, stdout, stderr = run_wasm(out_wasm, prog_args, stdin_data, env_vars, ulimits)
        # Strict upstream defs.bzl contract: exact exit status AND exact stdout byte equality.
        status_ok = (rc == exp_status)
        out_ok = (stdout == exp_out)
        rec = {"test": label, "status": "PASS" if (status_ok and out_ok) else "FAIL"}
        if rec["status"] == "FAIL":
            if not status_ok:
                err_line = next((l.decode(errors="replace").strip() for l in stderr.splitlines() if l.strip()), f"rc={rc} exp={exp_status}")
                rec["reason"] = f"rc={rc} exp={exp_status} err={err_line[:100]}"
                rec["_bucket"] = f"status: {err_line[:70]}"
            else:
                rec["reason"] = f"stdout len={len(stdout)} exp={len(exp_out)}"
                rec["_bucket"] = "stdout mismatch"
        if args.native:
            out_bin = td_path / f"{safe}_arm"
            nok, nerr = compile_native(crate_name, t["_root_path"], out_bin, args.opt, t)
            if not nok:
                rec["native"] = "COMPILE_ERR"
            else:
                try:
                    nenv = os.environ.copy()
                    nenv.update(env_vars)
                    nr = subprocess.run([str(out_bin), *prog_args], input=stdin_data, env=nenv, capture_output=True, timeout=10)
                    nrc = (128 - nr.returncode) if nr.returncode < 0 else nr.returncode
                    nst = (nrc == exp_status)
                    nout = (nr.stdout == exp_out)
                    rec["native"] = "PASS" if (nst and nout) else "FAIL"
                except subprocess.TimeoutExpired:
                    rec["native"] = "TIMEOUT"
        return rec

    with tempfile.TemporaryDirectory(prefix="rattle_suite_") as td:
        td_path = pathlib.Path(td)
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            futs = [ex.submit(run_one, t, td_path) for t in tests]
            for fut in as_completed(futs):
                rec = fut.result()
                st = rec["status"]
                counts[st] += 1
                if st == "SKIP":
                    sk = rec.get("reason", "")
                    skip_reasons[sk.split(":")[0] if sk.startswith("N/A") else sk[:40]] += 1
                elif st == "COMPILE_ERR":
                    fail_reasons[f"compile: {rec.get('reason', '')[:70]}"] += 1
                elif st == "FAIL":
                    fail_reasons[rec.pop("_bucket", "fail")] += 1
                details.append(rec)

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
