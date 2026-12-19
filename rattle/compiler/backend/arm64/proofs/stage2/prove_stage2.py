#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Stage 2 proof driver for the ARM64 backend (without Bazel).

Caches `checked_arm64_logic` (42 base Rattle logic libraries + RattleBehavior,
RattleInstances, RattleFunction, RattleArm64) and standard library contracts
(`core`, and later `global`/`alloc`/`std` as needed), then proves verbatim
functions extracted from `rattle/compiler/backend/arm64/src/` directly against
the `RattleArm64` processor model via `rattle theorem` and `rattle typing`.
"""

import argparse
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROOFS_DIR = HERE.parent
ARM64_SRC = PROOFS_DIR.parent / "src"
RATTLE_DIR = PROOFS_DIR.parents[3]
MACOS_DIR = RATTLE_DIR / "bootstrap" / "macos"

sys.path.insert(0, str(MACOS_DIR))
import generate_sources as gs  # noqa: E402
import prove_macos as pm  # noqa: E402


def logic_libraries() -> list[tuple[str, Path]]:
    return pm.collect_logic_libraries() + [
        ("RattleBehavior", RATTLE_DIR / "compiler/backend/refinement/behavior/src"),
        ("RattleInstances", RATTLE_DIR / "compiler/backend/refinement/instances/src"),
        ("RattleFunction", RATTLE_DIR / "compiler/backend/refinement/function/src"),
        ("RattleArm64", RATTLE_DIR / "compiler/backend/refinement/arm64/src"),
    ]


def ensure_logic(rattle: Path, cache_dir: Path, threads: int) -> tuple[Path, Path, list[tuple[str, Path]]]:
    libs = logic_libraries()
    cache_dir.mkdir(parents=True, exist_ok=True)
    hashes_file = cache_dir / "arm64_logic.hashes"
    checked_dir = cache_dir / "checked_arm64_logic"
    marker = cache_dir / ".logic_checked_ok"

    new_hashes = "".join(gs.hash_library(n, p) for n, p in libs)
    st = rattle.stat()
    marker_val = f"{st.st_size}:{st.st_mtime_ns}\n"
    if (
        not hashes_file.exists()
        or hashes_file.read_text(encoding="utf-8") != new_hashes
        or not marker.exists()
        or marker.read_text(encoding="utf-8") != marker_val
    ):
        if checked_dir.exists():
            shutil.rmtree(checked_dir)
        checked_dir.mkdir(parents=True, exist_ok=True)
        hashes_file.write_text(new_hashes, encoding="utf-8")
        if marker.exists():
            marker.unlink()

    if not marker.exists():
        cmd = [
            str(rattle), "logic",
            "--crate-name", "checked_arm64_logic",
            "--output", str(checked_dir),
            "--threads", str(threads),
            "--logic-hashes", str(hashes_file),
        ]
        for n, p in libs:
            cmd += ["--logic", f"{n}={p}"]
        t0 = time.monotonic()
        res = subprocess.run(cmd, cwd=RATTLE_DIR)
        if res.returncode != 0:
            raise SystemExit(res.returncode)
        marker.write_text(marker_val, encoding="utf-8")
        print(f"[stage2] checked {len(libs)} logic libraries in {time.monotonic() - t0:.1f}s", flush=True)

    return hashes_file, checked_dir, libs


def crate_spec_args(crate_dir: Path) -> list[str]:
    args: list[str] = []
    if (crate_dir / "specs").exists():
        for f in sorted((crate_dir / "specs").rglob("*.antt")):
            rel = f.relative_to(crate_dir / "specs")
            args += ["--antt", f"{rel}={f}"]
    if (crate_dir / "lemmas").exists():
        for f in sorted((crate_dir / "lemmas").rglob("*.antt")):
            rel = f.relative_to(crate_dir / "lemmas")
            args += ["--antt", f"Lemmas/{rel}={f}"]
    if (crate_dir / "proofs").exists():
        for f in sorted((crate_dir / "proofs").rglob("*.antt")):
            rel = f.relative_to(crate_dir / "proofs")
            if str(rel) == "Impls.antt" or str(rel).startswith("Impls/"):
                args += ["--antt", f"../proofs/{rel}={f}"]
    return args


def ensure_core(
    rattle: Path,
    cache_dir: Path,
    logic_args: list[str],
    hashes_file: Path,
) -> tuple[Path, Path]:
    core_dir = RATTLE_DIR / "library/core"
    iface = cache_dir / "core.interface"
    contracts = cache_dir / "core.contracts"
    marker = cache_dir / ".core_ok"
    st = rattle.stat()
    want = f"{st.st_size}:{st.st_mtime_ns}:{hashes_file.stat().st_mtime_ns}\n"

    if not (iface.exists() and contracts.exists() and marker.exists() and marker.read_text() == want):
        t0 = time.monotonic()
        subprocess.run(
            [
                str(rattle), "interface",
                "--crate-name", "core",
                "--output", str(iface),
                "--library-crates", "core",
                "library/core/src/lib.rt",
            ],
            cwd=RATTLE_DIR,
            check=True,
        )
        subprocess.run(
            [
                str(rattle), "contracts",
                "--crate-name", "core",
                "--output", str(contracts),
                "--library-crates", "core",
                *logic_args,
                *crate_spec_args(core_dir),
                "library/core/src/lib.rt",
            ],
            cwd=RATTLE_DIR,
            check=True,
        )
        marker.write_text(want, encoding="utf-8")
        print(f"[stage2] built core interface + contracts in {time.monotonic() - t0:.1f}s", flush=True)

    return iface, contracts


def extract_fn(source_path: Path, fn_name: str) -> str:
    """Extract a verbatim `fn <name>(...) { ... }` definition from a backend `.rt` file."""
    text = source_path.read_text(encoding="utf-8")
    m = re.search(rf"(?m)^(?:pub )?fn {re.escape(fn_name)}\b", text)
    if not m:
        raise SystemExit(f"could not find fn {fn_name} in {source_path}")
    start = m.start()
    brace = text.index("{", start)
    depth = 0
    i = brace
    while i < len(text):
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return text[start : i + 1]
        i += 1
    raise SystemExit(f"unbalanced braces in {fn_name}")


def build_access_source(out_rt: Path) -> None:
    """Build the `.rt` file for proving `promote.rt::access` verbatim."""
    body = extract_fn(ARM64_SRC / "buf/promote.rt", "access")
    # Insert `pub` and contract before the opening `{`, keeping the body byte-for-byte identical.
    sig, rest = body.split(" {", 1)
    if not sig.startswith("pub "):
        sig = "pub " + sig
    source = f"""// Extracted verbatim from rattle/compiler/backend/arm64/src/buf/promote.rt (`access`).
#![total]
#![targets("x86_64-linux")]

const FP: u32 = 29;
const SP: u32 = 31;

{sig}
    ensures {{ specs.AccessMatches word frame result }}
{{{rest}
"""
    out_rt.write_text(source, encoding="utf-8")


def prove_crate(
    rattle: Path,
    crate_name: str,
    root_rt: Path,
    specs_dir: Path,
    proofs_dir: Path,
    cache_dir: Path,
    threads: int,
    extra_args: list[str] = (),
) -> None:
    hashes_file, checked_dir, libs = ensure_logic(rattle, cache_dir, threads)
    logic_args = [
        "--checked-logic", str(checked_dir),
        "--logic-hashes", str(hashes_file),
        "--threads", str(threads),
        "--untracked",
    ]
    for n, p in libs:
        logic_args += ["--logic", f"{n}={p}"]

    core_iface, core_contracts = ensure_core(rattle, cache_dir, logic_args, hashes_file)
    work = cache_dir / "work" / crate_name
    work.mkdir(parents=True, exist_ok=True)
    thm = work / f"{crate_name}.theorem"
    typed = work / f"{crate_name}.typing"

    spec_args = []
    for f in sorted(specs_dir.rglob("*.antt")):
        spec_args += ["--spec", f"{f.relative_to(specs_dir)}={f}"]
    proof_args = []
    for f in sorted(proofs_dir.rglob("*.antt")):
        proof_args += ["--antt", f"{f.relative_to(proofs_dir)}={f}"]

    t0 = time.monotonic()
    cmd_thm = [
        str(rattle), "theorem",
        "--crate-name", crate_name,
        "--output", str(thm),
        "--library-crates", "core",
        "--interface", str(core_iface),
        "--contracts", str(core_contracts),
        *logic_args,
        *spec_args,
        *proof_args,
        *extra_args,
        str(root_rt),
    ]
    res = subprocess.run(cmd_thm, cwd=RATTLE_DIR)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print(f"[stage2] `{crate_name}` theorem FAILED in {dt:.1f}s (exit {res.returncode})", flush=True)
        raise SystemExit(res.returncode)
    print(f"[stage2] `{crate_name}` theorem PROVED in {dt:.1f}s", flush=True)

    t1 = time.monotonic()
    cmd_typ = [
        str(rattle), "typing",
        "--crate-name", crate_name,
        "--output", str(typed),
        "--library-crates", "core",
        "--contracts", str(core_contracts),
        *logic_args,
        str(thm),
    ]
    res2 = subprocess.run(cmd_typ, cwd=RATTLE_DIR)
    if res2.returncode != 0:
        print(f"[stage2] `{crate_name}` typing FAILED (exit {res2.returncode})", flush=True)
        raise SystemExit(res2.returncode)
    print(f"[stage2] `{crate_name}` typing PASSED in {time.monotonic() - t1:.1f}s", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 2 ARM64 backend proof driver")
    ap.add_argument("--rattle", type=Path, default=Path("/Users/xymoxy/.gemini/antigravity/scratch/rattle/build/rattle"))
    ap.add_argument("--cache", type=Path, default=Path("/tmp/arm64-stage2-cache"))
    ap.add_argument("-j", "--threads", type=int, default=8)
    ap.add_argument("--only", default=None, help="Prove only functions with this prefix")
    ap.add_argument("target", nargs="?", default="access", choices=["access", "all"])
    args = ap.parse_args()

    extra = ["--only", args.only] if args.only else []
    gen = args.cache / "gen"
    gen.mkdir(parents=True, exist_ok=True)

    if args.target in ("access", "all"):
        out_rt = gen / "access.rt"
        build_access_source(out_rt)
        prove_crate(
            args.rattle.resolve(),
            "arm64_access",
            out_rt,
            HERE / "access/specs",
            HERE / "access/proofs",
            args.cache.resolve(),
            args.threads,
            extra_args=extra,
        )


if __name__ == "__main__":
    main()
