#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs the ARM64 backend's emitter, and writes a proof for the words it gives for each operation.

usage: extract.py RATTLE_DIR RATTLE_BINARY [--words]

Writes `src/Instructions.antt`, a module for each group of operations, and `src/Lib.antt`. With
`--words` it only prints the words. If the backend changes, run it again: `git diff` shows the
operations whose code changed, and AnTT says whether the new code is still right.

Copies `arm64.rt`, `buf.rt` with its modules, and `ops.rt` byte for byte, and cuts the operator and type enums out of
`compiler/mir`, so that nothing here restates what the backend does.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import more  # noqa: E402
import proofs  # noqa: E402

HERE = Path(__file__).resolve().parent


def enum(text, name):
    body = re.search(r"pub enum " + name + r" \{\n.*?\n\}\n", text, re.S).group(0)
    return "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n" + body


def method(text, signature):
    """A method without its contract."""
    start = text.index(signature)
    body = text.index("    {\n", start)
    end = text.index("\n    }\n", body) + len("\n    }\n")
    return "    " + signature + " {\n" + text[body + len("    {\n") : end]


def write_sources(rattle, work):
    backend = rattle / "compiler/backend/arm64/src"
    app = work / "app"
    app.mkdir()
    for name in ["arm64.rt", "buf.rt", "ops.rt"]:
        shutil.copyfile(backend / name, app / name)
    shutil.copytree(backend / "buf", app / "buf")
    shutil.copyfile(HERE / "main.rt", app / "main.rt")
    runtime = (backend / "runtime.rt").read_text()
    rt_key = re.search(r"pub fn rt_key.*?\n\}\n", runtime, re.S).group(0)
    (app / "runtime.rt").write_text("use crate::buf::*;\n\n" + rt_key)
    ty = (rattle / "compiler/mir/src/ty.rt").read_text()
    operator = (rattle / "compiler/mir/src/operator.rt").read_text()
    parts = ['#![targets("x86_64-linux")]\n']
    parts += [enum(ty, name) for name in ["IntTy", "Format", "Ty"]]
    parts += [enum(operator, name) for name in ["Mode", "Rounding", "UnaryOp", "BinaryOp", "WideOp"]]
    methods = ["pub fn width(self) -> u32", "pub fn is_signed(self) -> bool"]
    parts.append("impl IntTy {\n" + "\n".join(method(ty, m) for m in methods) + "}\n")
    mir = re.sub(r"TermIndex|TermId", "u32", "\n".join(parts))
    (work / "mir.rt").write_text(mir)


def run_emitter(rattle, compiler, work):
    lib = rattle / "library"
    out = work / "dump"
    crates = "core,os,access,heap,global,alloc,std"
    subprocess.run(
        [compiler, "build", "--unproved", "--target", "arm64-macos", "--crate-name", "app"]
        + ["--output", out, "--threads", "8", "--library-crates", crates]
        + [f"core={lib}/core/src/lib.rt", f"os={lib}/os/src/lib.rt,core"]
        + [f"global={lib}/global/src/lib.rt,core", f"access={lib}/access/src/lib.rt,core,os"]
        + [f"alloc={lib}/alloc/src/lib.rt,core,global"]
        + [f"heap={lib}/heap/src/lib.rt,core,os,access,alloc"]
        + [f"std={lib}/std/src/lib.rt,core,os,access,heap,global,alloc"]
        + [f"mir={work}/mir.rt,core,std", f"app={work}/app/main.rt,core,os,std,mir"],
        cwd=rattle,
        check=True,
    )
    return subprocess.run([out], check=True, capture_output=True, text=True).stdout


def main():
    rattle, compiler = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    with tempfile.TemporaryDirectory(prefix="arm64-extract-") as tmp:
        work = Path(tmp).resolve()
        write_sources(rattle, work)
        text = run_emitter(rattle, compiler, work)
    if "--words" in sys.argv:
        print(text, end="")
        return
    os.chdir(HERE.parent)
    rows = [line.split() for line in text.splitlines()]
    words = {(row[0], row[1]): [int(w) for w in row[3:]] for row in rows}
    proofs.write_instructions(words)
    proofs.write_operations(words, more.write_more(words))


if __name__ == "__main__":
    main()
