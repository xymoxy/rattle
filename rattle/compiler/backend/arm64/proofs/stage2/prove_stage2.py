#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Stage 2 proof driver for the ARM64 backend (without Bazel).

Caches `checked_arm64_logic` (42 base Rattle logic libraries + RattleBehavior,
RattleInstances, RattleFunction, RattleArm64, Arm64Stage2) and standard library
contracts (`core`, `global`, `alloc`), then proves verbatim functions extracted
from `rattle/compiler/backend/arm64/src/` directly against the `RattleArm64`
processor model via `rattle theorem` and `rattle typing`.
"""

import argparse
import hashlib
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

sys.path.insert(0, str(HERE / "ops"))
import build as ops_build  # noqa: E402
import words as ops_words  # noqa: E402


def logic_libraries() -> list[tuple[str, Path]]:
    return pm.collect_logic_libraries() + [
        ("RattleBehavior", RATTLE_DIR / "compiler/backend/refinement/behavior/src"),
        ("RattleInstances", RATTLE_DIR / "compiler/backend/refinement/instances/src"),
        ("RattleFunction", RATTLE_DIR / "compiler/backend/refinement/function/src"),
        # The rest of the compiler's `front_logic` (compiler/BUILD.bazel), which the crates `mir`, `layout` and `foreign` need.
        ("RattleThreads", RATTLE_DIR / "compiler/backend/refinement/threads/src"),
        ("RattleUsable", RATTLE_DIR / "compiler/backend/abi/layout/usable/src"),
        ("RattleTables", RATTLE_DIR / "compiler/backend/abi/tables/model/src"),
        ("RattleTableRuntime", RATTLE_DIR / "compiler/backend/abi/tables/runtime/src"),
        ("RattleTableAssembly", RATTLE_DIR / "compiler/backend/abi/tables/assembly/src"),
        ("RattleTableCache", RATTLE_DIR / "compiler/backend/abi/tables/cache/src"),
        ("RattleLists", RATTLE_DIR / "compiler/base/lists/src"),
        ("RattleLemmas", RATTLE_DIR / "compiler/lemmas/src"),
        ("RattleArm64", RATTLE_DIR / "compiler/backend/refinement/arm64/src"),
        ("Arm64Stage2", HERE / "shared/src"),
        ("Arm64Ops", PROOFS_DIR / "src"),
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


def ensure_stdlib_crate(
    name: str,
    lib_crates: str,
    deps_ifaces: list[Path],
    deps_contracts: list[Path],
    rattle: Path,
    cache_dir: Path,
    logic_args: list[str],
    hashes_file: Path,
    extra_contract_args: list[str] = (),
) -> tuple[Path, Path]:
    crate_dir = RATTLE_DIR / "library" / name
    iface = cache_dir / f"{name}.interface"
    contracts = cache_dir / f"{name}.contracts"
    marker = cache_dir / f".{name}_ok"
    st = rattle.stat()
    want = f"{st.st_size}:{st.st_mtime_ns}:{hashes_file.stat().st_mtime_ns}\n"

    if not (iface.exists() and contracts.exists() and marker.exists() and marker.read_text() == want):
        t0 = time.monotonic()
        iface_cmd = [
            str(rattle), "interface",
            "--crate-name", name,
            "--output", str(iface),
            "--library-crates", lib_crates,
        ]
        for dep in deps_ifaces:
            iface_cmd += ["--interface", str(dep)]
        iface_cmd.append(f"library/{name}/src/lib.rt")
        subprocess.run(iface_cmd, cwd=RATTLE_DIR, check=True)

        ctr_cmd = [
            str(rattle), "contracts",
            "--crate-name", name,
            "--output", str(contracts),
            "--library-crates", lib_crates,
            *extra_contract_args,
        ]
        for dep in deps_ifaces:
            ctr_cmd += ["--interface", str(dep)]
        for dep in deps_contracts:
            ctr_cmd += ["--contracts", str(dep)]
        ctr_cmd += [*logic_args, *crate_spec_args(crate_dir), f"library/{name}/src/lib.rt"]
        subprocess.run(ctr_cmd, cwd=RATTLE_DIR, check=True)
        marker.write_text(want, encoding="utf-8")
        print(f"[stage2] built {name} interface + contracts in {time.monotonic() - t0:.1f}s", flush=True)

    return iface, contracts


def ensure_stdlib(
    rattle: Path,
    cache_dir: Path,
    logic_args: list[str],
    hashes_file: Path,
    need_alloc: bool = False,
) -> tuple[str, list[Path], list[Path]]:
    c_i, c_c = ensure_stdlib_crate("core", "core", [], [], rattle, cache_dir, logic_args, hashes_file)
    if not need_alloc:
        return "core", [c_i], [c_c]
    g_i, g_c = ensure_stdlib_crate(
        "global", "core,global", [c_i], [c_c], rattle, cache_dir, logic_args, hashes_file
    )
    a_i, a_c = ensure_stdlib_crate(
        "alloc", "core,global,alloc", [c_i, g_i], [c_c, g_c],
        rattle, cache_dir, logic_args, hashes_file,
        extra_contract_args=["--max-type-depth", "6"],
    )
    return "core,global,alloc", [c_i, g_i, a_i], [c_c, g_c, a_c]


# The crates that emit.rt names, as in compiler/backend/arm64/BUILD.bazel (arm64_macos).
REAL_CRATES = [
    "//compiler/base",
    "//compiler/mir",
    "//compiler/backend/abi/layout",
    "//compiler/backend/abi/ffi/foreign",
]


class CrateInfo:
    """What a crate's BUILD.bazel says that its proof steps need."""

    def __init__(self, label: str) -> None:
        self.dir = label.removeprefix("//").split(":")[0]
        text = (RATTLE_DIR / self.dir / "BUILD.bazel").read_text(encoding="utf-8")
        self.name = label.split(":")[1] if ":" in label else self.dir.rsplit("/", 1)[1]
        m = re.search(r'rattle_library\(\s*name = "' + re.escape(self.name) + r'",(.*?)\n\)', text, re.S)
        if not m:
            raise SystemExit(f"no rattle_library `{self.name}` in {self.dir}/BUILD.bazel")
        body = m.group(1)
        deps = re.search(r"deps = \[(.*?)\]", body, re.S)
        self.deps = [d for d in re.findall(r'"(//[^"]+)"', deps.group(1))] if deps else []
        self.const_eval = "const_eval = True" in body
        depth = re.search(r"needs_type_depth = (\d+)", body)
        self.depth = int(depth.group(1)) if depth else None
        self.is_library = self.dir.startswith("library/")

    def dep_names(self) -> list[str]:
        names = [] if self.name == "core" else ["core"]
        return names + [CrateInfo.of(d).name for d in self.deps]

    _all: dict[str, "CrateInfo"] = {}

    @staticmethod
    def of(label: str) -> "CrateInfo":
        key = label if ":" in label else label + ":" + label.rsplit("/", 1)[1]
        if key not in CrateInfo._all:
            CrateInfo._all[key] = CrateInfo(label)
        return CrateInfo._all[key]


def crate_closure(labels: list[str]) -> list[CrateInfo]:
    """The crates and all below them, each after the crates that it uses."""
    order: list[CrateInfo] = []
    seen: set[str] = set()

    def visit(lbl: str) -> None:
        c = CrateInfo.of(lbl)
        if c.name in seen:
            return
        seen.add(c.name)
        for d in c.deps:
            visit(d)
        order.append(c)

    visit("//library/core")
    for label in labels:
        visit(label)
    return order


def ensure_codegen_interface(
    c: CrateInfo, rattle: Path, cache_dir: Path, built: dict, lib_crates: str
) -> Path:
    """The layouts of a crate that was built by `ensure_stdlib_crate`, which writes only its interface."""
    out = cache_dir / f"{c.name}.rtc"
    iface = built[c.name]["interface"]
    marker = cache_dir / f".{c.name}_rtc_ok"
    want = f"{rattle.stat().st_size}:{rattle.stat().st_mtime_ns}:{iface.stat().st_mtime_ns}\n"
    if not (out.exists() and marker.exists() and marker.read_text() == want):
        cmd = [str(rattle), "codegen-interface", "--crate-name", c.name, "--output", str(out), "--library-crates", lib_crates]
        for d in c.dep_names():
            cmd += ["--interface", str(built[d]["interface"]), "--codegen-interface", str(built[d]["codegen"])]
        cmd.append(f"{c.dir}/src/lib.rt")
        subprocess.run(cmd, cwd=RATTLE_DIR, check=True)
        marker.write_text(want, encoding="utf-8")
    return out


def ensure_real_crates(
    labels: list[str],
    rattle: Path,
    cache_dir: Path,
    logic_args: list[str],
    hashes_file: Path,
) -> dict[str, dict]:
    """Interface, layouts and contracts of the real crates `labels` and all below them, with no Bazel.

    It does what `rattle_library` in bazel/rules.bzl does for each crate: the interface step (with `--codegen-output`),
    then the contracts step. The contracts of a crate are taken as given here, as those of core and alloc are,
    so this driver checks none of their proofs. Upstream proves the library crates (core, global, alloc, os,
    access, heap, std) whenever they are built. The compiler's crates (base, limits, mir, layout, foreign,
    types and those below them) have `proves_on_build = False`; their `theorem_test`s, tagged `manual`, are
    listed in `//compiler:proved` (`bazel test //compiler:proved`, see rattle/README.md), which proves them.
    """
    built: dict[str, dict] = {}
    libs_below: list[str] = []
    lib_names = ["core", "global", "alloc"]
    for c in crate_closure(labels):
        deps = c.dep_names()
        done_libs = list(libs_below)
        if c.is_library:
            libs_below.append(c.name)
        if c.name in lib_names:
            # core, global and alloc: the functions above, which have no layouts yet.
            cumulative = ",".join(lib_names[: lib_names.index(c.name) + 1])
            i, k = ensure_stdlib_crate(
                c.name, cumulative,
                [built[d]["interface"] for d in deps], [built[d]["contracts"] for d in deps],
                rattle, cache_dir, logic_args, hashes_file,
                extra_contract_args=["--max-type-depth", "6"] if c.name == "alloc" else [],
            )
            built[c.name] = {"interface": i, "contracts": k}
            built[c.name]["codegen"] = ensure_codegen_interface(c, rattle, cache_dir, built, cumulative)
            continue

        iface = cache_dir / f"{c.name}.interface"
        codegen = cache_dir / f"{c.name}.rtc"
        contracts = cache_dir / f"{c.name}.contracts"
        marker = cache_dir / f".{c.name}_ok"
        crate_src = RATTLE_DIR / c.dir
        digest = hashlib.sha256()
        for f in sorted(crate_src.rglob("*")):
            if f.is_file() and f.suffix in (".rt", ".antt", ".rs"):
                digest.update(str(f).encode() + f.read_bytes())
        dep_state = "".join(str(built[d]["contracts"].stat().st_mtime_ns) for d in deps)
        want = f"{rattle.stat().st_size}:{rattle.stat().st_mtime_ns}:{hashes_file.stat().st_mtime_ns}:{dep_state}:{digest.hexdigest()}\n"
        libs = ",".join(libs_below)
        if not (iface.exists() and codegen.exists() and contracts.exists() and marker.exists() and marker.read_text() == want):
            t0 = time.monotonic()
            cmd = [str(rattle), "interface", "--crate-name", c.name, "--output", str(iface), "--codegen-output", str(codegen)]
            if c.is_library:
                cmd += ["--library-crates", libs]
            for d in deps:
                cmd += ["--interface", str(built[d]["interface"]), "--codegen-interface", str(built[d]["codegen"])]
            cmd.append(f"{c.dir}/src/lib.rt")
            subprocess.run(cmd, cwd=RATTLE_DIR, check=True)
            t1 = time.monotonic()
            cmd = [str(rattle), "contracts", "--crate-name", c.name, "--output", str(contracts), "--library-crates", libs]
            if c.depth is not None:
                cmd += ["--max-type-depth", str(c.depth)]
            for d in deps:
                cmd += ["--interface", str(built[d]["interface"])]
                if c.const_eval:
                    cmd += ["--codegen-interface", str(built[d]["codegen"])]
            for d in sorted(set(done_libs) | set(deps)):
                cmd += ["--contracts", str(built[d]["contracts"])]
            cmd += [*logic_args, *crate_spec_args(crate_src), f"{c.dir}/src/lib.rt"]
            subprocess.run(cmd, cwd=RATTLE_DIR, check=True)
            marker.write_text(want, encoding="utf-8")
            print(f"[stage2] built {c.name} interface in {t1 - t0:.1f}s, contracts in {time.monotonic() - t1:.1f}s", flush=True)
        built[c.name] = {"interface": iface, "codegen": codegen, "contracts": contracts}
    return built


def ensure_real_environment(
    rattle: Path, cache_dir: Path, logic_args: list[str], hashes_file: Path
) -> tuple[str, list[Path], list[Path], list[Path], list[Path], list[Path]]:
    """What a proof crate that names the real `mir`, `layout`, `foreign` and `base` needs.

    Gives the standard library's crates (as `--library-crates`, interfaces and contracts), then the interfaces
    and the contracts of the compiler's crates, which are the crates that emit.rt names and all below them.
    """
    built = ensure_real_crates(REAL_CRATES, rattle, cache_dir, logic_args, hashes_file)
    libs = [c.name for c in crate_closure(REAL_CRATES) if c.is_library]
    others = [c.name for c in crate_closure(REAL_CRATES) if not c.is_library]
    direct = ["base", "mir", "layout", "foreign"]
    return (
        ",".join(libs),
        [built[n]["interface"] for n in libs],
        [built[n]["contracts"] for n in libs],
        [built[n]["interface"] for n in direct],
        [built[n]["contracts"] for n in others],
        [built[n]["codegen"] for n in libs + others],
    )


def extract_block(text: str, pattern: str) -> str:
    """Extract a verbatim brace-delimited item matching `pattern` from `.rt` text."""
    m = re.search(pattern, text)
    if not m:
        raise SystemExit(f"could not find pattern `{pattern}`")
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
    raise SystemExit(f"unbalanced braces for `{pattern}`")


def extract_fn(source_path: Path, fn_name: str) -> str:
    """Extract a verbatim `fn <name>(...) { ... }` definition from a backend `.rt` file."""
    text = source_path.read_text(encoding="utf-8")
    return extract_block(text, rf"(?m)^(?:pub )?fn {re.escape(fn_name)}\b")


def attach_contract(fn_src: str, contract: str, make_pub: bool = False) -> str:
    """Insert contract clauses right before the opening `{` of `fn_src`, keeping body verbatim."""
    sig, rest = fn_src.split(" {", 1)
    if make_pub and not sig.startswith("pub "):
        sig = "pub " + sig
    return f"{sig}\n{contract}\n{{{rest}"


def build_access_source(out_rt: Path) -> None:
    """Build the `.rt` file for proving `promote.rt::access` verbatim."""
    body = extract_fn(ARM64_SRC / "buf/promote.rt", "access")
    fn_with_ctr = attach_contract(body, "    ensures { specs.AccessMatches word frame result }", make_pub=True)
    source = f"""// Extracted verbatim from rattle/compiler/backend/arm64/src/buf/promote.rt (`access`).
#![total]
#![targets("x86_64-linux")]

const FP: u32 = 29;
const SP: u32 = 31;

{fn_with_ctr}
"""
    out_rt.write_text(source, encoding="utf-8")


def build_encoders_source(out_rt: Path) -> None:
    """Build the `.rt` file for proving `arm64.rt` encoders verbatim."""
    text = (ARM64_SRC / "arm64.rt").read_text(encoding="utf-8")

    # Verbatim enums, constants, and impls from arm64.rt
    width_enum = extract_block(text, r"(?m)^#\[derive\(Clone, Copy, PartialEq, Eq\)\]\npub enum Width\b")
    cond_enum = extract_block(text, r"(?m)^#\[derive\(Clone, Copy, PartialEq, Eq\)\]\npub enum Cond\b")

    # Extract register constants lines
    const_lines = []
    for line in text.splitlines():
        if re.match(r"^pub const (X\d+|XZR|SP|FP|LR|TLS_REG|BASE_REG|LIMIT_REG|RES_REG|RET|NOP|YIELD|DMB_ISH|CLREX): u32 =", line):
            const_lines.append(line)

    # Extract Width and Cond impl methods verbatim and attach contracts
    width_impl_raw = extract_block(text, r"(?m)^impl Width\b")
    w_bits = attach_contract(
        extract_block(width_impl_raw, r"(?m)^\s+pub fn bits\b"),
        "        ensures { result ≡ specs.width_bits self }",
    )
    w_bytes = attach_contract(
        extract_block(width_impl_raw, r"(?m)^\s+pub fn bytes\b"),
        "        ensures { result ≡ specs.width_bytes self }",
    )
    w_from_bytes = attach_contract(
        extract_block(width_impl_raw, r"(?m)^\s+pub fn from_bytes\b"),
        "        ensures { specs.FromBytesOk n result }",
    )

    cond_impl_raw = extract_block(text, r"(?m)^impl Cond\b")
    c_code = attach_contract(
        extract_block(cond_impl_raw, r"(?m)^\s+pub fn code\b"),
        "        ensures { result ≡ specs.cond_code self }",
    )
    c_invert = attach_contract(
        extract_block(cond_impl_raw, r"(?m)^\s+pub fn invert\b"),
        "        ensures { specs.cond_code result ≡ specs.invert_code (specs.cond_code self) }",
    )

    # Verbatim encoder functions with exact RattleArm64.Decode.decode contracts
    fns: list[tuple[str, str]] = [
        ("rd_rn", "    requires { rd < 32 × rn < 32 }\n    ensures { result ≡ rn * 32 + rd }"),
        ("rd_rn_rm", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { result ≡ rm * 65536 + rn * 32 + rd }"),
        ("rd_rn_imm12", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { result ≡ imm * 1024 + rn * 32 + rd }"),
        ("movz", "    requires { rd < 32 × imm16 < 65536 × hw < 4 }\n    ensures { specs.DecodesMovz rd imm16 hw result }"),
        ("movk", "    requires { rd < 32 × imm16 < 65536 × hw < 4 }\n    ensures { specs.DecodesMovk rd imm16 hw result }"),
        ("movn", "    requires { rd < 32 × imm16 < 65536 × hw < 4 }\n    ensures { specs.DecodesMovn rd imm16 hw result }"),
        ("add_imm", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesAddImm rd rn imm result }"),
        ("add_imm12", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesAddImm12 rd rn imm result }"),
        ("sub_imm", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesSubImm rd rn imm result }"),
        ("sub_imm12", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesSubImm12 rd rn imm result }"),
        ("adds_imm", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesAddsImm rd rn imm result }"),
        ("subs_imm", "    requires { rd < 32 × rn < 32 × imm < 4096 }\n    ensures { specs.DecodesSubsImm rd rn imm result }"),
        ("cmp_imm", "    requires { rn < 32 × imm < 4096 }\n    ensures { specs.DecodesSubsImm 31 rn imm result }"),
        ("cmn_imm", "    requires { rn < 32 × imm < 4096 }\n    ensures { specs.DecodesAddsImm 31 rn imm result }"),
        ("mov_reg", "    requires { rd < 32 × rm < 32 }\n    ensures { specs.DecodesMovReg rd rm result }"),
        ("mov_sp", "    requires { rd < 32 × rn < 32 }\n    ensures { specs.DecodesAddImm rd rn 0 result }"),
        ("add_reg", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesAddReg rd rn rm result }"),
        ("add_sp_reg", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesAddSpReg rd rn rm result }"),
        ("sub_sp_reg", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesSubSpReg rd rn rm result }"),
        ("sub_reg", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesSubReg rd rn rm result }"),
        ("subs_reg", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesSubsReg rd rn rm result }"),
        ("cmp_reg", "    requires { rn < 32 × rm < 32 }\n    ensures { specs.DecodesSubsReg 31 rn rm result }"),
        ("ubfm64", "    requires { rd < 32 × rn < 32 × immr < 64 × imms < 64 }\n    ensures { specs.DecodesUbfm64 rd rn immr imms result }"),
        ("sbfm64", "    requires { rd < 32 × rn < 32 × immr < 64 × imms < 64 }\n    ensures { specs.DecodesSbfm64 rd rn immr imms result }"),
        ("asr_imm", "    requires { rd < 32 × rn < 32 }\n    ensures { specs.DecodesSbfm64 rd rn (k % 64) 63 result }"),
        ("uxt", "    requires { rd < 32 × rn < 32 }\n    ensures { specs.DecodesUxt w rd rn result }"),
        ("sxt", "    requires { rd < 32 × rn < 32 }\n    ensures { specs.DecodesSxt w rd rn result }"),
        ("mul", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesMul rd rn rm result }"),
        ("cset", "    requires { rd < 32 }\n    ensures { specs.DecodesCset rd c result }"),
        ("csel", "    requires { rd < 32 × rn < 32 × rm < 32 }\n    ensures { specs.DecodesCsel rd rn rm c result }"),
        ("ldr_uoff", "    requires { rt < 32 × rn < 32 × scaled < 4096 }\n    ensures { specs.DecodesLdrUoff w rt rn scaled result }"),
        ("str_uoff", "    requires { rt < 32 × rn < 32 × scaled < 4096 }\n    ensures { specs.DecodesStrUoff w rt rn scaled result }"),
        ("br", "    requires { rn < 32 }\n    ensures { specs.DecodesBr rn result }"),
        ("blr", "    requires { rn < 32 }\n    ensures { specs.DecodesBlr rn result }"),
        ("mask_signed", "    requires { bits < 32 }\n    ensures { specs.MaskSignedOk bits v result }"),
        ("ldur", "    requires { rt < 32 × rn < 32 × specs.SignedInRange 9 offset }\n    ensures { specs.DecodesLdur w rt rn offset result }"),
        ("stur", "    requires { rt < 32 × rn < 32 × specs.SignedInRange 9 offset }\n    ensures { specs.DecodesStur w rt rn offset result }"),
        ("adr", "    requires { rd < 32 × specs.SignedInRange 21 delta_bytes }\n    ensures { specs.DecodesAdr rd delta_bytes result }"),
        ("b_rel", "    requires { specs.SignedInRange 26 words }\n    ensures { specs.DecodesBRel words result }"),
        ("bl_rel", "    requires { specs.SignedInRange 26 words }\n    ensures { specs.DecodesBlRel words result }"),
        ("b_cond", "    requires { specs.SignedInRange 19 words }\n    ensures { specs.DecodesBCond c words result }"),
        ("cbz", "    requires { rt < 32 × specs.SignedInRange 19 words }\n    ensures { specs.DecodesCbz rt words result }"),
        ("cbnz", "    requires { rt < 32 × specs.SignedInRange 19 words }\n    ensures { specs.DecodesCbnz rt words result }"),
        ("ftype", "    ensures { result ≡ specs.ftype_word is_double }"),
        ("fmov_from_gpr", "    requires { fd < 32 × rn < 32 }\n    ensures { specs.DecodesFmovFromGpr is_double fd rn result }"),
        ("fmov_to_gpr", "    requires { rd < 32 × fn_reg < 32 }\n    ensures { specs.DecodesFmovToGpr is_double rd fn_reg result }"),
        ("fadd", "    requires { fd < 32 × fn_r < 32 × fm < 32 }\n    ensures { specs.DecodesFadd d fd fn_r fm result }"),
        ("fmul", "    requires { fd < 32 × fn_r < 32 × fm < 32 }\n    ensures { specs.DecodesFmul d fd fn_r fm result }"),
        ("fmadd", "    requires { fd < 32 × fn_r < 32 × fm < 32 × fa < 32 }\n    ensures { specs.DecodesFmadd d fd fn_r fm fa result }"),
        ("scvtf", "    requires { fd < 32 × rn < 32 }\n    ensures { specs.DecodesScvtf int64 d fd rn result }"),
        ("ucvtf", "    requires { fd < 32 × rn < 32 }\n    ensures { specs.DecodesUcvtf int64 d fd rn result }"),
        ("fcvtzs", "    requires { rd < 32 × fn_r < 32 }\n    ensures { specs.DecodesFcvtzs int64 d rd fn_r result }"),
        ("fcvtzu", "    requires { rd < 32 × fn_r < 32 }\n    ensures { specs.DecodesFcvtzu int64 d rd fn_r result }"),
    ]

    fns += [(n, ops_words.new_contract(n)) for n, e in ops_words.ENCODERS.items() if e["new"]]
    ops_words.write(HERE / "encoders/specs/Words.antt", HERE / "encoders/proofs/Words.antt", HERE / "encoders/proofs/Lib.antt")

    fn_blocks = []
    for name, ctr in fns:
        raw = extract_block(text, rf"(?m)^(?:pub )?fn {re.escape(name)}\b")
        if name in ops_words.ENCODERS and not ops_words.ENCODERS[name]["new"]:
            ctr += ops_words.contract_clause(name)
        fn_blocks.append(attach_contract(raw, ctr))

    source = "\n\n".join([
        "// Extracted verbatim from rattle/compiler/backend/arm64/src/arm64.rt.",
        "#![total]",
        '#![targets("x86_64-linux")]',
        "ghost { use Rattle.arm64_encoders.specs.Words as words };",
        width_enum,
        f"impl Width {{\n{w_bits}\n\n{w_bytes}\n\n{w_from_bytes}\n}}",
        "\n".join(const_lines),
        cond_enum,
        f"impl Cond {{\n{c_code}\n\n{c_invert}\n}}",
        *fn_blocks,
    ]) + "\n"
    out_rt.write_text(source, encoding="utf-8")


def build_buf_source(out_rt: Path) -> None:
    """Build the `.rt` file for proving all 31 `buf.rt` methods verbatim."""
    text = (ARM64_SRC / "buf.rt").read_text(encoding="utf-8")

    # Verbatim supporting structs/enums/constants from buf.rt
    item_key = extract_block(text, r"(?m)^#\[derive\(Clone, Copy, Debug, PartialEq, Eq, Hash\)\]\npub struct ItemKey\b").replace("Debug, ", "")
    const_lines = [
        line for line in text.splitlines()
        if re.match(r"^pub const (KIND_|RT_|MARKER_)[A-Z0-9_]+: u(8|64) =", line)
    ]
    fixup_kind = extract_block(text, r"(?m)^#\[derive\(Clone, Copy\)\]\npub enum FixupKind\b")
    fixup = extract_block(text, r"(?m)^#\[derive\(Clone, Copy\)\]\npub struct Fixup\b")
    branch_kind = extract_block(text, r"(?m)^#\[derive\(Clone, Copy\)\]\nenum BranchKind\b")
    branch_patch = extract_block(text, r"(?m)^#\[derive\(Clone, Copy\)\]\nstruct BranchPatch\b")
    code_buf = extract_block(text, r"(?m)^#\[derive\(Drop\)\]\npub struct CodeBuf\b")

    impl_raw = extract_block(text, r"(?m)^impl CodeBuf\b")

    methods: list[tuple[str, str]] = [
        ("new", "        ensures { result.words ≡ [] × result.labels ≡ [] × result.patches ≡ [] × result.fixups ≡ [] × result.frame ≡ 0 × result.after_label ≡ 0 × result.short_branches ≡ false }"),
        ("emit", "        ensures { self.new.words ≡ self.old.words ++ [ insn ] × self.new.frame ≡ self.old.frame × self.new.after_label ≡ self.old.after_label × self.new.labels ≡ self.old.labels × self.new.patches ≡ self.old.patches × self.new.fixups ≡ self.old.fixups × self.new.short_branches ≡ self.old.short_branches }"),
        ("byte_len", "        requires { length self.now.words < 2 ^ 62 }\n        ensures { result ≡ length self.now.words * 4 }"),
        ("new_label", "        ensures { result ≡ length self.old.labels × self.new.labels ≡ self.old.labels ++ [ none ] × self.new.words ≡ self.old.words × self.new.patches ≡ self.old.patches × self.new.frame ≡ self.old.frame × self.new.after_label ≡ self.old.after_label × self.new.fixups ≡ self.old.fixups × self.new.short_branches ≡ self.old.short_branches }"),
        ("bind", "        ensures { self.new.words ≡ self.old.words × self.new.after_label ≡ length self.old.words × self.new.patches ≡ self.old.patches × self.new.frame ≡ self.old.frame × self.new.fixups ≡ self.old.fixups × self.new.short_branches ≡ self.old.short_branches × specs.LabelBound self.old.labels label (length self.old.words) self.new.labels }"),
        ("b", "        ensures { specs.EmittedBranch self.old self.new label types.BranchKind.B }"),
        ("b_cond", "        ensures { specs.EmittedBranch self.old self.new label (types.BranchKind.Cond cond) }"),
        ("cbz", "        ensures { specs.EmittedBranch self.old self.new label (types.BranchKind.Cbz rt) }"),
        ("test", "        ensures { specs.EmittedBranch self.old self.new label (types.BranchKind.Test nonzero) }"),
        ("cbnz", "        ensures { specs.EmittedBranch self.old self.new label (types.BranchKind.Cbnz rt) }"),
        ("adr_label", "        ensures { specs.EmittedBranch self.old self.new label (types.BranchKind.Adr rd) }"),
        ("resolve_labels", "        requires { specs.PatchesValid self.old }\n        ensures { specs.LabelsResolved self.old self.new }"),
        ("load_imm", "        requires { rd < 31 }\n        ensures { specs.EmitsLoadImm self.old self.new rd val }\n        ensures words { self.new.words ≡ self.old.words ++ specs.imm_words rd val }"),
        ("load_item_offset", "        requires { rd < 31 }\n        ensures { specs.EmitsLoadItemOffset self.old self.new rd target addend }"),
        ("load_item_addr", "        requires { rd < 31 }\n        ensures { specs.EmitsLoadItemAddr self.old self.new rd target addend }"),
        ("branch_to", "        ensures { specs.EmitsBranchTo self.old self.new target link }"),
        ("jump_item", "        ensures { specs.EmitsBranchTo self.old self.new target false }"),
        ("call_item", "        ensures { specs.EmitsBranchTo self.old self.new target true }"),
        ("call_import", "        ensures { specs.EmitsCallImport self.old self.new slot }"),
        ("add_const", "        requires { rd < 32 × rn < 32 × (rn ≡ 15 → n < 16777216) }\n        ensures { specs.EmitsAddConst self.old self.new rd rn n }"),
        ("sub_const", "        requires { rd < 32 × rn < 32 × (rn ≡ 15 → n < 16777216) }\n        ensures { specs.EmitsSubConst self.old self.new rd rn n }"),
        ("add_index", "        requires { base < 31 × index < 31 × (base ≡ 12 → ⊥) × (index ≡ 12 → ⊥) }\n        ensures { specs.EmitsAddIndex self.old self.new base index stride }"),
        ("stack_offset", "        requires { base < 32 }\n        ensures { specs.StackOffsetOk self.now.frame w base off result }"),
        ("forwarded", "        requires { rt < 31 }\n        ensures { specs.ForwardedOk self.old self.new store w rt result }"),
        ("load_at", "        requires { rt < 31 × base < 32 × (base ≡ 15 → ⊥) }\n        ensures { specs.EmitsLoadAt self.old self.new w rt base off }"),
        ("store_at", "        requires { rt < 32 × (rt ≡ 15 → ⊥) × base < 32 × (base ≡ 15 → ⊥) }\n        ensures { specs.EmitsStoreAt self.old self.new w rt base off }"),
        ("copy_fixed", "        requires { specs.PatchesInBounds self.old × dst < 32 × src < 32 × (dst ≡ 9 → ⊥) × (src ≡ 9 → ⊥) × (dst ≡ 15 → ⊥) × (src ≡ 15 → ⊥) × (src ≡ 10 → dst ≡ 13 → ⊥) × (specs.LastNotStore self.old ⊎ (self.old.frame ≡ 0) ⊎ (src ≡ 29 → ⊥)) }\n        ensures { specs.EmitsCopyFixed self.old self.new dst dst_off src src_off size }"),
        ("emit_memcpy_up", "        requires { specs.PatchesInBounds self.old × dst < 31 × src < 31 × count < 31 × (dst ≡ src → ⊥) × (dst ≡ count → ⊥) × (src ≡ count → ⊥) × (dst ≡ 9 → ⊥) × (src ≡ 9 → ⊥) × (count ≡ 9 → ⊥) }\n        ensures { specs.EmitsMemcpyUp self.old self.new dst src count }"),
        ("emit_memmove", "        requires { specs.PatchesInBounds self.old × dst < 31 × src < 31 × count < 31 × (dst ≡ src → ⊥) × (dst ≡ count → ⊥) × (src ≡ count → ⊥) × (dst ≡ 9 → ⊥) × (src ≡ 9 → ⊥) × (count ≡ 9 → ⊥) × (dst ≡ 14 → ⊥) × (src ≡ 14 → ⊥) × (count ≡ 14 → ⊥) }\n        ensures { specs.EmitsMemmove self.old self.new dst src count }"),
        ("emit_memset", "        requires { specs.PatchesInBounds self.old × dst < 31 × val < 31 × count < 31 × (dst ≡ count → ⊥) × (dst ≡ 9 → ⊥) × (count ≡ 9 → ⊥) × (dst ≡ 14 → ⊥) × (count ≡ 14 → ⊥) × (val ≡ 14 → ⊥) }\n        ensures { specs.EmitsMemset self.old self.new dst val count }"),
        ("emit_memcmp", "        requires { specs.PatchesInBounds self.old × a < 31 × b < 31 × count < 31 × (a ≡ b → ⊥) × (a ≡ count → ⊥) × (b ≡ count → ⊥) × (a ≡ 9 → ⊥) × (b ≡ 9 → ⊥) × (count ≡ 9 → ⊥) × (a ≡ 14 → ⊥) × (b ≡ 14 → ⊥) × (count ≡ 14 → ⊥) }\n        ensures { specs.EmitsMemcmp self.old self.new a b count }"),
    ]

    method_blocks = []
    for name, ctr in methods:
        raw = extract_block(impl_raw, rf"(?m)^\s+(?:#\[partial\]\n\s+)?(?:pub )?fn {re.escape(name)}\b")
        method_blocks.append(attach_contract(raw, ctr))

    source = "\n\n".join([
        "// Extracted verbatim from rattle/compiler/backend/arm64/src/buf.rt.",
        "#![total]",
        '#![targets("x86_64-linux")]',
        "use alloc::vec::Vec;",
        "use arm64_encoders::*;",
        "ghost { from native.List use length };",
        "ghost { from std.Bool use false, true };",
        "ghost { from std.Logic use ◌⊎◌ };",
        "ghost { from std.Option use none };",
        item_key,
        "\n".join(const_lines),
        fixup_kind,
        fixup,
        branch_kind,
        branch_patch,
        code_buf,
        "impl CodeBuf {\n" + "\n\n".join(method_blocks) + "\n}",
    ]) + "\n"
    out_rt.write_text(source, encoding="utf-8")


def build_emit_frame_source(out_rt: Path) -> None:
    """Extract frame & value methods verbatim from emit.rt with faithful MIR/layout boundaries."""
    text = (ARM64_SRC / "emit.rt").read_text(encoding="utf-8")

    home_struct = extract_block(text, r"(?m)^#\[derive\(Clone, Copy\)\]\nstruct Home\b")
    neg_off_fn = attach_contract(
        extract_block(text, r"(?m)^fn neg_off\b"),
        "    ensures { result ≡ specs.neg_off_spec d }",
    )
    align_up_fn = attach_contract(
        extract_block(text, r"(?m)^fn align_up\b"),
        "    requires { v + align < 2 ^ 64 }\n    ensures { specs.AlignUpOk v align result }",
    )

    impl_raw = extract_block(text, r"(?m)^impl<'a, 'b> FnCtx<'a, 'b> \{")

    methods: list[tuple[str, str]] = [
        ("home", "        ensures { result ≡ specs.home_of self.now.homes local }"),
        ("resolve_ty", "        ensures { ResOk (handle_for self.now.env ty) result × (OwnsAll self.now.types.old self.now.env → ResOwned self.now.types.old result) }"),
        ("operand_ty", "        ensures { ResOk (specs.operand_ty_spec self.now.homes self.now.env op) result × (specs.OperandOwned self.now.types.old self.now.homes self.now.env op → ResOwned self.now.types.old result) }"),
        ("load_word", "        requires { rd < 31 × (rd ≡ 15 → ⊥) × specs.WordOperandOk self.old.homes op × buf_specs.LastNotStore self.old.b }\n        ensures { specs.EmitsLoadWord self.old self.new op rd }"),
        ("load_128", "        requires { lo < 31 × hi < 31 × (lo ≡ hi → ⊥) × (lo ≡ 15 → ⊥) × (hi ≡ 15 → ⊥) × (lo ≡ 29 → ⊥) × buf_specs.LastNotStore self.old.b }\n        ensures { specs.EmitsLoad128 self.old self.new op lo hi }"),
        ("store_word", "        requires { rs < 32 × (rs ≡ 15 → ⊥) × specs.WordSizeOk (specs.home_of self.old.homes to).size }\n        ensures { specs.EmitsStoreWord self.old self.new to rs }"),
        ("store_128", "        requires { lo < 32 × hi < 32 × (lo ≡ 15 → ⊥) × (hi ≡ 15 → ⊥) }\n        ensures { specs.EmitsStore128 self.old self.new to lo hi }"),
        ("write_operand_to", "        requires { buf_specs.PatchesInBounds self.old.b × dst_reg < 32 × (dst_reg ≡ 9 → ⊥) × (dst_reg ≡ 15 → ⊥) × buf_specs.LastNotStore self.old.b × specs.OperandOwned self.old.types.old self.old.homes self.old.env op }\n        ensures { specs.EmitsWriteOperandTo self.old self.new op dst_reg dst_off result }"),
        ("eval_place", "        requires { dst_reg < 31 × (dst_reg ≡ 11 → ⊥) × (dst_reg ≡ 12 → ⊥) × (dst_reg ≡ 15 → ⊥) × (dst_reg ≡ 29 → ⊥) × buf_specs.LastNotStore self.old.b × OwnsAll self.old.types.old self.old.env × specs.PlaceWordOk self.old.homes place.now }\n        ensures { specs.EmitsEvalPlace self.old self.new place.now dst_reg result }"),
    ]

    method_blocks = []
    for name, ctr in methods:
        raw = extract_block(impl_raw, rf"(?m)^\s+(?:#\[partial\]\n\s+)?(?:pub )?fn {re.escape(name)}\b")
        method_blocks.append(attach_contract(raw, ctr))

    # The real types around the methods, as they are in emit.rt and data.rt (no impls, which are not used here).
    fn_ctx = extract_block(text, r"(?m)^#\[derive\(Drop\)\]\nstruct FnCtx\b")
    data_text = (ARM64_SRC / "data.rt").read_text(encoding="utf-8")
    callee_key = extract_block(data_text, r"(?m)^#\[derive\(Clone, PartialEq, Eq, Hash, Drop\)\]\npub struct CalleeKey\b")
    interner = extract_block(data_text, r"(?m)^#\[derive\(Drop\)\]\npub struct Interner\b")

    source = "\n\n".join([
        "// Extracted verbatim from rattle/compiler/backend/arm64/src/{emit.rt,data.rt} (frame & value helpers).",
        "// The types are those of the real crates `base`, `mir`, `layout` and `foreign`.",
        "#![total]",
        '#![targets("x86_64-linux")]',
        "use alloc::vec::Vec;",
        "use arm64_encoders::*;",
        "use arm64_buf::*;",
        "use base::ItemId;",
        "use foreign::Crossing;",
        "use layout::{Concrete, Environment, Types, View};",
        "use mir::{Local, Operand, Place, Projection, Ty};",
        "use std::collections::HashMap;",
        "ghost { use Rattle.arm64_buf.specs as buf_specs };",
        "ghost { from Rattle.layout.specs.Internal.Lookups use handle_for };",
        "ghost { from Rattle.layout.specs.Interpreting use Owns, OwnsAll };",
        "ghost { from Rattle.arm64_emit_frame.specs.RealTypes use Grows, ResOk, ResOwned };",
        home_struct,
        callee_key,
        interner,
        fn_ctx,
        neg_off_fn,
        align_up_fn,
        "impl<'a, 'b> FnCtx<'a, 'b> {\n" + "\n\n".join(method_blocks) + "\n}",
    ]) + "\n"
    out_rt.write_text(source, encoding="utf-8")


def build_emit_helpers_source(out_rt: Path) -> None:
    """Extract verbatim helper/variant/callee/constant methods from emit.rt (and rt_key from runtime.rt)."""
    emit_src = (ARM64_SRC / "emit.rt").read_text(encoding="utf-8")
    rt_src = (ARM64_SRC / "runtime.rt").read_text(encoding="utf-8")

    rt_key_src = attach_contract(
        extract_block(rt_src, r"(?m)^pub fn rt_key\b"),
        "    ensures { result ≡ record { kind = 6; id = id; extra = 0 } }",
    )
    home_src = extract_block(emit_src, r"(?m)^#\[derive\(Clone, Copy\)\]\nstruct Home\b")
    neg_off_src = attach_contract(
        extract_block(emit_src, r"(?m)^fn neg_off\b"),
        "    ensures { result ≡ specs.neg_off_spec d }",
    )

    impl_raw = extract_block(emit_src, r"(?m)^impl<'a, 'b> FnCtx<'a, 'b> \{")
    methods = [
        ("home", "        ensures { result ≡ specs.home_of self.now.homes local }"),
        ("scalar_ty_of", "        ensures { result ≡ specs.scalar_ty_spec self.now.types c }"),
        ("load_word", "        requires { rd < 31 × (rd ≡ 15 → ⊥) × specs.WordOperandOk self.old.homes op × buf_specs.LastNotStore self.old.b }\n        ensures { specs.EmitsLoadWord self.old self.new op rd }"),
        ("store_word", "        requires { rs < 32 × (rs ≡ 15 → ⊥) × specs.WordSizeOk (specs.home_of self.old.homes to).size }\n        ensures { specs.EmitsStoreWord self.old self.new to rs }"),
        ("load_generic_table", "        requires { rd < 31 × (rd ≡ 15 → ⊥) × (rd ≡ 29 → ⊥) × buf_specs.LastNotStore self.old.b × specs.GenericArgWordOk self.old.homes arg }\n        ensures { specs.EmitsLoadGenericTable self.old self.new arg rd result }"),
        ("emit_read_variant", "        requires { base < 32 × (base ≡ 15 → ⊥) × (base ≡ 9 → ⊥) × buf_specs.PatchesInBounds self.old.b × buf_specs.LastNotStore self.old.b × specs.ShapeTagOk self.old.types ty }\n        ensures { specs.EmitsReadVariant self.old self.new ty base base_off result }"),
        ("resolve_callee", "        requires { buf_specs.LastNotStore self.old.b × specs.FnRefWordOk self.old.homes fref.now }\n        ensures { specs.EmitsResolveCallee self.old self.new fref.now result }"),
        ("eval_function_pointer", "        requires { buf_specs.LastNotStore self.old.b × specs.FnRefWordOk self.old.homes fref.now }\n        ensures { specs.EmitsEvalFnPtr self.old self.new fref.now result }"),
        ("emit_read_constant", "        requires { buf_specs.PatchesInBounds self.old.b × buf_specs.LastNotStore self.old.b × specs.WordSizeOk (specs.home_of self.old.homes to).size }\n        ensures { specs.EmitsReadConstant self.old self.new to witness idx depth result }"),
    ]
    method_blocks = []
    for name, ctr in methods:
        raw = extract_block(impl_raw, rf"(?m)^\s+(?:#\[partial\]\n\s+)?(?:pub )?fn {re.escape(name)}\b")
        method_blocks.append(attach_contract(raw, ctr))

    boundary = r'''
pub type Local = u32;

#[derive(Clone, Copy)]
pub struct String;

impl String {
    pub fn from(_s: &str) -> String
        ensures { Unit {0} }
    {
        String
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ItemId(pub u64);

impl ItemId {
    pub fn to_bits(self) -> u64
        ensures { result ≡ self.field-0 }
    {
        self.0
    }

    pub fn input_bounds() -> ItemId
        ensures { result ≡ record { field-0 = 2001 } }
    {
        ItemId(2001)
    }
}

#[derive(Clone, Copy)]
pub enum Ty {
    Usize,
    Bool,
    Scalar(u32),
}

#[derive(Clone, Copy)]
pub struct Concrete(pub u32);

impl Concrete {
    pub fn scalar(_t: Ty) -> Concrete
        ensures { result.field-0 ≡ 0 }
    {
        Concrete(0)
    }
}

#[derive(Clone, Copy)]
pub enum Operand {
    Copy(Local),
    Constant(Ty, u64),
    WideConstant(Ty, u128),
}

#[derive(Clone, Copy)]
pub enum GenericArg {
    Known(u32),
    FromTable(Operand),
    TablePart(Operand, u32),
}

#[derive(Clone, Copy)]
pub struct GenericArgList<'a> {
    pub slice: &'a [GenericArg],
}

impl<'a, level l> core::iter::Iterator<l> for GenericArgList<'a> {
    type Item = GenericArg;

    ghost next_gives = {
        λ before item after. Lift {0, l} (YieldsFirst before.slice.now item after.slice.now)
    };

    ghost remaining = {
        record {
            at_most = λ it. length it.slice.now;
            shrinks = λ before item after step _. specs.fewer_items step.lower;
        }
    };

    fn next(&mut self) -> Option<GenericArg> {
        let (first, rest) = self.slice.split_first()?;
        self.slice = rest;
        Some(*first)
    }
}

pub enum FunctionRef<'a> {
    Function(ItemId, GenericArgList<'a>),
    Method(GenericArg, ItemId, u32, GenericArgList<'a>),
    Indirect(Operand),
    IndirectC(Operand),
}

#[derive(Clone, Copy)]
pub enum ImplConstant {
    InStatic(ItemId),
    ConstParameter(u32),
    Forwarded(u32, ItemId, u32),
}

#[derive(Clone, Copy)]
pub struct ImplConstantList<'a> {
    pub slice: &'a [ImplConstant],
}

impl<'a, level l> core::iter::Iterator<l> for ImplConstantList<'a> {
    type Item = ImplConstant;

    ghost next_gives = {
        λ before item after. Lift {0, l} (YieldsFirst before.slice.now item after.slice.now)
    };

    ghost remaining = {
        record {
            at_most = λ it. length it.slice.now;
            shrinks = λ before item after step _. specs.fewer_items step.lower;
        }
    };

    fn next(&mut self) -> Option<ImplConstant> {
        let (first, rest) = self.slice.split_first()?;
        self.slice = rest;
        Some(*first)
    }
}

#[derive(Clone, Copy)]
pub struct ImplDecl<'a> {
    pub generics: u32,
    pub constants: ImplConstantList<'a>,
}

#[derive(Clone, Copy)]
pub enum Declaration<'a> {
    Impl(ImplDecl<'a>),
    Other,
}

#[derive(Clone, Copy)]
pub struct Layout {
    pub sz: u64,
    pub al: u64,
}

#[derive(Clone, Copy)]
pub struct TagInfo {
    pub off: u64,
    pub sz: u64,
}

impl TagInfo {
    pub fn offset(self) -> u64
        ensures { result ≡ self.off }
    {
        self.off
    }

    pub fn size(self) -> u64
        ensures { result ≡ self.sz }
    {
        self.sz
    }
}

#[derive(Drop)]
pub struct Shape {
    pub vc: u32,
    pub tag_info: TagInfo,
    pub untagged_opt: Option<u32>,
    pub tags: Vec<Option<u64>>,
}

impl Shape {
    pub fn variant_count(&self) -> u32
        ensures { result ≡ self.now.vc }
    {
        self.vc
    }

    pub fn tag(&self) -> TagInfo
        ensures { result ≡ self.now.tag_info }
    {
        self.tag_info
    }

    pub fn untagged(&self) -> Option<u32>
        ensures { result ≡ self.now.untagged_opt }
    {
        self.untagged_opt
    }

    pub fn tag_of_variant(&self, vi: u32) -> Option<u64>
        ensures { result ≡ specs.shape_tag_of self.now vi }
    {
        self.tags.get(vi as usize).copied().flatten()
    }
}

#[derive(Clone, Copy)]
pub enum View {
    Scalar(Ty),
    Witness(ItemId),
    Const(u64),
    Other,
}

#[derive(Clone, Copy)]
pub struct Environment<'b> {
    pub entries: &'b [Option<Concrete>],
}

impl<'b> Environment<'b> {
    pub fn lookup(&self, idx: u32) -> Result<Concrete, ()>
        ensures {
            elim (specs.env_lookup self.now idx) [
                | some c ↦ result ≡ Ok c
                | none ↦ result ≡ Err tt
            ]
        }
    {
        match self.entries.get(idx as usize).copied().flatten() {
            Some(c) => Ok(c),
            None => Err(()),
        }
    }
}

#[derive(Clone, Copy)]
pub struct MethodEntry<'b> {
    pub fn_id: ItemId,
    pub args: &'b [Concrete],
}

#[derive(Drop)]
pub struct Types<'b> {
    pub layouts: Vec<Option<Layout>>,
    pub views: Vec<View>,
    pub shapes: Vec<Option<Shape>>,
    pub decls: &'b [Option<Declaration<'b>>],
    pub wargs: &'b [u32],
    pub inst_envs: &'b [Option<Environment<'b>>],
    pub methods: &'b [Option<MethodEntry<'b>>],
}

impl<'b> Types<'b> {
    pub fn layout(&mut self, c: Concrete) -> Result<Layout, ()>
        ensures {
            (self.new ≡ self.old)
            × elim (specs.types_layout self.old c) [
                | some l ↦ result ≡ Ok l
                | none ↦ result ≡ Err tt
            ]
        }
    {
        match self.layouts.get(c.0 as usize).copied().flatten() {
            Some(l) => Ok(l),
            None => Err(()),
        }
    }

    pub fn view(&self, c: Concrete) -> View
        ensures { result ≡ specs.types_view self.now c }
    {
        self.views.get(c.0 as usize).copied().unwrap_or(View::Other)
    }

    pub fn try_shape(&self, c: Concrete) -> Option<&Shape>
        ensures {
            elim (specs.types_shape self.now c) [
                | some sh ↦ (r : RefValue Shape) × (result ≡ some r) × (r.now ≡ sh)
                | none ↦ result ≡ none
            ]
        }
    {
        match self.shapes.get(c.0 as usize) {
            Some(Some(sh)) => Some(sh),
            _ => None,
        }
    }

    pub fn declaration(&self, id: ItemId) -> Option<Declaration<'b>>
        ensures { result ≡ specs.types_decl self.now id }
    {
        self.decls.get(id.0 as usize).copied().flatten()
    }

    pub fn arguments_of(&self, c: Concrete) -> u32
        ensures { result ≡ specs.types_wargs self.now c }
    {
        self.wargs.get(c.0 as usize).copied().unwrap_or(0)
    }

    pub fn instantiate(&mut self, _generics: &u32, args: &u32) -> Result<Environment<'b>, ()>
        ensures {
            (self.new ≡ self.old)
            × elim (specs.types_inst self.old args.now) [
                | some e ↦ result ≡ Ok e
                | none ↦ result ≡ Err tt
            ]
        }
    {
        match self.inst_envs.get(*args as usize).copied().flatten() {
            Some(e) => Ok(e),
            None => Err(()),
        }
    }

    #[partial]
    pub fn method(&mut self, witness: Concrete, _trait_id: ItemId, _method_idx: u32) -> Result<(ItemId, Vec<Concrete>), ()>
        ensures {
            (self.new ≡ self.old)
            × elim (specs.types_method self.old witness) [
                | some me ↦ result ≡ Ok (me.fn_id, me.args.now)
                | none ↦ result ≡ Err tt
            ]
        }
    {
        match self.methods.get(witness.0 as usize).copied().flatten() {
            Some(me) => {
                let mut v = Vec::with_capacity(me.args.len());
                let mut i: usize = 0;
                while i < me.args.len() {
                    v.push(me.args[i]);
                    i = i.wrapping_add(1);
                }
                Ok((me.fn_id, v))
            }
            None => Err(()),
        }
    }
}

#[derive(Drop)]
pub struct ForeignAdapters {
    pub flags: Vec<bool>,
}

impl ForeignAdapters {
    pub fn contains_key(&self, k: &u64) -> bool
        ensures { result ≡ specs.has_foreign self.now k.now }
    {
        self.flags.get(*k as usize).copied().unwrap_or(false)
    }
}

#[derive(Drop)]
pub struct Interner {
    pub callees: Vec<(ItemId, Vec<Concrete>)>,
    pub descriptors: Vec<(ItemId, Vec<Concrete>)>,
}

impl Interner {
    pub fn intern_foreign(&mut self, id: ItemId) -> u64
        ensures { (self.new ≡ self.old) × (result ≡ id.field-0) }
    {
        id.0
    }

    pub fn intern_callee(&mut self, id: ItemId, args: Vec<Concrete>) -> u64
        ensures {
            (self.new.callees ≡ self.old.callees ++ [ (id, args) ])
            × (self.new.descriptors ≡ self.old.descriptors)
            × (result ≡ length self.old.callees)
        }
    {
        let r = self.callees.len() as u64;
        self.callees.push((id, args));
        r
    }

    pub fn intern_descriptor(&mut self, id: ItemId, args: Vec<Concrete>) -> u64
        ensures {
            (self.new.callees ≡ self.old.callees)
            × (self.new.descriptors ≡ self.old.descriptors ++ [ (id, args) ])
            × (result ≡ length self.old.descriptors)
        }
    {
        let r = self.descriptors.len() as u64;
        self.descriptors.push((id, args));
        r
    }

    pub fn intern_table(&mut self, c: Concrete) -> u64
        ensures { (self.new ≡ self.old) × (result ≡ c.field-0) }
    {
        c.0 as u64
    }

    pub fn note_static(&mut self, id: ItemId) -> ItemKey
        ensures { (self.new ≡ self.old) × (result ≡ record { kind = 4; id = id.field-0; extra = 0 }) }
    {
        ItemKey {
            kind: KIND_STATIC,
            id: id.0,
            extra: 0,
        }
    }
}

#[derive(Drop)]
struct FnCtx<'b> {
    types: Types<'b>,
    env: Environment<'b>,
    interner: Interner,
    foreign_adapters: ForeignAdapters,
    homes: Vec<Home>,
    b: CodeBuf,
}
'''.strip()

    source = "\n\n".join([
        "// Extracted verbatim from rattle/compiler/backend/arm64/src/{emit.rt,runtime.rt} (variant, callee, fnptr, read_constant helpers).",
        "#![total]",
        '#![targets("x86_64-linux")]',
        "use alloc::vec::Vec;",
        "use arm64_encoders::*;",
        "use arm64_buf::*;",
        "ghost { use Rattle.arm64_buf.specs as buf_specs };",
        "ghost { from Rattle.core.specs.Traits.Iterator use YieldsFirst };",
        "ghost { from RattleGenerated.Prelude use Err, Ok, Result };",
        "ghost { from Rattle.arm64_emit_helpers.types use Shape };",
        "ghost { from RattleOwnership.References use RefValue };",
        "ghost { from native.List use length };",
        "ghost { from std.List use ◌++◌ };",
        "ghost { from std.Option use none, some };",
        "ghost { from std.Path use ap };",
        boundary,
        rt_key_src,
        home_src,
        neg_off_src,
        "impl<'b> FnCtx<'b> {\n" + "\n\n".join(method_blocks) + "\n}",
    ]) + "\n"
    out_rt.write_text(source, encoding="utf-8")


def prove_crate(
    rattle: Path,
    crate_name: str,
    root_rt: Path,
    specs_dir: Path,
    proofs_dir: Path,
    cache_dir: Path,
    threads: int,
    need_alloc: bool = False,
    dep_ifaces: list[Path] = (),
    dep_contracts: list[Path] = (),
    emit_interface_and_contracts: bool = False,
    extra_args: list[str] = (),
    real: bool = False,
    extra_specs: list[Path] = (),
) -> tuple[Path | None, Path | None]:
    hashes_file, checked_dir, libs = ensure_logic(rattle, cache_dir, threads)
    logic_args = [
        "--checked-logic", str(checked_dir),
        "--logic-hashes", str(hashes_file),
        "--threads", str(threads),
        "--untracked",
    ]
    for n, p in libs:
        logic_args += ["--logic", f"{n}={p}"]

    if real:
        lib_crates, std_ifaces, std_contracts, real_ifaces, real_contracts, codegen = ensure_real_environment(
            rattle, cache_dir, logic_args, hashes_file
        )
        dep_ifaces = [*real_ifaces, *dep_ifaces]
        dep_contracts = [*real_contracts, *dep_contracts]
        cg_args = [x for p in codegen for x in ("--codegen-interface", str(p))]
    else:
        cg_args = []
        lib_crates, std_ifaces, std_contracts = ensure_stdlib(
            rattle, cache_dir, logic_args, hashes_file, need_alloc=need_alloc
        )
    all_ifaces = [*std_ifaces, *dep_ifaces]
    all_contracts = [*std_contracts, *dep_contracts]

    work = cache_dir / "work" / crate_name
    work.mkdir(parents=True, exist_ok=True)
    thm = work / f"{crate_name}.theorem"
    typed = work / f"{crate_name}.typing"

    spec_args = []
    spec_antt_args = []
    for f in sorted(specs_dir.rglob("*.antt")):
        rel = f.relative_to(specs_dir)
        spec_args += ["--spec", f"{rel}={f}"]
        spec_antt_args += ["--antt", f"{rel}={f}"]
    for extra in extra_specs:
        for f in sorted(extra.rglob("*.antt")):
            spec_args += ["--spec", f"{f.relative_to(extra)}={f}"]
            spec_antt_args += ["--antt", f"{f.relative_to(extra)}={f}"]
    proof_args = []
    for f in sorted(proofs_dir.rglob("*.antt")):
        proof_args += ["--antt", f"{f.relative_to(proofs_dir)}={f}"]

    dep_iface_args = [x for p in all_ifaces for x in ("--interface", str(p))]
    dep_ctr_args = [x for p in all_contracts for x in ("--contracts", str(p))]

    t0 = time.monotonic()
    cmd_thm = [
        str(rattle), "theorem",
        "--crate-name", crate_name,
        "--output", str(thm),
        "--library-crates", lib_crates,
        *dep_iface_args,
        *dep_ctr_args,
        *cg_args,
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
        "--library-crates", lib_crates,
        *dep_ctr_args,
        *logic_args,
        str(thm),
    ]
    res2 = subprocess.run(cmd_typ, cwd=RATTLE_DIR)
    if res2.returncode != 0:
        print(f"[stage2] `{crate_name}` typing FAILED (exit {res2.returncode})", flush=True)
        raise SystemExit(res2.returncode)
    print(f"[stage2] `{crate_name}` typing PASSED in {time.monotonic() - t1:.1f}s", flush=True)

    out_iface = None
    out_ctr = None
    if emit_interface_and_contracts:
        out_iface = work / f"{crate_name}.interface"
        out_ctr = work / f"{crate_name}.contracts"
        subprocess.run(
            [
                str(rattle), "interface",
                "--crate-name", crate_name,
                "--output", str(out_iface),
                "--library-crates", lib_crates,
                *dep_iface_args,
                *cg_args,
                str(root_rt),
            ],
            cwd=RATTLE_DIR,
            check=True,
        )
        subprocess.run(
            [
                str(rattle), "contracts",
                "--crate-name", crate_name,
                "--output", str(out_ctr),
                "--library-crates", lib_crates,
                *dep_iface_args,
                *dep_ctr_args,
                *cg_args,
                *logic_args,
                *spec_antt_args,
                str(root_rt),
            ],
            cwd=RATTLE_DIR,
            check=True,
        )
        print(f"[stage2] `{crate_name}` interface + contracts built", flush=True)

    return out_iface, out_ctr


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 2 ARM64 backend proof driver")
    ap.add_argument("--rattle", type=Path, default=Path("/Users/xymoxy/.gemini/antigravity/scratch/rattle/build/rattle"))
    ap.add_argument("--cache", type=Path, default=Path("/tmp/arm64-stage2-cache"))
    ap.add_argument("-j", "--threads", type=int, default=8)
    ap.add_argument("--only", default=None, help="Prove only functions with this prefix")
    ap.add_argument("target", nargs="?", default="all", choices=["access", "encoders", "buf", "emit_frame", "emit_helpers", "real_crates", "ops", "all"])
    args = ap.parse_args()

    extra = ["--only", args.only] if args.only else []
    gen = args.cache / "gen"
    gen.mkdir(parents=True, exist_ok=True)
    rattle = args.rattle.resolve()
    cache = args.cache.resolve()

    if args.target == "real_crates":
        hashes_file, checked_dir, libs = ensure_logic(rattle, cache, args.threads)
        logic_args = ["--checked-logic", str(checked_dir), "--logic-hashes", str(hashes_file), "--threads", str(args.threads), "--untracked"]
        for n, p in libs:
            logic_args += ["--logic", f"{n}={p}"]
        ensure_real_crates(REAL_CRATES, rattle, cache, logic_args, hashes_file)
        return

    if args.target in ("access", "all"):
        out_rt = gen / "access.rt"
        build_access_source(out_rt)
        prove_crate(
            rattle, "arm64_access", out_rt,
            HERE / "access/specs", HERE / "access/proofs",
            cache, args.threads, extra_args=extra,
        )

    enc_iface: Path | None = None
    enc_ctr: Path | None = None
    if args.target in ("encoders", "buf", "emit_frame", "emit_helpers", "ops", "all"):
        out_rt = gen / "encoders.rt"
        build_encoders_source(out_rt)
        enc_only = extra if args.target == "encoders" else []
        enc_iface = cache / "work/arm64_encoders/arm64_encoders.interface"
        enc_ctr = cache / "work/arm64_encoders/arm64_encoders.contracts"
        hashes_file = cache / "arm64_logic.hashes"
        stale = (
            not (enc_iface.exists() and enc_ctr.exists())
            or (hashes_file.exists() and enc_ctr.stat().st_mtime_ns < hashes_file.stat().st_mtime_ns)
        )
        if args.target in ("encoders", "all") or stale:
            enc_iface, enc_ctr = prove_crate(
                rattle, "arm64_encoders", out_rt,
                HERE / "encoders/specs", HERE / "encoders/proofs",
                cache, args.threads,
                emit_interface_and_contracts=(not enc_only),
                extra_args=enc_only,
            )

    buf_iface: Path | None = None
    buf_ctr: Path | None = None
    if args.target in ("buf", "emit_frame", "emit_helpers", "ops", "all"):
        assert enc_iface is not None and enc_ctr is not None
        out_rt = gen / "buf.rt"
        build_buf_source(out_rt)
        buf_only = extra if args.target == "buf" else []
        buf_iface = cache / "work/arm64_buf/arm64_buf.interface"
        buf_ctr = cache / "work/arm64_buf/arm64_buf.contracts"
        hashes_file = cache / "arm64_logic.hashes"
        stale = (
            not (buf_iface.exists() and buf_ctr.exists())
            or (hashes_file.exists() and buf_ctr.stat().st_mtime_ns < hashes_file.stat().st_mtime_ns)
            or (enc_ctr.stat().st_mtime_ns > buf_ctr.stat().st_mtime_ns)
        )
        if args.target in ("buf", "all") or stale:
            buf_iface, buf_ctr = prove_crate(
                rattle, "arm64_buf", out_rt,
                HERE / "buf/specs", HERE / "buf/proofs",
                cache, args.threads,
                need_alloc=True,
                dep_ifaces=[enc_iface],
                dep_contracts=[enc_ctr],
                emit_interface_and_contracts=(not buf_only),
                extra_args=buf_only,
            )

    if args.target in ("emit_frame", "all"):
        assert enc_iface is not None and enc_ctr is not None
        assert buf_iface is not None and buf_ctr is not None
        out_rt = gen / "emit_frame.rt"
        build_emit_frame_source(out_rt)
        prove_crate(
            rattle, "arm64_emit_frame", out_rt,
            HERE / "emit_frame/specs", HERE / "emit_frame/proofs",
            cache, args.threads,
            need_alloc=True,
            dep_ifaces=[enc_iface, buf_iface],
            dep_contracts=[enc_ctr, buf_ctr],
            emit_interface_and_contracts=(args.only is None),
            extra_args=extra,
            real=True,
            extra_specs=[HERE / "real_types/specs"],
        )

    if args.target in ("emit_helpers", "all"):
        assert enc_iface is not None and enc_ctr is not None
        assert buf_iface is not None and buf_ctr is not None
        out_rt = gen / "emit_helpers.rt"
        build_emit_helpers_source(out_rt)
        prove_crate(
            rattle, "arm64_emit_helpers", out_rt,
            HERE / "emit_helpers/specs", HERE / "emit_helpers/proofs",
            cache, args.threads,
            need_alloc=True,
            dep_ifaces=[enc_iface, buf_iface],
            dep_contracts=[enc_ctr, buf_ctr],
            emit_interface_and_contracts=(args.only is None),
            extra_args=extra,
        )


    if args.target in ("ops", "all"):
        assert enc_iface is not None and enc_ctr is not None
        assert buf_iface is not None and buf_ctr is not None
        out_rt = gen / "ops.rt"
        MIR_SRC = RATTLE_DIR / "compiler/mir/src"
        out_rt.write_text(ops_build.ops_source(ARM64_SRC, MIR_SRC), encoding="utf-8")
        (HERE / "ops/specs/Meaning.antt").write_text(ops_build.meaning_spec(MIR_SRC), encoding="utf-8")
        (HERE / "ops/specs/Bridge.antt").write_text(ops_build.bridge_spec(), encoding="utf-8")
        (HERE / "ops/proofs/Binary.antt").write_text(ops_build.binary_proof(), encoding="utf-8")
        prove_crate(
            rattle, "arm64_ops", out_rt,
            HERE / "ops/specs", HERE / "ops/proofs",
            cache, args.threads,
            need_alloc=True,
            dep_ifaces=[enc_iface, buf_iface],
            dep_contracts=[enc_ctr, buf_ctr],
            emit_interface_and_contracts=(args.only is None),
            extra_args=extra,
        )


if __name__ == "__main__":
    main()
