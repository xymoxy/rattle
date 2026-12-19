# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The proofs for the atomic operations, with other threads at work between any two instructions."""

import re
from pathlib import Path

from instructions import desc, f
from proofs import BITS, write_module

W64 = "% 2 ^ 64"
KINDS = {0x08DFFC00: "ldar", 0x085FFC00: "ldaxr", 0x089FFC00: "stlr"}


def words_list(ws):
    return "[ " + ", ".join(f"0x{w:08x}" for w in ws) + " ]"


def kind(w):
    """What an atomic instruction is, with its size in bytes, and the registers it uses."""
    size, plain = 1 << (w >> 30), w & 0x3FFFFFFF
    rt, rs = f(w, 0, 5), f(w, 16, 5)
    if plain & ~0x3FF in KINDS:
        return KINDS[plain & ~0x3FF], size, rt, rs
    for base, name in ((0x0800FC00, "stlxr"), (0x08A0FC00 | 0x00400000, "casal"), (0x38E08000, "swpal"), (0x38E00000, "ldaddal")):
        if plain & ~0x1F03FF == base:
            return name, size, rt, rs
    return None


def step_lemma(w):
    """What one atomic instruction does, for an aligned address that is `address`."""
    name, size, rt, rs = kind(w)
    bits, reg = 8 * size, 64 if size == 8 else 32
    read = f"read_le {size} cpu.bytes address"
    rights = {"ldar": "reads", "ldaxr": "reads", "stlr": "writes", "stlxr": "writes"}.get(name, "updates")
    got = f"put {rt} ({read} % 2 ^ {reg}) cpu"
    low = lambda r: f"x cpu {r} {W64} % 2 ^ {bits}"
    after = {
        "ldar": got,
        "ldaxr": f"watch address {size} ({got})",
        "stlr": f"leave (write_le {size} (x cpu {rt} {W64} % 2 ^ {reg}) address cpu.bytes) (skip cpu)",
        "swpal": f"leave (write_le {size} ({low(rs)} % 2 ^ {bits}) address cpu.bytes) ({got})",
        "ldaddal": f"leave (write_le {size} (({read} + {low(rs)}) % 2 ^ {bits}) address cpu.bytes) ({got})",
        "casal": f"leave (cond (eqb ({read}) ({low(rs)})) (write_le {size} ({low(rt)}) address cpu.bytes) cpu.bytes) (put {rs} ({read} % 2 ^ {reg}) cpu)",
    }
    head = (f"(cpu : Cpu Registers) (address : ℕ) → x cpu 1 {W64} ≡ address → address % {size} ≡ 0")
    if name == "stlxr":
        win = f"leave (write_le {size} (x cpu {rt} {W64} % 2 ^ {reg}) address cpu.bytes) (tried 0 cpu)"
        run = f"run_word (atomic (writes (range address {size}))) 0x{w:08x} cpu"
        s = (f"-- {name}, if the monitor is set\npub wins_{w:08x} : {head}\n"
             f"    → cpu.registers.exclusive ≡ some (record {{ address = address; size = {size} }})\n    → {run} ≡ some ({win})\n"
             f"wins_{w:08x} cpu address here aligned monitor = rw monitor (grind_qf only (here, aligned))\n\n")
        return s + (f"-- {name}, if it is not\npub loses_{w:08x} : {head}\n    → cpu.registers.exclusive ≡ none\n    → {run} ≡ some (tried 1 cpu)\n"
                    f"loses_{w:08x} cpu address here aligned monitor = rw monitor (grind_qf only (here, aligned))\n")
    return (f"-- {name}\npub does_{w:08x} : {head}\n"
            f"    → run_word (atomic ({rights} (range address {size}))) 0x{w:08x} cpu ≡ some ({after[name]})\n"
            f"does_{w:08x} cpu address here aligned = grind_qf only (here, aligned)\n")


def write_steps(words):
    used = sorted({w for (op, _), ws in words.items() if op.startswith("atomic") for w in ws if kind(w)}, key=lambda w: (kind(w)[0], w))
    text = "-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n\n"
    text += "-- What each atomic instruction that the emitter gives does.\n-- Written by `extract/extract.py` from the words that the emitter gave.\n\n"
    text += """from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌^◌
from Arm64Ops.Atomic use leave, tried, unwatch, watch
from Arm64Ops.Run use put, run_word, skip, x
from RattleArm64.Step use Registers
from RattleArm64.Words use read_le, write_le
from RattleFunction.Processor use Cpu, Rights, atomic, reads, updates, writes
from RattleLanguage.Bytes use range
from native.Bool use eqb
from std.Bool use cond
from std.Option use none, some
from std.Path use refl, ◌≡◌

"""
    text += "\n".join(step_lemma(w) for w in used)
    text += "\n-- clrex\npub does_d5033f5f : (r : Rights) (cpu : Cpu Registers) → run_word r 0xd5033f5f cpu ≡ some (unwatch (skip cpu))\ndoes_d5033f5f r cpu = refl\n"
    Path("src/AtomicInstructions.antt").write_text(text)


class Walk:
    """Writes the proof from one state on. `start` is the state before the operation, and `cpu` the one
    before the round of the loop that the walk is in. Both have the address in X1."""

    def __init__(self, ws, size, loop, finish, retry, decide, facts):
        self.ws, self.size, self.loop = ws, size, loop
        self.finish, self.retry, self.decide, self.facts = finish, retry, decide, facts
        self.k = 0

    def there(self, s):
        # X1 hasn't changed since `cpu`, which `same_place` is about.
        return "same_place"

    def go(self, i, s, n, seen, guard, env):
        """The proof for the state `s`, with `p<s>` its place, at instruction i."""
        ws, size = self.ws, self.size
        if i == len(ws):
            return self.finish(s, n, seen, env)
        if i == self.loop and env.get("round"):
            return self.retry(s, n, seen, env)
        w = ws[i]
        self.k += 1
        k = self.k
        c, m, word = f"c{k}", f"m{k}", f"0x{w:08x}"
        found = f"(fetch_at code {i} {word} refl p_{s})"
        pre = "".join(f"    let {name} : {what} = {why} in\n" for name, what, why in self.facts(i, s, env))

        def then(j, state, next_seen, g, note=None, binders=""):
            """After a step: other threads work, and then the walk goes on at j from `state`."""
            e = dict(env)
            e.update(note or {})
            e["round"] = True
            text = f"λ {binders}n{k} less{k} b{k} e{k} w{k}.\n    let {m} = others b{k} e{k} ({state}) in\n"
            text += f"    let p_{m} : {m}.registers.pc ≡ trunc 64 (start.registers.pc + 4 * {j}) = omega only p_{s} in\n"
            if g:
                text += f"    let g_{m} = {g} in\n"
            return text + self.go(j, m, f"n{k}", next_seen, f"g_{m}" if g else None, e)

        kept = lambda to: f"still (passes {{before = {s}}} {{after = {to}}} refl refl {guard}) w{k}" if guard else None
        atom = kind(w)
        address = "address"
        if atom:
            name, _, rt, rs = atom
            read = f"read_le {size} {s}.bytes {address}"
            reg = 64 if size == 8 else 32
            env = dict(env)
            if name in ("ldar", "ldaxr"):
                env["old"] = f"({read})"
                env["read_at"] = s
                got = f"put {rt} ({read} % 2 ^ {reg}) {s}"
                if name == "ldaxr":
                    got = f"watch {address} {size} ({got})"
                g = f"still (guarded {{size = {size}}} {{address = {address}}} {{old = {read}}} {{cpu = {c}}} refl refl) w{k}" if name == "ldaxr" else None
                return (pre + f"    let {c} = {got} in\n    look {word} {c} {found} refl (does_{w:08x} {s} {address} same_place aligned) refl {seen[1]} ("
                        + then(i + 1, c, (f"(saw ({read}))", "refl"), g) + ")")
            if name == "stlr":
                new = f"(x {s} {rt} {W64} % 2 ^ {reg})"
                env["new"] = new
                got = f"leave (write_le {size} {new} {address} {s}.bytes) (skip {s})"
                return (pre + f"    let {c} = {got} in\n    put_there {word} {new} {c} {found} refl (does_{w:08x} {s} {address} same_place aligned) refl {seen[1]} ("
                        + then(i + 1, c, (f"(wrote ({read}) {new})", None), None) + ")")
            low = lambda r: f"(x {s} {r} {W64} % 2 ^ {8 * size})"
            if name in ("swpal", "ldaddal"):
                new = f"({low(rs)} % 2 ^ {8 * size})" if name == "swpal" else f"((({read}) + {low(rs)}) % 2 ^ {8 * size})"
                env.update(new=new, old=f"({read})")
                got = f"leave (write_le {size} {new} {address} {s}.bytes) (put {rt} ({read} % 2 ^ {reg}) {s})"
                return (pre + f"    let {c} = {got} in\n    change {word} {new} true {c} {found} refl (does_{w:08x} {s} {address} same_place aligned) refl {seen[1]} ("
                        + then(i + 1, c, (f"(wrote ({read}) {new})", None), None) + ")")
            if name == "casal":
                test, new = f"(eqb ({read}) {low(rs)})", low(rt)
                env.update(new=new, old=f"({read})", test=f"t{k}", at=s)
                got = f"leave (cond {test} (write_le {size} {new} {address} {s}.bytes) {s}.bytes) (put {rs} ({read} % 2 ^ {reg}) {s})"
                return (pre + f"    let {c} = {got} in\n    change_if {word} {new} {test} {c} {found} refl (does_{w:08x} {s} {address} same_place aligned) refl {seen[1]} ("
                        + then(i + 1, c, (f"(wrote ({read}) {new})", None), None, {"won": True}, f"t{k} ") + ") ("
                        + then(i + 1, c, (f"(saw ({read}))", "refl"), None, {"won": False}, f"t{k} ") + ")")
            if name == "stlxr":
                new = f"(x {s} {rt} {W64} % 2 ^ {reg})"
                env["new"] = new
                win, lose = f"leave (write_le {size} {new} {address} {s}.bytes) (tried 0 {s})", f"tried 1 {s}"
                return (pre + f"    attempt_guarded {word} {new} {env['old']} _ ({win}) ({lose}) {found} refl (λ after is. is)\n"
                        f"      (wins_{w:08x} {s} {address} same_place aligned) (loses_{w:08x} {s} {address} same_place aligned) refl refl refl refl {seen[1]} {guard} ("
                        + then(i + 1, win, (f"(wrote ({read}) {new})", None), None, {"won": True, "wrote_at": s}, "holds ") + ") ("
                        + then(i + 1, lose, seen, None, {"won": False}) + ")")
        if w == 0xD5033F5F:
            return (pre + f"    let {c} = unwatch (skip {s}) in\n    calm {word} {c} {found} refl (does_{w:08x} (atomic (reads (range {address} {size}))) {s}) refl ("
                    + then(i + 1, c, seen, None) + ")")
        k_, v = desc(w)
        rights = f"(atomic (reads (range {address} {size})))"
        if k_ in ("cb", "bcond", "b"):
            flag = re.match(r"jump (\(.*\)|true) (\d+) cpu$", v)
            test, off = re.sub(r"\bcpu\b", s, flag.group(1)), int(flag.group(2))
            away = i + (off if off < 2**63 else off - 2**64)

            def arm(t, why):
                ran = f"(does_{w:08x} {rights} {s} ∙ ap (λ t. some (jump t {off} {s})) {why})" if k_ != "b" else f"(does_{w:08x} {rights} {s})"
                state = f"jump {str(t).lower()} {off} {s}"
                e = {f"at{i}": t}
                return (f"    let {c} = {state} in\n    calm {word} {c} {found} refl {ran} refl ("
                        + then(away if t else i + 1, c, seen, kept(c), e) + ")")
            if k_ == "b":
                return pre + arm(True, None)
            way = self.decide(i, s, env, test)
            if way is None:
                yes = arm(True, f"at{i}")
                self.k = k
                no = arm(False, f"at{i}")
                return pre + f"    by_cases {test} (λ at{i}.\n{yes}) (λ at{i}.\n{no})"
            return pre + f"    let way{k} : {test} ≡ {str(way[0]).lower()} = {way[1]} in\n" + arm(way[0], f"way{k}")
        got = re.sub(r"\bcpu\b", s, v)
        return (pre + f"    let {c} = {got} in\n    calm {word} {c} {found} refl (does_{w:08x} {rights} {s}) refl ("
                + then(i + 1, c, seen, kept(c)) + ")")


def at_end(count, s):
    return (f"left_at (holds_on {{after = {s}}} at p_{s} refl refl (λ k other. grind_qf only other) refl refl refl refl refl)")


def write_atomics(W):
    write_steps(W)
    out = []
    head = "image start low code aligned held n"

    def single(name, statement, ws, size, result):
        """An operation that is one instruction."""
        walk = Walk(ws, size, None, lambda s, n, seen, env: f"    ended ({result(s, env)}, {at_end(len(ws), s)})", None, None, lambda i, s, env: [])
        body = walk.go(0, "start", "n", ("fresh", "refl"), None, {})
        out.append(f"pub {name} : {statement} {words_list(ws)}\n{name} {head} =\n    let address = x start 1 {W64} in\n"
                   f"    let same_place : x start 1 {W64} ≡ address = refl in\n    let at = at_start start low in\n    let p_start = at.there in\n{body}\n")

    def loop(name, statement, ws, size, at, result, retry_facts, decide, facts, first="fresh", binders="", carried=()):
        """An operation that goes round a loop from instruction `at` on. `carried` are facts that each round needs."""
        params = "".join(f" → ({n} : {t.replace('CPU', 'cpu')})" for n, t in carried)
        names = "".join(f" {n}" for n, _ in carried)
        address = f"(x start 1 {W64})"
        end = f"(λ seen after. {result[0]} × Left (length {{A = ℕ}} {words_list(ws)}) start after)"
        goal = f"Within image {size} {address} {end} n seen cpu"

        def finish(s, n, seen, env):
            return f"    ended ({result[1](s, env)}, {at_end(len(ws), s)})"

        def again(s, n, seen, env):
            on = f"(holds_on {{after = {s}}} at p_{s} refl refl (λ k other. grind_qf only other) refl refl refl refl refl)"
            chain = ", ".join(f"less{j}" for j in env_chain(env, n))
            return (f"    {name}_loop{binders_used} image start low code aligned fuel {n} (omega only (few, {chain})) {s} {seen[0]} {seen[1]} {on}"
                    + "".join(f" {t}" for t in retry_facts(s, env)))

        def env_chain(env, n):
            # every step from the start of the round to here took one off
            return env["steps"]
        binders_used = "".join(f" {b}" for b in re.findall(r"\((\w+) :", binders))

        class Counting(Walk):
            def go(self, i, s, n, seen, guard, env):
                env = dict(env)
                if s.startswith("m"):
                    env["steps"] = env.get("steps", []) + [int(s[1:])]
                return super().go(i, s, n, seen, guard, env)
        walk = Counting(ws, size, at, finish, again, decide, facts)
        body = walk.go(at, "cpu", "n", ("seen", "may_still"), None, {})
        out.append(
            f"{name}_loop : {binders}(image : Image) (start : Cpu Registers) → start.registers.pc < 2 ^ 64\n"
            f"    → Loaded image start.registers.pc {words_list(ws)} → x start 1 {W64} % {size} ≡ 0\n"
            f"    → (fuel n : ℕ) → n ≤ fuel → (cpu : Cpu Registers) (seen : Seen) → may_write seen ≡ true → Holding {at} start cpu{params}\n"
            f"    → {goal}\n"
            f"{name}_loop{binders_used} image start low code aligned zero n few cpu seen may_still at{names} = no_steps few\n"
            f"{name}_loop{binders_used} image start low code aligned (suc fuel) n few cpu seen may_still at{names} =\n"
            f"    let address = x start 1 {W64} in\n    let same_place : x cpu 1 {W64} ≡ address = ap (λ r. r {W64}) at.address in\n"
            f"    let p_cpu = at.there in\n{body}\n")
        if at == 0:
            enter = f"    {name}_loop{binders_used} image start low code aligned n n omega start fresh refl (at_start start low)" + "".join(f" {t}" for t in retry_facts("start", {}))
        else:
            def into(s, n, seen, env):
                on = f"(holds_on {{after = {s}}} at p_{s} refl refl (λ k other. grind_qf only other) refl refl refl refl refl)"
                return f"    {name}_loop{binders_used} image start low code aligned {n} {n} omega {s} {seen[0]} {seen[1]} {on}" + "".join(f" {t}" for t in retry_facts(s, env))
            walk = Walk(ws, size, at, None, into, None, lambda i, s, env: [])
            enter = (f"    let address = x start 1 {W64} in\n    let same_place : x start 1 {W64} ≡ address = refl in\n"
                     f"    let at = at_start start low in\n    let p_start = at.there in\n" + walk.go(0, "start", "n", ("fresh", "refl"), None, {}))
        call = "b fit " if binders else ""
        out.append(f"pub {name} : {statement} {words_list(ws)}\n{name} {call}{head} =\n{enter}\n")

    for t, size in (("a8", 1), ("a16", 2), ("a32", 4), ("a64", 8)):
        bits = 8 * size
        small = lambda env, s: f"read-lt {size} {env['read_at']}.bytes address"
        single(f"load_{t}", f"CorrectLoad {size}", W["atomic_load", t], size,
               lambda s, env: f"ap saw (omega only (read-lt {size} start.bytes address))")
        single(f"store_{t}", f"CorrectStore {size}", W["atomic_store", t], size,
               lambda s, env: f"({env['old_there']}, {env['new']}, refl, omega)" if "old_there" in env else f"(read_le {size} start.bytes address, {env['new']}, refl, omega)")
        single(f"swap_lse_{t}", f"CorrectSwap {size}", W["atomic_swap:lse", t], size,
               lambda s, env: f"({env['new']}, ap (λ o. wrote o {env['new']}) (omega only (read-lt {size} start.bytes address)), omega)")
        single(f"exchange_lse_{t}", f"CorrectExchange {size}", W["atomic_cas:lse", t], size,
               lambda s, env: (f"inl ({env['new']}, ap (λ o. wrote o {env['new']}) (omega only (read-lt {size} start.bytes address)), omega,"
                               f" grind_qf only ({env['test']}, read-lt {size} start.bytes address))" if env["won"] else
                               f"inr (ap saw (omega only (read-lt {size} start.bytes address)),"
                               f" λ same. std.Bool.false≢true (grind_qf only ({env['test']}, read-lt {size} start.bytes address, same)))"))
        # ---- load and store exclusive
        swap_result = (f"((new : ℕ) × (seen ≡ wrote (x after 0) new) × (new % 2 ^ {bits} ≡ x start 2 % 2 ^ {bits}))",
                       lambda s, env: f"({env['new']}, ap (λ o. wrote o {env['new']}) (omega only (holds, {small(env, s)})), omega only at.operand)")
        failed = lambda i, s, env, test: (not env["won"], "refl")
        loop(f"swap_exclusive_{t}", f"CorrectSwap {size}", W["atomic_swap:llsc", t], size, 0, swap_result, lambda s, env: [], failed, lambda i, s, env: [])
        ws = W["atomic_cas:llsc", t]
        expected = f"x start 0 % 2 ^ {bits}"
        result = (f"(((new : ℕ) × (seen ≡ wrote (x after 0) new) × (new % 2 ^ {bits} ≡ x start 2 % 2 ^ {bits}) × (x after 0 ≡ {expected}))"
                  f" ⊎ ((seen ≡ saw (x after 0)) × (x after 0 ≡ {expected} → ⊥)))",
                  lambda s, env: (f"inl ({env['new']}, ap (λ o. wrote o {env['new']}) (omega only (holds, {small(env, s)})), omega only at.operand,"
                                  f" grind_qf only (at3, wanted, {small(env, s)}))" if env.get("won") else
                                  f"inr (ap saw (omega only ({small(env, s)})), λ same. std.Bool.false≢true (grind_qf only (at3, wanted, same, {small(env, s)})))"))
        loop(f"exchange_exclusive_{t}", f"CorrectExchange {size}", ws, size, 1, result, lambda s, env: ["omega"] if not env.get("round_2") else ["wanted"],
             lambda i, s, env, test: None if i == 3 else (not env["won"], "refl"), lambda i, s, env: [],
             carried=(("wanted", f"x CPU 3 ≡ {expected}"),))

    names = {"add": "(S.add wrapping)", "sub": "(S.sub wrapping)", "and": "S.bit_and", "or": "S.bit_or", "xor": "S.bit_xor", "nand": "S.bit_nand",
             "min": "(S.min strict)", "max": "(S.max strict)"}
    for o, op in names.items():
        for t, w in BITS.items():
            size = w // 8
            result_type = (f"((new : ℕ) × (r : ℤ) × (seen ≡ wrote (x after 0) new)"
                           f" × (int_binary {op} {t} (from_bits {t} (x after 0)) b ≡ some (int {t} r)) × (new % 2 ^ width {t} ≡ to_bits {t} r))")
            for way in ("lse", "llsc"):
                ws = W[f"atomic_fetch_{o}:{way}", t]
                name = f"fetch_{o}_{'lse' if way == 'lse' else 'exclusive'}_{t}"
                statement = f"CorrectFetch {op} {t}"
                if len(ws) == 1:
                    found = f"(read_le {size} start.bytes address)"
                    walk_result = lambda s, env: (
                        f"fetched {op} {t} b {found} {env['new']} {env['new']} {found} (x {s} 0)"
                        f" (gives_add {t} {found} (x start 2) b {env['new']} held omega) refl"
                        f" (omega only (read-lt {size} start.bytes address)) (omega only (read-lt {size} start.bytes address))")
                    walk = Walk(ws, size, None, lambda s, n, seen, env: f"    ended ({walk_result(s, env)}, {at_end(1, s)})", None, None, lambda i, s, env: [])
                    body = walk.go(0, "start", "n", ("fresh", "refl"), None, {})
                    out.append(f"pub {name} : {statement} {words_list(ws)}\n{name} b fit {head} =\n    let address = x start 1 {W64} in\n"
                               f"    let same_place : x start 1 {W64} ≡ address = refl in\n    let at = at_start start low in\n    let p_start = at.there in\n{body}\n")
                    continue
                old_reg = 3 if way == "lse" else 0
                done_at = next(i for i, word in enumerate(ws) if (kind(word) or ("",))[0] in ("casal", "stlxr")) - (1 if way == "lse" else 0)

                def facts(i, s, env, o=o, t=t, w=w, op=op, old_reg=old_reg, done_at=done_at):
                    if i != done_at:
                        return []
                    old, two, new = f"(x {s} {old_reg} {W64})", f"(x {s} 2 {W64})", f"(x {s} 4)"
                    right = f"(omega only (held, at.operand))"
                    if o in ("add", "sub", "and", "or", "xor", "nand"):
                        return [("gives", f"Gives {op} {t} {old} b {new}", f"gives_{o} {t} {old} {two} b {new} {right} omega")]
                    old, two = f"(x {s} {old_reg})", f"(x {s} 2)"
                    s_, a = t[0] == "i", f"(from_bits {t} ({old} % 2 ^ {w}))"
                    i9, i10 = f"(x {s} 9)", f"(x {s} 10)"
                    cc = {("min", True): "lt", ("min", False): "cc", ("max", True): "gt", ("max", False): "hi"}[o, s_]
                    test = f"ltb_ℤ {a} b" if o == "min" else f"ltb_ℤ b {a}"
                    fa, fb = ("fit_a", "fit") if w == 64 else (f"(wide_{t} {a} fit_a)", f"(wide_{t} b fit)")
                    law = {"lt": f"is_lt {a} b {fa} {fb}", "gt": f"is_gt {a} b {fa} {fb}", "hi": f"is_hi {a} b {fa} {fb}",
                           "cc": f"is_cc (compared (word_of {a}) (word_of b)) ∙ ap not (is_cs {a} b {fa} {fb}) ∙ ap not (not_ltb {a} b) ∙ sym (not_not (ltb_ℤ {a} b))"}[cc]
                    flag = f"cond_holds {cc} (compared ({i9} {W64}) ({i10} {W64}))"
                    return [
                        ("fit_a", f"fits {t} {a} ≡ true", f"fits-from_bits {t} ({old} % 2 ^ {w}) omega"),
                        ("wide_9", f"{i9} {W64} ≡ word_of {a}", f"widened_{t} {old} {a} ({i9} {W64}) fit_a (low_old {t} {old} {two} b {new} {right}) refl"),
                        ("wide_10", f"{i10} {W64} ≡ word_of b", f"widened_{t} {two} b ({i10} {W64}) fit {right} refl"),
                        ("chosen", f"{flag} ≡ {test}", f"ap₂ (λ m n. cond_holds {cc} (compared m n)) wide_9 wide_10 ∙ {law}"),
                        ("gives", f"Gives {op} {t} {old} b {new}",
                         f"gives_{o} {t} {old} {two} b {new} {right} {i9} {i10} (low_operand_{w} {i9} {a} wide_9) (low_operand_{w} {i10} b wide_10)"
                         f" (picked {w} ({flag}) ({test}) {new} {i9} {i10} chosen omega)"),
                    ]
                # `Gives` is about the whole register for these two, and about its 64 bits for the others.
                raw = "" if o in ("min", "max") else f" {W64}"
                if way == "llsc":
                    end = (result_type, lambda s, env, o=o, t=t, w=w, op=op, size=size, raw=raw: (
                        f"fetched {op} {t} b (x {env['wrote_at']} 0{raw}) {env['new']} (x {env['wrote_at']} 4) (read_le {size} {env['wrote_at']}.bytes address) (x {s} 0) gives omega"
                        f" (omega only (read-lt {size} {env['read_at']}.bytes address)) (omega only (holds, read-lt {size} {env['read_at']}.bytes address))"))
                    loop(name, statement, ws, size, 0, end, lambda s, env: ["fit", "held"], lambda i, s, env, test: (not env["won"], "refl"), facts,
                         binders="(b : ℤ) → ", carried=(("fit", f"fits {t} b ≡ true"), ("held", f"Holds {t} (x start 2) b")))
                else:
                    end = (result_type, lambda s, env, o=o, t=t, w=w, op=op, size=size, raw=raw: (
                        f"fetched {op} {t} b (x {env['at']} 3{raw}) {env['new']} (x {env['at']} 4) {env['old']} (x {s} 0) gives omega"
                        f" (grind_qf only ({env['test']}, read-lt {size} {env['at']}.bytes address)) (grind_qf only ({env['test']}, read-lt {size} {env['at']}.bytes address))"))

                    def decide(i, s, env, test, size=size):
                        want = "grind_qf only" if env["won"] else "grind_qf only"
                        return (not env["won"], f"{want} ({env['test']}, read-lt {size} {env['at']}.bytes address)")
                    loop(name, statement, ws, size, 1, end, lambda s, env: ["fit", "held"], decide, facts,
                         binders="(b : ℤ) → ", carried=(("fit", f"fits {t} b ≡ true"), ("held", f"Holds {t} (x start 2) b")))
    write_module("Atomics", "Atomic operations.", out, uses=["RattleLanguage.Syntax as S"])
    return ["AtomicInstructions", "Atomics"]
