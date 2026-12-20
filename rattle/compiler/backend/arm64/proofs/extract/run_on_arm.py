#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs the emitted words on a real ARM64 processor and compares the results with the language's rules.

usage: extract.py RATTLE_DIR RATTLE_BINARY --words > words.txt
       run_on_arm.py words.txt

This tests what the proofs assume: that the processor does what the model says. It also runs the few
operations that the model can't say anything about, which have no proof. The expected results are worked
out here, with whole numbers and fractions, and not with the processor's own float instructions.

It needs a C compiler, on macOS or Linux on ARM64, and ends with status 1 if a result differs. What is
known to be wrong is printed, but doesn't count: the README says more about it.
"""

import ctypes
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import isqrt
from pathlib import Path

INTS = {t: (int(t[1:]), t[0] == "i") for t in "u8 u16 u32 u64 i8 i16 i32 i64 u128 i128".split()}
M64 = 2**64 - 1
PANIC, BREAK = 0xD61F0200, 0xD4200000

# ---- Integers


def span(t):
    w, signed = INTS[t]
    return (-(1 << w - 1), (1 << w - 1) - 1) if signed else (0, (1 << w) - 1)


def wrap(t, n):
    w, signed = INTS[t]
    n %= 1 << w
    return n - (1 << w) if signed and n >> (w - 1) else n


def clamp(t, n):
    low, high = span(t)
    return max(low, min(high, n))


def toward_zero(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def by_mode(t, mode, n):
    """The result for an exact `n`, or None if the language leaves it undefined."""
    low, high = span(t)
    if mode == "strict":
        return n if low <= n <= high else None
    return wrap(t, n) if mode == "wrapping" else clamp(t, n)


def int_binary(op, t, a, b):
    w, _ = INTS[t]
    name, _, mode = op.partition(":")
    ones = (1 << w) - 1
    if name in ("add", "sub", "mul"):
        return by_mode(t, mode, {"add": a + b, "sub": a - b, "mul": a * b}[name])
    if name in ("div", "rem"):
        if b == 0 or by_mode(t, mode, toward_zero(a, b)) is None:
            return None
        return by_mode(t, mode, toward_zero(a, b)) if name == "div" else a - toward_zero(a, b) * b
    if name in ("shl", "shr"):
        if mode == "strict" and not 0 <= b < w:
            return None
        return wrap(t, a << b % w) if name == "shl" else a >> b % w
    if name in ("rotate_left", "rotate_right"):
        n = (-b if name == "rotate_left" else b) % w
        bits = a & ones
        return wrap(t, bits >> n | bits << (w - n))
    simple = {
        "min": min(a, b), "max": max(a, b), "bit_and": a & b, "bit_or": a | b, "bit_xor": a ^ b, "bit_nand": wrap(t, ~(a & b)),
        "three_way": (a > b) - (a < b), "eq": a == b, "ne": a != b, "lt": a < b, "le": a <= b, "gt": a > b, "ge": a >= b,
    }
    return int(simple[name])


def int_unary(op, t, a):
    w, signed = INTS[t]
    name, _, mode = op.partition(":")
    bits = a % (1 << w)
    digits = f"{bits:0{w}b}"
    if name == "abs":
        return by_mode(t, mode, abs(a)) if signed else None
    if name == "neg":
        return by_mode(t, "strict", -a)
    return wrap(t, {
        "not": ~a,
        "leading_zeros": w - len(digits.lstrip("0")),
        "trailing_zeros": w - len(digits.rstrip("0")),
        "count_ones": digits.count("1"),
        "swap_bytes": int.from_bytes(bits.to_bytes(w // 8, "little"), "big"),
        "reverse_bits": int(digits[::-1], 2),
    }[name])


def carryless(a, b):
    out = 0
    while b:
        out ^= a * (b & 1)
        a, b = a << 1, b >> 1
    return out


# ---- Floats. A number is ("nan",), ("inf", sign) or ("num", sign, size), with size a fraction.

FORMATS = {"f32": (32, 24, 127), "f64": (64, 53, 1023)}


def decode(t, bits):
    w, prec, emax = FORMATS[t]
    field, fraction = bits >> (prec - 1) & (2 * emax + 1), bits & ((1 << prec - 1) - 1)
    sign = bits >> (w - 1)
    if field == 2 * emax + 1:
        return ("nan",) if fraction else ("inf", sign)
    size = Fraction(fraction | (1 << prec - 1 if field else 0)) * Fraction(2) ** (max(field, 1) - emax - prec + 1)
    return ("num", sign, size)


def encode(t, sign, size):
    """The pattern of the number nearest to `size`, with ties to even."""
    w, prec, emax = FORMATS[t]
    n = size * 2 ** (emax + prec - 2)  # in the smallest steps of the format
    whole = n.numerator // n.denominator
    drop = max(whole.bit_length() - prec, 0)
    kept = round_to(n / (1 << drop), "ties_even")
    pattern = kept if drop == 0 else (drop << prec - 1) + kept
    return sign << (w - 1) | min(pattern, (2 * emax + 1) << prec - 1)


def round_to(size, way, sign=0):
    low = size.numerator // size.denominator
    rest = size - low
    if way == "toward_zero" or rest == 0:
        return low
    if way in ("toward_negative", "toward_positive"):
        return low + (sign == (way == "toward_negative"))
    return low + (rest > Fraction(1, 2) or rest == Fraction(1, 2) and (way == "ties_away" or low % 2 == 1))


NAN = "nan"  # any NaN is right


def special(t, kind, sign=0):
    w, prec, emax = FORMATS[t]
    return sign << (w - 1) | (2 * emax + 1) << prec - 1 | ((1 << prec - 2) if kind == "nan" else 0)


def put(t, x):
    if x[0] == "nan":
        return NAN
    return special(t, "inf", x[1]) if x[0] == "inf" else encode(t, x[1], x[2])


def signed_size(x):
    return -x[2] if x[1] else x[2]


def less(x, y):
    if x[0] == "nan" or y[0] == "nan":
        return False
    key = lambda v: (float("-inf") if v[1] else float("inf")) if v[0] == "inf" else signed_size(v)
    return key(x) < key(y)


def equal(x, y):
    return x[0] != "nan" and y[0] != "nan" and not less(x, y) and not less(y, x)


def float_binary(op, t, a, b):
    x, y = decode(t, a), decode(t, b)
    name = op.partition(":")[0]
    if name in ("eq", "ne", "lt", "le", "gt", "ge"):
        return int({"eq": equal(x, y), "ne": not equal(x, y), "lt": less(x, y), "le": less(x, y) or equal(x, y),
                    "gt": less(y, x), "ge": less(y, x) or equal(x, y)}[name])
    top = 1 << FORMATS[t][0] - 1
    if name == "copy_sign":
        return a & (top - 1) | b & top
    if name in ("min", "max"):  # a tie gives the first, and a NaN gives way to a number
        second = x[0] == "nan" or (less(y, x) if name == "min" else less(x, y))
        return NAN if (y if second else x)[0] == "nan" else b if second else a
    if name in ("minimum", "maximum"):
        if "nan" in (x[0], y[0]):
            return NAN
        first_less = less(x, y) or equal(x, y) and x[1] == 1
        return a if first_less == (name == "minimum") else b
    if name == "sub":
        y = y if y[0] == "nan" else (y[0], 1 - y[1]) + y[2:]
    if "nan" in (x[0], y[0]):
        return NAN
    unlike = x[1] ^ y[1]
    if name in ("add", "sub"):
        if x[0] == "inf" or y[0] == "inf":
            return NAN if x[0] == y[0] and unlike else put(t, x if x[0] == "inf" else y)
        total = signed_size(x) + signed_size(y)
        return encode(t, x[1] & y[1] if total == 0 else int(total < 0), abs(total))
    if name == "mul":
        if x[0] == "inf" or y[0] == "inf":
            return NAN if ("num", 0) in ((x[0], x[-1]), (y[0], y[-1])) else special(t, "inf", unlike)
        return encode(t, unlike, x[2] * y[2])
    if name == "div":
        if x[0] == "inf":
            return NAN if y[0] == "inf" else special(t, "inf", unlike)
        if y[0] == "inf":
            return encode(t, unlike, Fraction(0))
        if y[2] == 0:
            return NAN if x[2] == 0 else special(t, "inf", unlike)
        return encode(t, unlike, x[2] / y[2])
    if name == "rem":
        if x[0] == "inf" or y[0] == "num" and y[2] == 0:
            return NAN
        return a if y[0] == "inf" else encode(t, x[1], x[2] % y[2])
    raise KeyError(op)


def root(t, size):
    """The square root, close enough below that it rounds as the real one does."""
    scaled = size * 4**1200
    n = scaled.numerator // scaled.denominator
    low = isqrt(n)
    exact = low * low == n and scaled.denominator == 1
    return (Fraction(low) + (0 if exact else Fraction(1, 2))) / 2**1200


def float_unary(op, t, a):
    x = decode(t, a)
    top = 1 << FORMATS[t][0] - 1
    name, _, way = op.partition(":")
    if name == "neg":
        return a ^ top
    if name == "abs":
        return a & (top - 1)
    if name == "is_nan":
        return int(x[0] == "nan")
    if name == "canonical":
        return special(t, "nan") if x[0] == "nan" else a
    if x[0] == "nan":
        return NAN
    if name == "sqrt":
        if x[0] == "inf":
            return NAN if x[1] else a
        return a if x[2] == 0 else NAN if x[1] else encode(t, 0, root(t, x[2]))
    return a if x[0] == "inf" else encode(t, x[1], Fraction(round_to(x[2], way, x[1])))


# ---- Cases. Each is the registers X0 to X4 and what has to come out. `None` for a register means that
# it may hold anything, and a pair of a number and a mask says which bits count.


def junk(value, width):
    """Operands may have anything above their width."""
    return value % (1 << width) | (random.getrandbits(64) >> width << width if width < 64 else 0)


def edges(t):
    low, high = span(t)
    w = INTS[t][0]
    near = {low, low + 1, -1, 0, 1, 2, 7, high - 1, high, w - 1, w, w + 1, high // 2, 1 << w // 2, (1 << w // 2) - 1}
    return sorted(n for n in near if low <= n <= high)


def some(t):
    """Numbers of every size, and not only large ones."""
    w = INTS[t][0]
    return wrap(t, random.getrandbits(random.randint(1, w)) * random.choice((1, -1)))


def int_pairs(t, count):
    e = edges(t)
    return [(a, b) for a in e for b in e] + [(some(t), random.choice((some(t), random.choice(e)))) for _ in range(count)]


def float_edges(t):
    w, prec, emax = FORMATS[t]
    one = emax << prec - 1
    positive = [0, 1, 2, (1 << prec - 1) - 1, 1 << prec - 1, one - 1, one, one + 1, one + (1 << prec - 2), one + (1 << prec - 1),
                encode(t, 0, Fraction(1, 2)), encode(t, 0, Fraction(5, 2)), encode(t, 0, Fraction(3)), encode(t, 0, Fraction(10) ** 17),
                encode(t, 0, Fraction(2) ** 31), encode(t, 0, Fraction(2) ** 63), encode(t, 0, Fraction(2) ** 64), encode(t, 0, Fraction(2) ** 126),
                encode(t, 0, Fraction(2) ** 127) - 1, encode(t, 0, Fraction(2) ** 127), encode(t, 0, Fraction(2) ** 127) + 1,
                encode(t, 0, Fraction(2) ** 128) - 1, encode(t, 0, Fraction(3) * Fraction(2) ** 126), encode(t, 0, Fraction(255)),
                special(t, "inf") - 1, special(t, "inf"), special(t, "inf") + 1, special(t, "nan"), special(t, "nan") + 5]
    return positive + [n | 1 << w - 1 for n in positive]


def some_float(t):
    w, prec, emax = FORMATS[t]
    if random.random() < 0.5:
        return random.getrandbits(w)
    return encode(t, random.getrandbits(1), Fraction(random.getrandbits(random.randint(1, 60)), 1 << random.randint(0, 40)))


def float_pairs(t, count):
    e = float_edges(t)
    return [(a, b) for a in e for b in e] + [(some_float(t), random.choice((some_float(t), random.choice(e)))) for _ in range(count)]


def halves(n):
    n %= 1 << 128
    return [n & M64, n >> 64]


def cases(op, t, count):
    """Yields (registers, results) for one sequence, where results are for X0, X1 and X2."""
    name = op.partition(":")[0]
    if name in ("cast", "saturating_cast"):
        yield from cast_cases(name, *t.split("_"), count)
    elif t == "bool":
        for a in (0, 1):
            for b in (0, 1):
                r = 1 - a if op == "not" else int_binary(op, "u8", a, b) & 1
                yield [junk(a, 8), junk(b, 8)], [(r, 255)]
    elif t in FORMATS:
        w = FORMATS[t][0]
        if name in ("neg", "abs", "sqrt", "is_nan", "canonical", "to_whole"):
            for a in float_edges(t) + [some_float(t) for _ in range(count)]:
                r = float_unary(op, t, a)
                yield [junk(a, w)], [(r, M64 if name == "is_nan" else (1 << w) - 1, t)]
        else:
            whole = name in ("eq", "ne", "lt", "le", "gt", "ge")
            for a, b in float_pairs(t, count):
                yield [junk(a, w), junk(b, w)], [(float_binary(op, t, a, b), M64 if whole else (1 << w) - 1, t)]
    elif name.startswith(("overflowing", "widening")):
        yield from wide_cases(name, t, count)
    elif name in ("abs", "neg", "not", "leading_zeros", "trailing_zeros", "count_ones", "swap_bytes", "reverse_bits"):
        w = INTS[t][0]
        for a in edges(t) + [some(t) for _ in range(count)]:
            r = int_unary(op, t, a)
            if r is not None:
                yield (halves(a), list(zip(halves(r), (M64, M64)))) if w == 128 else ([junk(a, w)], [(r % (1 << w), M64)])
    else:
        w = INTS[t][0]
        test = name in ("three_way", "eq", "ne", "lt", "le", "gt", "ge")
        for a, b in int_pairs(t, count):
            r = int_binary(op, t, a, b)
            if r is None:
                continue
            if w == 128:
                yield halves(a) + halves(b), [(r % 256, M64)] if test else list(zip(halves(r), (M64, M64)))
            else:
                yield [junk(a, w), junk(b, w)], [(r % (1 << (8 if test else w)), M64)]


def wide_cases(name, t, count):
    w, _ = INTS[t]
    low, high = span(t)
    for a, b in int_pairs(t, count):
        registers = [junk(a, w), junk(b, w), random.getrandbits(64), 0, 0]
        if name == "widening_carryless_mul":
            n = carryless(a % (1 << w), b % (1 << w))
        elif name == "widening_mul":
            c, d = random.choice(((0, 0), (some(t), some(t)), (low, low), (high, high)))
            registers[3:] = [junk(c, w), junk(d, w)]
            n = a * b + c + d
        elif name == "overflowing_mul":
            n = a * b
        else:
            carry = random.getrandbits(1)
            registers[3] = carry
            n = a + b + carry if name == "overflowing_add" else a - b - carry
        second = int(not low <= n <= high) if name.startswith("overflowing") else (n >> w) % (1 << w)
        yield registers, [(n % (1 << w), M64), None, (second, M64)]


def sizes(a, w):
    """The registers that hold a number of `w` bits: one, with anything above it, or two halves."""
    return halves(a) if w == 128 else [junk(a, w)]


def ties(prec, count):
    """Numbers of 128 bits that are halfway to the next float, or one off it."""
    for _ in range(count):
        k = random.randint(0, 127 - prec)
        m = random.getrandbits(prec) | (1 << prec - 1)
        half = 1 << k
        extra = random.choice((0, 1, half - 1, half, half + 1, half | 1))
        yield (m << k + 1) + extra if k + 1 + prec <= 128 else m << (128 - prec)


def cast_cases(name, source, target, count):
    saturating = name == "saturating_cast"
    if source == "bool":
        for a in (0, 1):
            yield [junk(a, 8)], [(a, M64)]
        return
    if source in INTS:
        w = INTS[source][0]
        more = []
        if w == 128 and target in FORMATS:
            more = [n for p in (FORMATS[target][1], 24, 53) for n in ties(p, count // 4)]
            more += [-n for n in more[:count // 4]]
        for a in edges(source) + [some(source) for _ in range(count)] + [wrap(source, n) for n in more]:
            if target in INTS:
                r = clamp(target, a) if saturating else wrap(target, a)
                tw = INTS[target][0]
                yield sizes(a, w), list(zip(halves(r), (M64, M64))) if tw == 128 else [(r % (1 << tw), M64)]
            else:
                yield sizes(a, w), [(encode(target, int(a < 0), Fraction(abs(a))), (1 << FORMATS[target][0]) - 1, target)]
        return
    w = FORMATS[source][0]
    for a in float_edges(source) + [some_float(source) for _ in range(count)]:
        x = decode(source, a)
        if target in FORMATS:
            # From a format to itself there is no code, so a NaN keeps its bits.
            yield [junk(a, w)], [(put(target, x), (1 << FORMATS[target][0]) - 1, target)]
            continue
        low, high = span(target)
        if x[0] == "nan":
            n = 0 if saturating else None
        elif x[0] == "inf":
            n = (low if x[1] else high) if saturating else None
        else:
            n = round_to(x[2], "toward_zero") * (-1 if x[1] else 1)
            n = clamp(target, n) if saturating else n if low <= n <= high else None
        if n is not None:
            tw = INTS[target][0]
            yield [junk(a, w)], list(zip(halves(n), (M64, M64))) if tw == 128 else [(n % (1 << tw), M64)]


def atomic_cases(op, t, count):
    """As `cases`, with the number in memory before and after. X1 gets its address."""
    name = op.removeprefix("atomic_").partition(":")[0]
    w = int(t[1:])
    ty = t if t[0] in "ui" else f"u{w}"
    for a, b in int_pairs(ty, count):
        old, other = a % (1 << w), b % (1 << w)
        x0 = random.getrandbits(64)
        new, result = old, [(old, M64)]
        if name == "store":
            new, result = other, []
        elif name == "swap":
            new = other
        elif name == "cas":
            x0 = junk(random.choice((old, other, old ^ 1)), w)
            new = other if x0 % (1 << w) == old else old
        elif name.startswith("fetch_"):
            o = {"add": "add:wrapping", "sub": "sub:wrapping", "min": "min", "max": "max"}.get(name[6:], "bit_" + name[6:])
            new = int_binary(o, ty, a, b) % (1 << w)
        yield [x0, None, junk(b, w)], result, old, new


# ---- Running them

HARNESS = r"""
#include <pthread.h>
#include <stdint.h>
typedef uint64_t u;
struct one { u function, x[5], memory[2], uses_memory; };
__attribute__((naked)) static void call(u function, u *x) {
  __asm__("stp x29, x30, [sp, #-32]!\n mov x29, sp\n str x19, [sp, #16]\n mov x19, x1\n mov x16, x0\n"
          "ldp x0, x1, [x19]\n ldp x2, x3, [x19, #16]\n ldr x4, [x19, #32]\n blr x16\n"
          "stp x0, x1, [x19]\n stp x2, x3, [x19, #16]\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n");
}
void run_all(u count, struct one *all) {
  for (u i = 0; i < count; i++) {
    _Alignas(16) u place[2] = {all[i].memory[0], all[i].memory[1]};
    if (all[i].uses_memory) all[i].x[1] = (u)place;
    call((u)table[all[i].function], all[i].x);
    all[i].memory[0] = place[0];
    all[i].memory[1] = place[1];
  }
}
struct job { u function, *place, operand, count, sum; };
static void *work(void *p) {
  struct job *job = p;
  for (u i = 0; i < job->count; i++) {
    u x[5] = {0, (u)job->place, job->operand, 0, 0};
    call((u)table[job->function], x);
    job->sum ^= x[0];
  }
  return 0;
}
/* Several threads at once. Returns what is in memory at the end. */
u contend(u function, u operand, u count) {
  _Alignas(16) u place[2] = {0, 0};
  pthread_t threads[4];
  struct job jobs[4];
  for (int i = 0; i < 4; i++) {
    jobs[i] = (struct job){function, place, operand, count, 0};
    pthread_create(&threads[i], 0, work, &jobs[i]);
  }
  for (int i = 0; i < 4; i++) pthread_join(threads[i], 0);
  return place[0];
}
"""


class One(ctypes.Structure):
    _fields_ = [("function", ctypes.c_uint64), ("x", ctypes.c_uint64 * 5), ("memory", ctypes.c_uint64 * 2), ("uses_memory", ctypes.c_uint64)]


def build(rows, folder):
    text = ["#include <stdint.h>\n"]
    for i, (_, _, words) in enumerate(rows):
        # The jump to the panic routine becomes `brk`, so that getting there would stop the program.
        body = "".join(f".long 0x{(BREAK if w == PANIC else w):08x}\\n" for w in words)
        text.append(f'__attribute__((naked)) static void f{i}(void) {{ __asm__("{body}ret\\n"); }}\n')
    text.append("static void (*const table[])(void) = {" + ", ".join(f"f{i}" for i in range(len(rows))) + "};\n" + HARNESS)
    source, library = Path(folder, "words.c"), Path(folder, "words.so")
    source.write_text("".join(text))
    subprocess.run(["cc", "-O1", "-w", "-shared", "-fPIC", "-pthread", "-o", library, source], check=True)
    return ctypes.CDLL(str(library))


def is_nan(t, bits):
    return decode(t, bits)[0] == "nan"


def main():
    random.seed(7)
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rows = []
    for line in open(sys.argv[1]):
        parts = line.split()
        if parts[0] not in ("shl:saturating", "shr:saturating"):  # the language has no such shift
            rows.append((parts[0], parts[1], [int(w) for w in parts[3:]]))
    with tempfile.TemporaryDirectory(prefix="run-on-arm-") as folder:
        library = build(rows, folder)
    wanted, inputs = [], []
    for i, (op, t, _) in enumerate(rows):
        if op.startswith("atomic"):
            w = int(t[1:])
            for registers, results, old, new in atomic_cases(op, t, count // 3):
                around = [random.getrandbits(64) >> w << w if w < 64 else 0, random.getrandbits(64)]
                inputs.append((i, [r or 0 for r in registers] + [0, 0], [around[0] | old, around[1]], 1))
                wanted.append((results, [around[0] | new, around[1]]))
        else:
            few = count // 3 if op.startswith("rem") and t in FORMATS else count
            for registers, results in cases(op, t, few):
                inputs.append((i, (registers + [random.getrandbits(64) for _ in range(5)])[:5], [0, 0], 0))
                wanted.append((results, None))
    runs = (One * len(inputs))()
    for run, (i, registers, memory, uses) in zip(runs, inputs):
        run.function, run.uses_memory = i, uses
        run.x[:], run.memory[:] = registers, memory
    library.run_all(ctypes.c_uint64(len(runs)), runs)

    bad, known, seen = {}, {}, set()
    for run, (i, registers, memory, _), (results, after) in zip(runs, inputs, wanted):
        op, t, _ = rows[i]
        seen.add(i)
        wrong = after is not None and list(run.memory) != after
        for got, result in zip(run.x, results):
            if result is None:
                continue
            value, mask = result[0], result[1]
            if value == NAN:
                wrong |= not is_nan(result[2], got & mask)
            else:
                wrong |= got & mask != value
        if not wrong:
            continue
        bad.setdefault((op, t), []).append((registers, memory, list(run.x[:3]), list(run.memory), results))
    for (op, t), list_ in bad.items():
        registers, memory, x, after, results = list_[0]
        print(f"DIFF {op} {t}: {len(list_)} cases, such as {[hex(r) for r in registers]} -> {[hex(r) for r in x]}, wanted {results}, memory {memory} -> {after}")
    for (op, t, why), n in known.items():
        print(f"known: {op} {t} {why} ({n} cases)")

    # ---- Several threads on one place
    library.contend.restype = ctypes.c_uint64
    races = lost = 0
    for i, (op, t, _) in enumerate(rows):
        if op.startswith(("atomic_fetch_add", "atomic_fetch_sub", "atomic_fetch_xor")):
            w, each = int(t[1:]), 20001
            got = library.contend(ctypes.c_uint64(i), ctypes.c_uint64(3), ctypes.c_uint64(each))
            total = {"add": 3 * 4 * each, "sub": -3 * 4 * each, "xor": 0}[op[13:16]] % (1 << w)
            races += 1
            if got != total:
                lost += 1
                print(f"DIFF {op} {t} with four threads: {got:#x}, wanted {total:#x}")
    # The language has no `abs` for an unsigned type.
    missing = [f"{op} {t}" for i, (op, t, _) in enumerate(rows) if i not in seen and not (op.startswith("abs") and t[0] == "u")]
    if missing:
        print("no cases for:", ", ".join(missing))
    differences = sum(len(v) for v in bad.values())
    print(f"{len(runs)} cases of {len(seen)} sequences, {differences} differences; {races} sequences with four threads, {lost} differences")
    sys.exit(1 if differences or lost else 0)


if __name__ == "__main__":
    main()
