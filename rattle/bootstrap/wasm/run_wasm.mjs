#!/usr/bin/env node
// memory64 WASM host runner for Rattle wasm64 backend.
// Provides minimal env.* imports: exit, write, clock_gettime, getrandom, mmap, munmap, mremap.
// Usage: node run_wasm.mjs <file.wasm>
// A program that starts threads needs WebAssembly JSPI (Chrome 137+, Deno 2):
//   deno run -A run_wasm.mjs <file.wasm>

import fs from "node:fs";
import crypto from "node:crypto";
import os from "node:os";
import process from "node:process";
import { createLinux } from "./linux.mjs";

const wasmPath = process.argv[2];
if (!wasmPath) {
  console.error("usage: node run_wasm.mjs <file.wasm>");
  process.exit(2);
}

const bytes = fs.readFileSync(wasmPath);
if (!WebAssembly.validate(bytes)) {
  console.error("error: WebAssembly.validate failed");
  process.exit(3);
}

const PAGE_SIZE = 65536n;

let memory = null;

function blockFor(nanoseconds) {
  const cell = new Int32Array(new SharedArrayBuffer(4));
  Atomics.wait(cell, 0, 0, Number(nanoseconds) / 1e6);
}

// Free-list page allocator for mmap/munmap/mremap backed by memory.grow.
// Entries are sorted by `start` and coalesced on munmap.
const freeList = [];

// A memory64 `grow` takes a BigInt in current engines and took a Number in older ones (Node 22).
function growMemory(pages) {
  try {
    return BigInt(memory.grow(pages));
  } catch (error) {
    if (error instanceof TypeError) {
      try {
        return BigInt(memory.grow(Number(pages)));
      } catch {
        return -1n;
      }
    }
    return -1n;
  }
}

function alignUp(n, align) {
  const rem = n % align;
  return rem === 0n ? n : n + (align - rem);
}

function coalesceFreeList() {
  freeList.sort((a, b) => (a.start < b.start ? -1 : a.start > b.start ? 1 : 0));
  for (let i = 0; i + 1 < freeList.length; ) {
    if (freeList[i].start + freeList[i].len === freeList[i + 1].start) {
      freeList[i].len += freeList[i + 1].len;
      freeList.splice(i + 1, 1);
    } else {
      i++;
    }
  }
}

// Sizes are unsigned: a program that asks for half the address space has to be refused.
// `isZeroed` is false for a stack, which needs no particular contents.
function allocPages(rawLen, isZeroed = true) {
  const asked = BigInt.asUintN(64, rawLen);
  if (asked >= 1n << 48n) {
    return 0n;
  }
  const len = alignUp(asked === 0n ? PAGE_SIZE : asked, PAGE_SIZE);
  // First-fit from free list
  for (let i = 0; i < freeList.length; i++) {
    const blk = freeList[i];
    if (blk.len >= len) {
      const addr = blk.start;
      if (blk.len === len) {
        freeList.splice(i, 1);
      } else {
        blk.start += len;
        blk.len -= len;
      }
      // Zero freshly reallocated pages (mmap contract)
      if (isZeroed) {
        new Uint8Array(memory.buffer, Number(addr), Number(len)).fill(0);
      }
      return addr;
    }
  }
  const pages = len / PAGE_SIZE;
  const oldPages = growMemory(pages);
  if (oldPages < 0n) {
    return 0n;
  }
  return oldPages * PAGE_SIZE;
}

function freePages(ptr, rawLen) {
  if (ptr === 0n || rawLen <= 0n) {
    return 0n;
  }
  const len = alignUp(rawLen, PAGE_SIZE);
  freeList.push({ start: ptr, len });
  coalesceFreeList();
  return 0n;
}

function remapPages(oldPtr, rawOldLen, rawNewLen) {
  const oldLen = alignUp(rawOldLen, PAGE_SIZE);
  if (BigInt.asUintN(64, rawNewLen) >= 1n << 48n) {
    return 0n;
  }
  const newLen = alignUp(rawNewLen, PAGE_SIZE);
  if (oldPtr === 0n) {
    return allocPages(newLen);
  }
  if (newLen === oldLen) {
    return oldPtr;
  }
  if (newLen < oldLen) {
    freePages(oldPtr + newLen, oldLen - newLen);
    return oldPtr;
  }
  const growBy = newLen - oldLen;
  const oldEnd = oldPtr + oldLen;
  // Extend in place if immediately followed by a large enough free block
  for (let i = 0; i < freeList.length; i++) {
    const blk = freeList[i];
    if (blk.start === oldEnd && blk.len >= growBy) {
      if (blk.len === growBy) {
        freeList.splice(i, 1);
      } else {
        blk.start += growBy;
        blk.len -= growBy;
      }
      new Uint8Array(memory.buffer, Number(oldEnd), Number(growBy)).fill(0);
      return oldPtr;
    }
  }
  // Extend in place if right at the end of linear memory
  const memEnd = BigInt(memory.buffer.byteLength);
  if (oldEnd === memEnd) {
    const addPages = growBy / PAGE_SIZE;
    const prev = growMemory(addPages);
    if (prev >= 0n) {
      return oldPtr;
    }
  }
  // Fallback: allocate new region, copy, free old
  const newPtr = allocPages(newLen);
  if (newPtr === 0n) {
    return 0n;
  }
  const view = new Uint8Array(memory.buffer);
  view.copyWithin(Number(newPtr), Number(oldPtr), Number(oldPtr + oldLen));
  freePages(oldPtr, oldLen);
  return newPtr;
}

class ExitSignal {
  constructor(code) {
    this.code = code;
  }
}

// --- Cooperative threads ---
// All threads share one instance and run on one JS thread. A thread keeps running until it waits,
// yields or sleeps; then JSPI suspends its wasm stack and another one is resumed. Each thread has its
// own shadow stack ($sp) and block of thread-locals.
let instance = null;
let nextThreadId = 1001;
let current = { id: 1000, waitAddress: null };
let liveThreads = 1;
const runnable = []; // threads that can be resumed, in FIFO order
const waiting = []; // threads parked on a futex word, in the order they arrived
const sleepers = new Set(); // threads with a deadline
let timer = null;

// --- Stacks ---
// A program ends as a stack overflow when a call would take `$sp` below `$stack_limit`. The limits
// stand for `ulimit -s` and `ulimit -v`, in KiB, and are picked as a Linux program picks them.

// The most that is set aside for one stack when no size is asked for, as linear memory has to be
// grown by the whole of it. A larger limit gives this much.
const MOST_STACK_BYTES = 256n * 1024n * 1024n;
let threadStackBytes = 0n; // for a thread that names no size

function hostLimit(option, otherwise) {
  const limits = JSON.parse(process.env.RATTLE_ULIMITS ?? "[]");
  const found = limits.map((limit) => limit.split(" ")).find(([name]) => name === option);
  if (found === undefined) {
    return otherwise;
  }
  return found[1] === "unlimited" ? 1n << 63n : BigInt(found[1]) * 1024n;
}

function smaller(a, b) {
  return a < b ? a : b;
}

// Sets up the main thread's stack, which starts as the module's own.
function claimMainStack() {
  const linked = instance.exports.__stack_size.value;
  const { __sp: sp, __stack_limit: limit } = instance.exports;
  const own = sp.value - limit.value;
  const memoryBytes = BigInt(os.totalmem());
  const most = memoryBytes > linked ? memoryBytes : linked;
  let main = hostLimit("-s", own);
  let others = main;
  if (main > most) {
    main = most;
    others = linked;
  }
  // A limit on virtual memory refuses a large stack, and then half the size is tried.
  const virtual = hostLimit("-v", 1n << 63n);
  while (main > virtual) {
    main = smaller(main / 2n, linked);
  }
  threadStackBytes = smaller(smaller(others, main), MOST_STACK_BYTES);
  if (main <= own) {
    limit.value = sp.value - main;
    return;
  }
  const length = alignUp(smaller(main, MOST_STACK_BYTES), PAGE_SIZE);
  const base = allocPages(length, false);
  if (base !== 0n) {
    limit.value = base;
    sp.value = base + length;
  }
}

function saveContext(thread) {
  thread.limit = instance.exports.__stack_limit.value;
  thread.sp = instance.exports.__sp.value;
  thread.tls = instance.exports.__tls.value;
  thread.depth = instance.exports.__depth.value;
}

function makeRunnable(thread) {
  if (thread.deadline !== undefined) {
    sleepers.delete(thread);
    thread.deadline = undefined;
  }
  thread.waitAddress = null;
  runnable.push(thread);
}

function expireSleepers() {
  const now = performance.now();
  for (const thread of [...sleepers]) {
    if (thread.deadline <= now) {
      const index = waiting.indexOf(thread);
      if (index >= 0) {
        waiting.splice(index, 1);
      }
      makeRunnable(thread);
    }
  }
}

function schedule() {
  expireSleepers();
  const thread = runnable.shift();
  if (thread !== undefined) {
    current = thread;
    instance.exports.__stack_limit.value = thread.limit;
    instance.exports.__sp.value = thread.sp;
    instance.exports.__tls.value = thread.tls;
    instance.exports.__depth.value = thread.depth;
    thread.resume();
    return;
  }
  // Nothing can run: sleep until the first deadline. With none, it is a deadlock, which hangs as it
  // would natively.
  let first = Infinity;
  for (const sleeper of sleepers) {
    first = Math.min(first, sleeper.deadline);
  }
  if (timer !== null) {
    clearTimeout(timer);
  }
  const delay = first === Infinity ? 1000 : Math.min(Math.max(first - performance.now(), 0), 1000);
  timer = setTimeout(schedule, delay);
}

function suspendCurrent() {
  const thread = current;
  saveContext(thread);
  return new Promise((resolve) => {
    thread.resume = resolve;
    queueMicrotask(schedule);
  });
}

function yieldThread() {
  expireSleepers();
  if (runnable.length === 0) {
    return undefined;
  }
  const promise = suspendCurrent();
  runnable.push(current);
  return promise;
}

function sleepFor(nanoseconds) {
  const promise = suspendCurrent();
  current.deadline = performance.now() + Number(nanoseconds) / 1e6;
  sleepers.add(current);
  return promise;
}

function waitOnWord(address, expected, timed, nanoseconds) {
  const word = new DataView(memory.buffer).getUint32(Number(address), true);
  if (word !== Number(BigInt.asUintN(32, expected))) {
    return undefined;
  }
  if (timed !== 0n && nanoseconds === 0n) {
    return yieldThread();
  }
  const promise = suspendCurrent();
  current.waitAddress = address;
  waiting.push(current);
  if (timed !== 0n) {
    current.deadline = performance.now() + Number(nanoseconds) / 1e6;
    sleepers.add(current);
  }
  return promise;
}

function wakeWord(address, count) {
  let left = count;
  for (let i = 0; i < waiting.length && left > 0n; ) {
    if (waiting[i].waitAddress === address) {
      const [thread] = waiting.splice(i, 1);
      makeRunnable(thread);
      left--;
    } else {
      i++;
    }
  }
}

function spawnThread(entry, argument, rawStackSize) {
  // The size is unsigned. No host has 256 TiB, and natively such a spawn is refused.
  const size = BigInt.asUintN(64, rawStackSize);
  if (size >= 1n << 48n) {
    return 0n;
  }
  const stackLen = alignUp(size === 0n ? threadStackBytes : size, PAGE_SIZE);
  const tlsLen = alignUp(instance.exports.__tls_size.value + 16n, PAGE_SIZE);
  let base;
  try {
    base = allocPages(stackLen + tlsLen, false);
    if (base !== 0n) {
      // The thread locals start as zeros.
      new Uint8Array(memory.buffer, Number(base + stackLen), Number(tlsLen)).fill(0);
    }
  } catch {
    return 0n;
  }
  if (base === 0n) {
    return 0n;
  }
  const thread = { id: nextThreadId++, waitAddress: null, limit: base, sp: base + stackLen, tls: base + stackLen, depth: 0n };
  const run = WebAssembly.promising(instance.exports.__thread_entry);
  thread.resume = () => {
    run(entry, argument).then(() => {
      liveThreads--;
      freePages(base, stackLen + tlsLen);
      schedule();
    }, fail);
  };
  liveThreads++;
  runnable.push(thread);
  return 1n;
}

// --- Deep recursion ---
// A browser's stacks hold about 1 MiB and it can't be asked for more, while a native stack holds
// 8 MiB. A function that can recurse counts an estimate of its frame, and over this budget it calls
// `deeper`, which runs it on a new stack. The budget is well under what a stack holds.
const DEPTH_BUDGET = 512n * 1024n;

function onNewStack(slot) {
  const { __depth: depth, __table: table } = instance.exports;
  const before = depth.value;
  depth.value = 0n;
  // A call of the table has to be made here, before anything overwrites the parameters' buffer.
  return WebAssembly.promising(table.get(slot))().then((result) => {
    depth.value = before;
    return result;
  });
}

function exitWith(status) {
  linux.flush();
  process.exit(status);
}

// The bits of a finite float as `mantissa * 2^exponent`.
const bitsOf = new DataView(new ArrayBuffer(8));

function parts(x) {
  bitsOf.setFloat64(0, x);
  const bits = bitsOf.getBigUint64(0);
  const exponent = Number((bits >> 52n) & 0x7ffn);
  let mantissa = bits & 0xfffffffffffffn;
  if (exponent !== 0) {
    mantissa |= 1n << 52n;
  }
  return [bits >> 63n ? -mantissa : mantissa, Math.max(exponent, 1) - 1075];
}

// `a * b + c` computed exactly, then rounded once, to the nearest and to even.
function fusedMultiplyAdd(a, b, c, precision, lowest, highest) {
  if (!Number.isFinite(a) || !Number.isFinite(b)) {
    return a * b + c;
  }
  if (!Number.isFinite(c)) {
    return c;
  }
  if (a === 0 || b === 0) {
    return a * b + c;
  }
  const [am, ae] = parts(a);
  const [bm, be] = parts(b);
  const [cm, ce] = parts(c);
  const productExponent = ae + be;
  const low = Math.min(productExponent, ce);
  let sum = ((am * bm) << BigInt(productExponent - low)) + (cm << BigInt(ce - low));
  if (sum === 0n) {
    return a * b + c;
  }
  const negative = sum < 0n;
  sum = negative ? -sum : sum;
  const length = sum.toString(2).length;
  // The exponent of the last bit that the result keeps.
  const last = Math.max(low + length - precision, lowest);
  const drop = last - low;
  let kept = drop > 0 ? sum >> BigInt(drop) : sum << BigInt(-drop);
  if (drop > 0) {
    const rest = sum - (kept << BigInt(drop));
    const half = 1n << BigInt(drop - 1);
    if (rest > half || (rest === half && (kept & 1n) === 1n)) {
      kept += 1n;
    }
  }
  let result = Number(kept);
  if (last + kept.toString(2).length - 1 > highest) {
    result = Infinity;
  } else {
    // Two steps, as the power alone can be out of range.
    const first = Math.trunc(last / 2);
    result = result * 2 ** first * 2 ** (last - first);
  }
  return negative ? -result : result;
}

function fail(error) {
  if (error instanceof ExitSignal) {
    exitWith(error.code);
  }
  // A stack overflow ends a native program with a trap.
  if (error instanceof RangeError && error.message === "Maximum call stack size exceeded") {
    linux.flush();
    writeHost(2, new TextEncoder().encode("stack overflow\n"));
    process.exit(133);
  }
  console.error(error);
  exitWith(4);
}

// Only a program that can start a thread exports `__thread_entry`, and only it needs JSPI.
const hostModule = new WebAssembly.Module(bytes);
const threaded = WebAssembly.Module.exports(hostModule).some((e) => e.name === "__thread_entry");
const suspending = (f) => (threaded ? new WebAssembly.Suspending(f) : f);

// A host file descriptor that would block or is closed is retried or dropped, as a pipe to a slow reader needs.
function writeHost(fd, bytes) {
  let done = 0;
  while (done < bytes.length) {
    try {
      done += fs.writeSync(fd, bytes, done);
    } catch (error) {
      if (error.code !== "EAGAIN") {
        throw error;
      }
      blockFor(1_000_000n);
    }
  }
}

const linux = createLinux({
  memory: () => memory,
  stdin: () => {
    try {
      return new Uint8Array(fs.readFileSync(0));
    } catch {
      return new Uint8Array(0);
    }
  },
  writeOut: (bytes) => writeHost(1, bytes),
  writeErr: (bytes) => writeHost(2, bytes),
  stdoutIsFile: process.env.RATTLE_STDOUT_FILE === "1",
  yieldThread: () => (threaded ? yieldThread() : undefined),
  sleep: (nanoseconds) => {
    if (threaded) {
      return sleepFor(nanoseconds).then(() => 0n);
    }
    blockFor(nanoseconds);
    return 0n;
  },
});

// Puts the arguments and the environment in memory, and their bounds where the program reads them.
function writeInputs(argumentList, variables) {
  const bounds = instance.exports.__inputs.value;
  if (bounds === 0n) {
    return;
  }
  const encoder = new TextEncoder();
  const strings = [...argumentList, ...variables].map((text) => encoder.encode(`${text}\0`));
  const size = strings.reduce((sum, bytes) => sum + bytes.length, 0);
  const pointersAt = Number(alignUp(BigInt(size), 8n));
  const base = allocPages(BigInt(pointersAt + (strings.length + 2) * 8));
  const bytes = new Uint8Array(memory.buffer);
  const data = new DataView(memory.buffer);
  const starts = [];
  let at = Number(base);
  for (const string of strings) {
    starts.push(BigInt(at));
    bytes.set(string, at);
    at += string.length;
  }
  const argv = [...starts.slice(0, argumentList.length), 0n];
  const envp = [...starts.slice(argumentList.length), 0n];
  [...argv, ...envp].forEach((pointer, i) => data.setBigUint64(Number(base) + pointersAt + i * 8, pointer, true));
  const pointers = base + BigInt(pointersAt);
  const variablesAt = argumentList.length < strings.length ? starts[argumentList.length] : BigInt(at);
  [base, variablesAt, BigInt(at), pointers, pointers + BigInt(argv.length * 8),
    pointers + BigInt((argv.length + envp.length) * 8)]
    .forEach((pointer, i) => data.setBigUint64(Number(bounds) + i * 8, pointer, true));
}

const imports = {
  env: {
    exit(code) {
      throw new ExitSignal(code | 0);
    },
    write: suspending((fd, ptr, len) => linux.call("write", [BigInt(fd), ptr, len])),
    syscall: suspending((namePointer, nameLength, ...args) => {
      const name = new TextDecoder().decode(
        new Uint8Array(memory.buffer, Number(namePointer), Number(nameLength)).slice(),
      );
      const result = linux.call(name, args);
      if (process.env.RATTLE_TRACE_SYSCALLS === "2") {
        console.error(name, args.join(" "), "->", String(result));
      }
      if (result === -38n && process.env.RATTLE_TRACE_SYSCALLS) {
        console.error(`unsupported system call: ${name}`);
      }
      return result;
    }),
    clock_gettime(clkId, tsPtr) {
      const dv = new DataView(memory.buffer, Number(tsPtr), 16);
      let ns;
      if (clkId === 0) {
        // CLOCK_REALTIME
        ns = BigInt(Date.now()) * 1_000_000n;
      } else {
        // CLOCK_MONOTONIC (and others)
        ns = process.hrtime.bigint();
      }
      const sec = ns / 1_000_000_000n;
      const nsec = ns % 1_000_000_000n;
      dv.setBigInt64(0, sec, true);
      dv.setBigInt64(8, nsec, true);
      return 0n;
    },
    getrandom(bufPtr, len, _flags) {
      const count = Number(len);
      if (count <= 0) {
        return 0n;
      }
      const view = new Uint8Array(memory.buffer, Number(bufPtr), count);
      crypto.randomFillSync(view);
      return BigInt(count);
    },
    mmap(len) {
      return allocPages(len);
    },
    munmap(ptr, len) {
      return freePages(ptr, len);
    },
    mremap(oldPtr, oldLen, newLen) {
      return remapPages(oldPtr, oldLen, newLen);
    },
    spawn: spawnThread,
    wait: suspending((address, expected, timed, nanoseconds) => {
      if (!threaded) {
        // With one thread nobody can wake it, so only a timeout ends the wait.
        const word = new DataView(memory.buffer).getUint32(Number(address), true);
        if (word === Number(BigInt.asUintN(32, expected))) {
          blockFor(timed !== 0n ? nanoseconds : 3_600_000_000_000n);
        }
        return undefined;
      }
      return waitOnWord(address, expected, timed, nanoseconds);
    }),
    wake: wakeWord,
    yield: suspending(() => (threaded ? yieldThread() : undefined)),
    nanosleep: suspending((asked, _left) => {
      if (asked === 0n) {
        return -14n; // EFAULT
      }
      const dv = new DataView(memory.buffer, Number(asked), 16);
      const nanoseconds = dv.getBigInt64(0, true) * 1_000_000_000n + dv.getBigInt64(8, true);
      if (dv.getBigInt64(8, true) < 0n || dv.getBigInt64(8, true) >= 1_000_000_000n || nanoseconds < 0n) {
        return -22n; // EINVAL
      }
      if (!threaded) {
        blockFor(nanoseconds);
        return 0n;
      }
      return sleepFor(nanoseconds).then(() => 0n);
    }),
    sched_getaffinity(_pid, length, mask) {
      const cpus = Math.min(navigator.hardwareConcurrency || 1, Number(length) * 8);
      const view = new Uint8Array(memory.buffer, Number(mask), Number(length));
      view.fill(0);
      for (let i = 0; i < cpus; i++) {
        view[i >> 3] |= 1 << (i & 7);
      }
      return length < 128n ? length : 128n;
    },
    // Only a budget that was set, which needs JSPI, makes a program call this.
    deeper: WebAssembly.Suspending ? new WebAssembly.Suspending(onNewStack) : () => 0n,
    gettid() {
      return BigInt(current.id);
    },
    fmod(a, b) {
      return a % b;
    },
    fmodf(a, b) {
      return Math.fround(a % b);
    },
    fma: (a, b, c) => fusedMultiplyAdd(a, b, c, 53, -1074, 1023),
    fmaf: (a, b, c) => fusedMultiplyAdd(a, b, c, 24, -149, 127),
  },
};

instance = await WebAssembly.instantiate(hostModule, imports);
memory = instance.exports.memory;

// The variables a test declares, or else the host's own.
const declared = process.env.RATTLE_VARIABLES;
const variables = Object.entries(declared === undefined ? process.env : JSON.parse(declared))
  .map(([name, value]) => `${name}=${value}`);
const programArguments = process.argv.slice(3);
for (const argument of programArguments) {
  try {
    // A directory of the host that the program is given starts out empty in its own file system.
    if (argument.startsWith("/") && fs.statSync(argument).isDirectory()) {
      linux.makeDirectories(argument);
    }
  } catch {
    // Not a path.
  }
}
writeInputs([wasmPath, ...programArguments], variables);
claimMainStack();
if (WebAssembly.promising) {
  instance.exports.__depth_budget.value = DEPTH_BUDGET;
}

if (threaded) {
  current.limit = instance.exports.__stack_limit.value;
  current.sp = instance.exports.__sp.value;
  current.tls = instance.exports.__tls.value;
  current.depth = 0n;
  // `_start` always ends in `exit`, which `fail` turns into this process's status.
  WebAssembly.promising(instance.exports._start)().then(() => exitWith(0), fail);
} else if (WebAssembly.promising) {
  // A stack of its own can be larger than the host's main one, which deep recursion needs.
  WebAssembly.promising(instance.exports._start)().then(() => exitWith(0), fail);
} else {
  try {
    instance.exports._start();
  } catch (err) {
    fail(err);
  }
  exitWith(0);
}
