#!/usr/bin/env node
// memory64 WASM host runner for Rattle wasm64 backend.
// Provides minimal env.* imports: exit, write, clock_gettime, getrandom, mmap, munmap, mremap.
// Usage: node run_wasm.mjs <file.wasm>

import fs from "node:fs";
import crypto from "node:crypto";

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
let exitCode = 0;

// Free-list page allocator for mmap/munmap/mremap backed by memory.grow.
// Entries are sorted by `start` and coalesced on munmap.
const freeList = [];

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

function allocPages(rawLen) {
  const len = alignUp(rawLen <= 0n ? PAGE_SIZE : rawLen, PAGE_SIZE);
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
      new Uint8Array(memory.buffer, Number(addr), Number(len)).fill(0);
      return addr;
    }
  }
  const pages = len / PAGE_SIZE;
  const oldPages = BigInt(memory.grow(Number(pages)));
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
    const prev = BigInt(memory.grow(Number(addPages)));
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

const imports = {
  env: {
    exit(code) {
      throw new ExitSignal(code | 0);
    },
    write(fd, ptr, len) {
      const start = Number(ptr);
      const count = Number(len);
      if (count <= 0) {
        return 0n;
      }
      const view = new Uint8Array(memory.buffer, start, count);
      if (fd === 1) {
        fs.writeSync(1, view);
      } else if (fd === 2) {
        fs.writeSync(2, view);
      } else {
        return -9n; // EBADF
      }
      return BigInt(count);
    },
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
    fmod(a, b) {
      return a % b;
    },
    fmodf(a, b) {
      return Math.fround(a % b);
    },
  },
};

const { instance } = await WebAssembly.instantiate(bytes, imports);
memory = instance.exports.memory;

try {
  instance.exports._start();
} catch (err) {
  if (err instanceof ExitSignal) {
    exitCode = err.code;
  } else if (err instanceof WebAssembly.RuntimeError && /unreachable/.test(err.message)) {
    console.error(err);
    process.kill(process.pid, "SIGTRAP");
  } else {
    console.error(err);
    process.exit(4);
  }
}

process.exit(exitCode);
