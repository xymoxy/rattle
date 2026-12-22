#!/usr/bin/env node
// Minimal memory64 WASM runner for the Rattle wasm64 spike.
// Usage: node run_wasm.mjs <file.wasm>

import fs from "node:fs";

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

let memory = null;
let exitCode = 0;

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
      const view = new Uint8Array(memory.buffer, start, count);
      if (fd === 1) {
        process.stdout.write(view);
      } else if (fd === 2) {
        process.stderr.write(view);
      } else {
        return -9n; // EBADF
      }
      return BigInt(count);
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
  } else {
    console.error(err);
    process.exit(4);
  }
}

process.exit(exitCode);
