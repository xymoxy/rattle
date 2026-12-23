// The Linux system calls a Rattle program makes by name, over an in-memory file system.
// The library speaks the x86-64 ABI (flag values and struct layouts), whatever the target.
// It touches no host file system, so it works the same in a browser.

const E = {
  PERM: 1, NOENT: 2, BADF: 9, AGAIN: 11, ACCES: 13, FAULT: 14, BUSY: 16, EXIST: 17, XDEV: 18, NOTDIR: 20,
  ISDIR: 21, INVAL: 22, NOTTY: 25, FBIG: 27, NOSPC: 28, SPIPE: 29, PIPE: 32, RANGE: 34, NAMETOOLONG: 36,
  NOSYS: 38, NOTEMPTY: 39, LOOP: 40, NODATA: 61, OVERFLOW: 75, OPNOTSUPP: 95,
};

const O = {
  WRONLY: 0o1, RDWR: 0o2, CREAT: 0o100, EXCL: 0o200, TRUNC: 0o1000, APPEND: 0o2000, NONBLOCK: 0o4000,
  DIRECTORY: 0o200000, NOFOLLOW: 0o400000, CLOEXEC: 0o2000000, PATH: 0o10000000,
};

const S = { IFMT: 0o170000, IFDIR: 0o040000, IFCHR: 0o020000, IFREG: 0o100000, IFLNK: 0o120000, IFIFO: 0o010000 };

const AT_FDCWD = -100;
const AT_SYMLINK_NOFOLLOW = 0x100;
const AT_REMOVEDIR = 0x200;
const AT_SYMLINK_FOLLOW = 0x400;
const AT_EMPTY_PATH = 0x1000;
const PIPE_CAPACITY = 65536;
const MAX_FILE = 1n << 30n;

class Failure {
  constructor(errno) {
    this.errno = errno;
  }
}
const fail = (errno) => {
  throw new Failure(errno);
};

const int = (value) => Number(BigInt.asIntN(32, value));
const uint = (value) => Number(BigInt.asUintN(32, value));
const signed = (value) => BigInt.asIntN(64, value);

const now = () => BigInt(Date.now()) * 1_000_000n;

export function createLinux({ memory, stdin, writeOut, writeErr, yieldThread, sleep, stdoutIsFile = false, processId = 1000 }) {
  let nextInode = 2;
  const makeInode = (mode, parent = null) => {
    const time = now();
    const inode = {
      ino: nextInode++, mode, uid: 1000, gid: 1000, nlink: 1, atime: time, mtime: time, ctime: time,
      data: null, size: 0, entries: null, target: null, parent: null,
    };
    if ((mode & S.IFMT) === S.IFDIR) {
      inode.entries = new Map();
      inode.nlink = 2;
      inode.parent = parent ?? inode;
    } else if ((mode & S.IFMT) === S.IFREG) {
      inode.data = new Uint8Array(0);
    }
    return inode;
  };
  const root = makeInode(S.IFDIR | 0o755);
  let working = root;
  let umask = 0o022;

  const link = (directory, name, inode) => {
    directory.entries.set(name, inode);
    if (inode.entries !== null) {
      inode.parent = directory;
      directory.nlink++;
    }
    directory.mtime = directory.ctime = now();
  };
  const unlink = (directory, name) => {
    const inode = directory.entries.get(name);
    directory.entries.delete(name);
    if (inode.entries !== null) {
      directory.nlink--;
      inode.nlink = 0;
    } else {
      inode.nlink--;
    }
    directory.mtime = directory.ctime = inode.ctime = now();
  };

  const device = (name, kind, minor) => {
    const inode = makeInode(S.IFCHR | 0o666);
    inode.device = kind;
    inode.rdev = 256 + minor;
    return [name, inode];
  };
  const dev = makeInode(S.IFDIR | 0o755, root);
  link(root, "dev", dev);
  for (const [name, inode] of [device("null", "null", 3), device("zero", "zero", 5), device("full", "full", 7),
    device("urandom", "random", 9), device("random", "random", 8)]) {
    link(dev, name, inode);
  }
  const tmp = makeInode(S.IFDIR | 0o1777, root);
  link(root, "tmp", tmp);

  // --- Open files ---
  const files = new Map();
  // Standard input is a file holding all the input, as with `< input`. Standard output is a stream, or a
  // file that `flush` writes out at the end, as with `> output`.
  const standard = (kind, mode, flags) => ({ kind, inode: makeInode(mode), offset: 0, flags });
  const inputFile = { inode: makeInode(S.IFREG | 0o600), offset: 0, flags: 0, lazy: true };
  const outputFile = stdoutIsFile
    ? { inode: makeInode(S.IFREG | 0o600), offset: 0, flags: 1 }
    : standard("stdout", S.IFIFO | 0o600, 1);
  files.set(0, { file: inputFile, cloexec: false });
  files.set(1, { file: outputFile, cloexec: false });
  files.set(2, { file: standard("stderr", S.IFIFO | 0o600, 1), cloexec: false });
  const load = (file) => {
    if (file.lazy && !file.inode.loaded) {
      file.inode.data = stdin();
      file.inode.size = file.inode.data.length;
      file.inode.loaded = true;
    }
    return file;
  };

  const openFile = (fd) => load(files.get(int(fd))?.file ?? fail(E.BADF));
  const addFile = (file, cloexec, from = 0) => {
    let fd = from;
    while (files.has(fd)) {
      fd++;
    }
    if (fd >= 1024) {
      fail(24);
    }
    files.set(fd, { file, cloexec });
    file.references = (file.references ?? 0) + 1;
    return fd;
  };
  const closeFd = (fd) => {
    const entry = files.get(fd) ?? fail(E.BADF);
    files.delete(fd);
    const file = entry.file;
    file.references = (file.references ?? 1) - 1;
    if (file.references <= 0) {
      unlock(file);
    }
    if (file.references <= 0 && file.pipe !== undefined) {
      if (file.writes) {
        file.pipe.writers--;
      } else {
        file.pipe.readers--;
      }
    }
  };

  const unlock = (file) => file.inode.locks?.delete(file);

  // --- Memory ---
  const bytesAt = (pointer, length) => {
    const buffer = memory().buffer;
    const start = Number(pointer);
    const count = Number(length);
    if (start < 0 || count < 0 || start + count > buffer.byteLength || (start === 0 && count > 0)) {
      fail(E.FAULT);
    }
    return new Uint8Array(buffer, start, count);
  };
  const view = (pointer, length) => {
    const bytes = bytesAt(pointer, length);
    return new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  };
  const stringAt = (pointer) => {
    const all = new Uint8Array(memory().buffer);
    const start = Number(pointer);
    if (start === 0 || start >= all.length) {
      fail(E.FAULT);
    }
    const end = all.indexOf(0, start);
    if (end < 0 || end - start >= 4096) {
      fail(E.NAMETOOLONG);
    }
    // Names are bytes, so each byte becomes one character.
    let text = "";
    for (let i = start; i < end; i++) {
      text += String.fromCharCode(all[i]);
    }
    return text;
  };
  const bytesOf = (text) => Uint8Array.from(text, (c) => c.charCodeAt(0));

  // --- Paths ---
  const startOf = (directoryFd, path) => {
    if (path.startsWith("/")) {
      return root;
    }
    if (int(directoryFd) === AT_FDCWD) {
      return working;
    }
    const file = openFile(directoryFd);
    return file.inode.entries !== null ? file.inode : fail(E.NOTDIR);
  };

  // Returns { parent, name, inode }, where `inode` is null if the last part doesn't exist.
  const resolve = (directoryFd, path, followLast, depth = 0, base = null) => {
    if (depth > 40) {
      fail(E.LOOP);
    }
    if (path === "") {
      fail(E.NOENT);
    }
    let directory = base === null || path.startsWith("/") ? startOf(directoryFd, path) : base;
    const parts = path.split("/").filter((part) => part !== "");
    const trailing = path.endsWith("/");
    if (parts.length === 0) {
      return { parent: directory, name: ".", inode: directory, trailing };
    }
    for (let i = 0; i < parts.length; i++) {
      const name = parts[i];
      const last = i === parts.length - 1;
      if (name.length > 255) {
        fail(E.NAMETOOLONG);
      }
      if (directory.entries === null) {
        fail(E.NOTDIR);
      }
      let inode = name === "." ? directory : name === ".." ? directory.parent : directory.entries.get(name) ?? null;
      if (inode !== null && inode.target !== null && (!last || followLast || trailing)) {
        const rest = parts.slice(i + 1).join("/") + (trailing ? "/" : "");
        const joined = rest === "" ? inode.target : `${inode.target}/${rest}`;
        return resolve(directoryFd, joined, followLast, depth + 1, directory);
      }
      if (last) {
        if (inode !== null && trailing && inode.entries === null) {
          fail(E.NOTDIR);
        }
        return { parent: directory, name, inode, trailing };
      }
      if (inode === null) {
        fail(E.NOENT);
      }
      directory = inode;
    }
    return fail(E.NOENT);
  };
  const existing = (directoryFd, path, follow) => resolve(directoryFd, path, follow).inode ?? fail(E.NOENT);
  const inodeFor = (directoryFd, pathPointer, flags) => {
    if ((flags & AT_EMPTY_PATH) !== 0 && (pathPointer === 0n || stringAt(pathPointer) === "")) {
      return int(directoryFd) === AT_FDCWD ? working : openFile(directoryFd).inode;
    }
    return existing(directoryFd, stringAt(pathPointer), (flags & AT_SYMLINK_NOFOLLOW) === 0);
  };

  const pathOf = (directory) => {
    let path = "";
    let at = directory;
    while (at !== root) {
      const parent = at.parent;
      const found = [...parent.entries].find(([, inode]) => inode === at) ?? fail(E.NOENT);
      path = `/${found[0]}${path}`;
      at = parent;
    }
    return path === "" ? "/" : path;
  };

  // --- File contents ---
  const resize = (inode, size) => {
    if (BigInt(size) > MAX_FILE) {
      fail(E.FBIG);
    }
    if (size > inode.data.length) {
      const grown = new Uint8Array(Math.max(size, inode.data.length * 2));
      grown.set(inode.data.subarray(0, inode.size));
      inode.data = grown;
    } else if (size < inode.size) {
      inode.data.fill(0, size, inode.size);
    }
    inode.size = size;
    inode.mtime = inode.ctime = now();
  };

  const readInto = (file, target, at) => {
    const inode = file.inode;
    if (inode.device !== undefined) {
      if (inode.device === "null") {
        return 0;
      }
      if (inode.device === "random") {
        for (let i = 0; i < target.length; i += 65536) {
          crypto.getRandomValues(target.subarray(i, i + 65536));
        }
      } else {
        target.fill(0);
      }
      return target.length;
    }
    if (inode.entries !== null) {
      fail(E.ISDIR);
    }
    const from = at ?? file.offset;
    const count = Math.max(0, Math.min(target.length, inode.size - from));
    target.set(inode.data.subarray(from, from + count));
    if (at === null) {
      file.offset += count;
    }
    return count;
  };

  const writeFrom = (file, source, at) => {
    const inode = file.inode;
    if (file.kind === "stdout") {
      writeOut(source);
      return source.length;
    }
    if (file.kind === "stderr") {
      writeErr(source);
      return source.length;
    }
    if (inode.device !== undefined) {
      return inode.device === "full" ? fail(E.NOSPC) : source.length;
    }
    if (source.length === 0) {
      return 0;
    }
    const from = (file.flags & O.APPEND) !== 0 ? inode.size : at ?? file.offset;
    if (BigInt(from + source.length) > MAX_FILE) {
      fail(E.FBIG);
    }
    if (from + source.length > inode.size) {
      resize(inode, from + source.length);
    }
    inode.data.set(source, from);
    inode.mtime = inode.ctime = now();
    if (at === null) {
      file.offset = from + source.length;
    }
    return source.length;
  };

  const readable = (fd) => ((openFile(fd).flags & 3) !== O.WRONLY ? openFile(fd) : fail(E.BADF));
  const writable = (fd) => ((openFile(fd).flags & 3) !== 0 ? openFile(fd) : fail(E.BADF));

  // Reads or writes a pipe. It waits for the other end by yielding to the other threads.
  const pipeTransfer = (file, pointer, length, writing) => {
    const pipe = file.pipe;
    const attempt = () => {
      if (writing) {
        if (pipe.readers === 0) {
          return -BigInt(E.PIPE);
        }
        const count = Math.min(Number(length), PIPE_CAPACITY - pipe.length);
        if (count === 0 && length !== 0n) {
          return null;
        }
        pipe.chunks.push(bytesAt(pointer, count).slice());
        pipe.length += count;
        return BigInt(count);
      }
      if (pipe.length === 0) {
        return pipe.writers === 0 || length === 0n ? 0n : null;
      }
      const target = bytesAt(pointer, length);
      let done = 0;
      while (done < target.length && pipe.chunks.length > 0) {
        const chunk = pipe.chunks[0];
        const count = Math.min(chunk.length, target.length - done);
        target.set(chunk.subarray(0, count), done);
        done += count;
        if (count === chunk.length) {
          pipe.chunks.shift();
        } else {
          pipe.chunks[0] = chunk.subarray(count);
        }
      }
      pipe.length -= done;
      return BigInt(done);
    };
    const first = attempt();
    if (first !== null) {
      return first;
    }
    if ((file.flags & O.NONBLOCK) !== 0) {
      fail(E.AGAIN);
    }
    const again = async () => {
      for (;;) {
        const yielded = yieldThread();
        // With no other thread to run, give the host a turn before looking again.
        await (yielded ?? new Promise((resolveLater) => setTimeout(resolveLater, 1)));
        const result = attempt();
        if (result !== null) {
          return result;
        }
      }
    };
    return again();
  };

  const vectors = (pointer, count) => {
    const total = int(count);
    if (total < 0 || total > 1024) {
      fail(E.INVAL);
    }
    const out = [];
    for (let i = 0; i < total; i++) {
      const entry = view(pointer + BigInt(i * 16), 16n);
      out.push([entry.getBigUint64(0, true), entry.getBigUint64(8, true)]);
    }
    return out;
  };

  const transferVectors = (file, pointer, count, at, writing) => {
    let done = 0;
    for (const [base, length] of vectors(pointer, count)) {
      if (length === 0n) {
        continue;
      }
      const position = at === null ? null : at + done;
      if (file.pipe !== undefined) {
        if (done > 0 && !writing && file.pipe.length === 0) {
          break;
        }
        const result = pipeTransfer(file, base, length, writing);
        if (typeof result !== "bigint") {
          return done > 0 ? BigInt(done) : result;
        }
        if (result < 0n) {
          return result;
        }
        done += Number(result);
        if (result < length) {
          break;
        }
        continue;
      }
      const part = bytesAt(base, length);
      const moved = writing ? writeFrom(file, part, position) : readInto(file, part, position);
      done += moved;
      if (moved < part.length) {
        break;
      }
    }
    return BigInt(done);
  };

  const offsetOf = (file, offset) => {
    if (file.pipe !== undefined || file.kind !== undefined) {
      fail(E.SPIPE);
    }
    const at = signed(offset);
    return at < 0n || at > MAX_FILE * 4n ? fail(E.INVAL) : Number(at);
  };

  // --- Status ---
  const sizeOf = (inode) =>
    inode.entries !== null ? 4096 : inode.target !== null ? inode.target.length : inode.size;
  // Times before the epoch round down, so the nanoseconds are never negative.
  const nanos = (time) => ((time % 1_000_000_000n) + 1_000_000_000n) % 1_000_000_000n;
  const seconds = (time) => (time - nanos(time)) / 1_000_000_000n;
  const writeStat = (inode, pointer) => {
    const out = view(pointer, 144n);
    bytesAt(pointer, 144n).fill(0);
    out.setBigUint64(0, 1n, true);
    out.setBigUint64(8, BigInt(inode.ino), true);
    out.setBigUint64(16, BigInt(inode.nlink), true);
    out.setUint32(24, inode.mode, true);
    out.setUint32(28, inode.uid, true);
    out.setUint32(32, inode.gid, true);
    out.setBigUint64(40, BigInt(inode.rdev ?? 0), true);
    out.setBigInt64(48, BigInt(sizeOf(inode)), true);
    out.setBigInt64(56, 4096n, true);
    out.setBigInt64(64, BigInt(Math.ceil(sizeOf(inode) / 512)), true);
    [inode.atime, inode.mtime, inode.ctime].forEach((time, i) => {
      out.setBigInt64(72 + i * 16, seconds(time), true);
      out.setBigInt64(80 + i * 16, nanos(time), true);
    });
    return 0n;
  };
  const writeStatx = (inode, pointer) => {
    const out = view(pointer, 256n);
    bytesAt(pointer, 256n).fill(0);
    out.setUint32(0, 0xfff, true);
    out.setUint32(4, 4096, true);
    out.setUint32(16, inode.nlink, true);
    out.setUint32(20, inode.uid, true);
    out.setUint32(24, inode.gid, true);
    out.setUint16(28, inode.mode, true);
    out.setBigUint64(32, BigInt(inode.ino), true);
    out.setBigUint64(40, BigInt(sizeOf(inode)), true);
    out.setBigUint64(48, BigInt(Math.ceil(sizeOf(inode) / 512)), true);
    [[64, inode.atime], [80, inode.ctime], [96, inode.ctime], [112, inode.mtime]].forEach(([at, time]) => {
      out.setBigInt64(at, seconds(time), true);
      out.setUint32(at + 8, Number(nanos(time)), true);
    });
    out.setUint32(128, (inode.rdev ?? 0) >> 8, true);
    out.setUint32(132, (inode.rdev ?? 0) & 0xff, true);
    out.setUint32(136, 8, true);
    out.setUint32(140, 1, true);
    return 0n;
  };

  // --- Calls ---
  const openAt = (directoryFd, pathPointer, rawFlags, rawMode) => {
    const flags = uint(rawFlags);
    const path = stringAt(pathPointer);
    const follow = (flags & O.NOFOLLOW) === 0 && !((flags & O.CREAT) !== 0 && (flags & O.EXCL) !== 0);
    const found = resolve(directoryFd, path, follow);
    let inode = found.inode;
    if (inode === null) {
      if ((flags & O.CREAT) === 0) {
        fail(E.NOENT);
      }
      if (found.trailing) {
        fail(E.ISDIR);
      }
      if (found.parent.nlink === 0) {
        fail(E.NOENT);
      }
      inode = makeInode(S.IFREG | (uint(rawMode) & 0o7777 & ~umask));
      link(found.parent, found.name, inode);
    } else {
      if ((flags & O.CREAT) !== 0 && (flags & O.EXCL) !== 0) {
        fail(E.EXIST);
      }
      if (inode.target !== null && (flags & O.PATH) === 0) {
        fail(E.LOOP);
      }
      if ((flags & O.DIRECTORY) !== 0 && inode.entries === null) {
        fail(E.NOTDIR);
      }
      if ((flags & O.PATH) === 0) {
        const access = flags & 3;
        if (inode.entries !== null && (access !== 0 || (flags & O.CREAT) !== 0)) {
          fail(E.ISDIR);
        }
        const needs = (access === 0 ? 0o400 : access === 1 ? 0o200 : 0o600) | ((flags & O.TRUNC) !== 0 ? 0o200 : 0);
        if ((inode.mode & needs) !== needs) {
          fail(E.ACCES);
        }
        if ((flags & O.TRUNC) !== 0 && inode.data !== null) {
          resize(inode, 0);
        }
      }
    }
    const file = { inode, offset: 0, flags: (flags & O.PATH) !== 0 ? (flags | 3) & ~3 : flags };
    return BigInt(addFile(file, (flags & O.CLOEXEC) !== 0));
  };

  const makeAt = (directoryFd, pathPointer, make) => {
    const found = resolve(directoryFd, stringAt(pathPointer), false);
    if (found.inode !== null) {
      fail(E.EXIST);
    }
    if (found.parent.nlink === 0) {
      fail(E.NOENT);
    }
    link(found.parent, found.name, make(found.parent, found.trailing));
    return 0n;
  };

  const unlinkAt = (directoryFd, pathPointer, rawFlags) => {
    const flags = int(rawFlags);
    if ((flags & ~AT_REMOVEDIR) !== 0) {
      fail(E.INVAL);
    }
    const path = stringAt(pathPointer);
    const found = resolve(directoryFd, path, false);
    const inode = found.inode ?? fail(E.NOENT);
    if ((flags & AT_REMOVEDIR) !== 0) {
      if (found.name === ".") {
        fail(E.INVAL);
      }
      if (found.name === "..") {
        fail(E.NOTEMPTY);
      }
      if (inode.entries === null) {
        fail(E.NOTDIR);
      }
      if (inode.entries.size > 0) {
        fail(E.NOTEMPTY);
      }
    } else if (inode.entries !== null) {
      fail(E.ISDIR);
    }
    unlink(found.parent, found.name);
    return 0n;
  };

  const renameAt = (fromFd, fromPointer, toFd, toPointer, rawFlags) => {
    const flags = uint(rawFlags);
    const from = resolve(fromFd, stringAt(fromPointer), false);
    const moved = from.inode ?? fail(E.NOENT);
    const to = resolve(toFd, stringAt(toPointer), false);
    if ([from.name, to.name].some((name) => name === "." || name === "..")) {
      fail(E.BUSY);
    }
    if (to.trailing && moved.entries === null) {
      fail(E.NOTDIR);
    }
    if ((flags & 2) !== 0) {
      const other = to.inode ?? fail(E.NOENT);
      from.parent.entries.set(from.name, other);
      to.parent.entries.set(to.name, moved);
      if (other.entries !== null) {
        other.parent = from.parent;
      }
      if (moved.entries !== null) {
        moved.parent = to.parent;
      }
      return 0n;
    }
    if ((flags & 1) !== 0 && to.inode !== null) {
      fail(E.EXIST);
    }
    if (to.inode === moved) {
      return 0n;
    }
    if (moved.entries !== null) {
      for (let at = to.parent; at !== root; at = at.parent) {
        if (at === moved) {
          fail(E.INVAL);
        }
      }
    }
    if (to.inode !== null) {
      if (moved.entries !== null) {
        if (to.inode.entries === null) {
          fail(E.NOTDIR);
        }
        if (to.inode.entries.size > 0) {
          fail(E.NOTEMPTY);
        }
      } else if (to.inode.entries !== null) {
        fail(E.ISDIR);
      }
      unlink(to.parent, to.name);
    } else if (to.parent.nlink === 0) {
      fail(E.NOENT);
    }
    from.parent.entries.delete(from.name);
    if (moved.entries !== null) {
      from.parent.nlink--;
    }
    from.parent.mtime = from.parent.ctime = now();
    link(to.parent, to.name, moved);
    moved.ctime = now();
    return 0n;
  };

  const setTimes = (inode, pointer) => {
    const time = now();
    let access = time;
    let modification = time;
    if (pointer !== 0n) {
      const spec = view(pointer, 32n);
      const read = (at, old) => {
        const nanoseconds = spec.getBigInt64(at + 8, true);
        if (nanoseconds === 0x3fffffffn) {
          return time;
        }
        if (nanoseconds === 0x3ffffffen) {
          return old;
        }
        if (nanoseconds < 0n || nanoseconds >= 1_000_000_000n) {
          fail(E.INVAL);
        }
        return spec.getBigInt64(at, true) * 1_000_000_000n + nanoseconds;
      };
      access = read(0, inode.atime);
      modification = read(16, inode.mtime);
    }
    inode.atime = access;
    inode.mtime = modification;
    inode.ctime = time;
    return 0n;
  };

  const chmod = (inode, mode) => {
    inode.mode = (inode.mode & S.IFMT) | (uint(mode) & 0o7777);
    inode.ctime = now();
    return 0n;
  };
  const chown = (inode, user, group) => {
    const ids = [int(user), int(group)];
    if ((ids[0] !== -1 && ids[0] !== inode.uid) || (ids[1] !== -1 && ids[1] !== inode.gid)) {
      fail(E.PERM);
    }
    return 0n;
  };

  const calls = {
    read: (fd, pointer, length) => {
      const file = readable(fd);
      return file.pipe !== undefined
        ? pipeTransfer(file, pointer, length, false)
        : BigInt(readInto(file, bytesAt(pointer, length), null));
    },
    write: (fd, pointer, length) => {
      const file = writable(fd);
      return file.pipe !== undefined
        ? pipeTransfer(file, pointer, length, true)
        : BigInt(writeFrom(file, bytesAt(pointer, length), null));
    },
    pread64: (fd, pointer, length, offset) => {
      const file = readable(fd);
      return BigInt(readInto(file, bytesAt(pointer, length), offsetOf(file, offset)));
    },
    pwrite64: (fd, pointer, length, offset) => {
      const file = writable(fd);
      return BigInt(writeFrom(file, bytesAt(pointer, length), offsetOf(file, offset)));
    },
    readv: (fd, pointer, count) => transferVectors(readable(fd), pointer, count, null, false),
    writev: (fd, pointer, count) => transferVectors(writable(fd), pointer, count, null, true),
    preadv: (fd, pointer, count, offset) => {
      const file = readable(fd);
      return transferVectors(file, pointer, count, offsetOf(file, offset), false);
    },
    pwritev: (fd, pointer, count, offset) => {
      const file = writable(fd);
      return transferVectors(file, pointer, count, offsetOf(file, offset), true);
    },
    // An offset of -1 means the file's own, and RWF_APPEND writes at the end.
    preadv2: (fd, pointer, count, offset, _high, flags) =>
      signed(offset) === -1n ? calls.readv(fd, pointer, count) : calls.preadv(fd, pointer, count, offset),
    pwritev2: (fd, pointer, count, offset, _high, rawFlags) => {
      const file = writable(fd);
      const flags = uint(rawFlags);
      if ((flags & ~0x1f) !== 0) {
        fail(E.OPNOTSUPP);
      }
      const before = file.flags;
      if ((flags & 0x10) !== 0) {
        file.flags |= O.APPEND;
      }
      try {
        return signed(offset) === -1n ? calls.writev(fd, pointer, count) : calls.pwritev(fd, pointer, count, offset);
      } finally {
        file.flags = before;
      }
    },
    openat: openAt,
    open: (path, flags, mode) => openAt(BigInt(AT_FDCWD), path, flags, mode),
    close: (fd) => {
      closeFd(int(fd));
      return 0n;
    },
    lseek: (fd, offset, whence) => {
      const file = openFile(fd);
      if (file.pipe !== undefined || file.kind !== undefined) {
        fail(E.SPIPE);
      }
      const from = [0, file.offset, file.inode.size][int(whence)] ?? fail(E.INVAL);
      const target = signed(offset) + BigInt(from);
      if (target < 0n || target > 0x7fffffffffffn) {
        fail(E.INVAL);
      }
      file.offset = Number(target);
      return target;
    },
    ftruncate: (fd, length) => {
      const file = openFile(fd);
      if ((file.flags & 3) === 0 || file.inode.data === null || signed(length) < 0n) {
        fail(E.INVAL);
      }
      resize(file.inode, Number(length));
      return 0n;
    },
    truncate: (path, length) => {
      const inode = existing(BigInt(AT_FDCWD), stringAt(path), true);
      if (inode.entries !== null) {
        fail(E.ISDIR);
      }
      if (signed(length) < 0n || inode.data === null) {
        fail(E.INVAL);
      }
      resize(inode, Number(length));
      return 0n;
    },
    fallocate: (fd, mode, offset, length) => {
      const file = writable(fd);
      if (int(mode) !== 0) {
        fail(E.OPNOTSUPP);
      }
      const end = Number(offset + length);
      if (end > file.inode.size) {
        resize(file.inode, end);
      }
      return 0n;
    },
    fsync: (fd) => (openFile(fd).pipe !== undefined || openFile(fd).kind !== undefined ? fail(E.INVAL) : 0n),
    fdatasync: (fd) => calls.fsync(fd),
    sync: () => 0n,
    syncfs: (fd) => (openFile(fd), 0n),
    fadvise64: (fd) => (openFile(fd), 0n),
    flock: (fd, operation) => {
      const file = openFile(fd);
      const kind = int(operation) & ~4;
      if (kind === 8) {
        unlock(file);
        return 0n;
      }
      if (kind !== 1 && kind !== 2) {
        fail(E.INVAL);
      }
      // A conversion gives up the old lock first.
      unlock(file);
      const take = () => {
        const holders = (file.inode.locks ??= new Map());
        if ([...holders.values()].some((held) => held === 2 || kind === 2)) {
          return false;
        }
        holders.set(file, kind);
        return true;
      };
      if (take()) {
        return 0n;
      }
      if ((int(operation) & 4) !== 0) {
        fail(E.AGAIN);
      }
      const again = async () => {
        while (!take()) {
          await (yieldThread() ?? new Promise((resolveLater) => setTimeout(resolveLater, 1)));
        }
        return 0n;
      };
      return again();
    },
    fstat: (fd, out) => writeStat(openFile(fd).inode, out),
    newfstatat: (fd, path, out, flags) => writeStat(inodeFor(fd, path, int(flags)), out),
    statx: (fd, path, flags, _mask, out) => writeStatx(inodeFor(fd, path, int(flags)), out),
    mkdirat: (fd, path, mode) =>
      makeAt(fd, path, (parent) => makeInode(S.IFDIR | (uint(mode) & 0o1777 & ~umask), parent)),
    mkdir: (path, mode) => calls.mkdirat(BigInt(AT_FDCWD), path, mode),
    unlinkat: unlinkAt,
    unlink: (path) => unlinkAt(BigInt(AT_FDCWD), path, 0n),
    rmdir: (path) => unlinkAt(BigInt(AT_FDCWD), path, BigInt(AT_REMOVEDIR)),
    renameat: (fromFd, from, toFd, to) => renameAt(fromFd, from, toFd, to, 0n),
    renameat2: renameAt,
    rename: (from, to) => renameAt(BigInt(AT_FDCWD), from, BigInt(AT_FDCWD), to, 0n),
    symlinkat: (target, fd, path) => {
      const text = stringAt(target);
      if (text === "") {
        fail(E.NOENT);
      }
      return makeAt(fd, path, (_parent, trailing) => {
        if (trailing) {
          fail(E.NOENT);
        }
        const inode = makeInode(S.IFLNK | 0o777);
        inode.target = text;
        return inode;
      });
    },
    linkat: (fromFd, from, toFd, to, flags) => {
      const inode =
        (int(flags) & AT_EMPTY_PATH) !== 0 && stringAt(from) === ""
          ? openFile(fromFd).inode
          : existing(fromFd, stringAt(from), (int(flags) & AT_SYMLINK_FOLLOW) !== 0);
      if (inode.entries !== null) {
        fail(E.PERM);
      }
      makeAt(toFd, to, () => inode);
      inode.nlink++;
      inode.ctime = now();
      return 0n;
    },
    readlinkat: (fd, path, out, size) => {
      if (int(size) <= 0) {
        fail(E.INVAL);
      }
      const inode = existing(fd, stringAt(path), false);
      if (inode.target === null) {
        fail(E.INVAL);
      }
      const bytes = bytesOf(inode.target).subarray(0, Number(size));
      bytesAt(out, bytes.length).set(bytes);
      return BigInt(bytes.length);
    },
    readlink: (path, out, size) => calls.readlinkat(BigInt(AT_FDCWD), path, out, size),
    getdents64: (fd, out, size) => {
      const file = openFile(fd);
      const inode = file.inode;
      if (inode.entries === null) {
        fail(E.NOTDIR);
      }
      if (inode.nlink === 0) {
        fail(E.NOENT);
      }
      // A snapshot, so that removing entries between calls skips nothing.
      if (file.offset === 0 || file.listing === undefined) {
        file.listing = [[".", inode], ["..", inode.parent], ...inode.entries];
      }
      let done = 0;
      const total = Number(uint(size));
      while (file.offset < file.listing.length) {
        const [name, entry] = file.listing[file.offset];
        const length = (19 + name.length + 1 + 7) & ~7;
        if (done + length > total) {
          if (done === 0) {
            fail(E.INVAL);
          }
          break;
        }
        const record = bytesAt(out + BigInt(done), length);
        record.fill(0);
        const header = view(out + BigInt(done), length);
        header.setBigUint64(0, BigInt(entry.ino), true);
        header.setBigUint64(8, BigInt(file.offset + 1), true);
        header.setUint16(16, length, true);
        header.setUint8(18, (entry.mode & S.IFMT) >> 12);
        record.set(bytesOf(name), 19);
        done += length;
        file.offset++;
      }
      return BigInt(done);
    },
    getcwd: (out, size) => {
      if (working.nlink === 0) {
        fail(E.NOENT);
      }
      const bytes = bytesOf(`${pathOf(working)}\0`);
      if (bytes.length > Number(size)) {
        fail(E.RANGE);
      }
      bytesAt(out, bytes.length).set(bytes);
      return BigInt(bytes.length);
    },
    chdir: (path) => {
      const inode = existing(BigInt(AT_FDCWD), stringAt(path), true);
      working = inode.entries !== null ? inode : fail(E.NOTDIR);
      return 0n;
    },
    fchdir: (fd) => {
      const inode = openFile(fd).inode;
      working = inode.entries !== null ? inode : fail(E.NOTDIR);
      return 0n;
    },
    fchmod: (fd, mode) => chmod(openFile(fd).inode, mode),
    fchmodat: (fd, path, mode) => chmod(existing(fd, stringAt(path), true), mode),
    fchmodat2: (fd, path, mode, flags) => chmod(inodeFor(fd, path, int(flags)), mode),
    chmod: (path, mode) => calls.fchmodat(BigInt(AT_FDCWD), path, mode),
    fchown: (fd, user, group) => chown(openFile(fd).inode, user, group),
    fchownat: (fd, path, user, group, flags) => chown(inodeFor(fd, path, int(flags)), user, group),
    chown: (path, user, group) => chown(existing(BigInt(AT_FDCWD), stringAt(path), true), user, group),
    lchown: (path, user, group) => chown(existing(BigInt(AT_FDCWD), stringAt(path), false), user, group),
    utimensat: (fd, path, times, flags) => {
      const inode = path === 0n ? openFile(fd).inode : inodeFor(fd, path, int(flags));
      return setTimes(inode, times);
    },
    faccessat: (fd, path, mode) => calls.faccessat2(fd, path, mode, 0n),
    faccessat2: (fd, path, mode, flags) => {
      const inode = inodeFor(fd, path, int(flags) & (AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH));
      const wanted = int(mode);
      if (((inode.mode >> 6) & wanted) !== wanted) {
        fail(E.ACCES);
      }
      return 0n;
    },
    access: (path, mode) => calls.faccessat2(BigInt(AT_FDCWD), path, mode, 0n),
    umask: (mask) => {
      const old = umask;
      umask = uint(mask) & 0o777;
      return BigInt(old);
    },
    // Copies what a pipe holds into another, and leaves it where it was.
    tee: (from, to, length, _flags) => {
      const source = readable(from);
      const target = writable(to);
      if (source.pipe === undefined || target.pipe === undefined || source.pipe === target.pipe) {
        fail(E.INVAL);
      }
      let left = Math.min(Number(BigInt.asUintN(64, length)), PIPE_CAPACITY - target.pipe.length);
      let done = 0;
      for (const chunk of source.pipe.chunks) {
        if (left === 0) {
          break;
        }
        const count = Math.min(chunk.length, left);
        target.pipe.chunks.push(chunk.slice(0, count));
        target.pipe.length += count;
        left -= count;
        done += count;
      }
      return BigInt(done);
    },
    // Between two pipes only, and without offsets.
    splice: (from, fromOffset, to, toOffset, length, flags) => {
      const source = readable(from);
      const target = writable(to);
      if (source.pipe === undefined || target.pipe === undefined || source.pipe === target.pipe) {
        fail(E.INVAL);
      }
      if (fromOffset !== 0n || toOffset !== 0n) {
        fail(E.SPIPE);
      }
      const count = calls.tee(from, to, length, flags);
      let left = Number(count);
      while (left > 0) {
        const chunk = source.pipe.chunks[0];
        const taken = Math.min(chunk.length, left);
        if (taken === chunk.length) {
          source.pipe.chunks.shift();
        } else {
          source.pipe.chunks[0] = chunk.subarray(taken);
        }
        source.pipe.length -= taken;
        left -= taken;
      }
      return count;
    },
    // Sets hold one bit for each descriptor. Nothing here waits: a call that would is refused.
    select: (count, readSet, writeSet, errorSet, timeout) => {
      const total = int(count);
      if (total < 0) {
        fail(E.INVAL);
      }
      let ready = 0;
      const answers = [];
      [readSet, writeSet, errorSet].forEach((set, which) => {
        if (set === 0n) {
          return;
        }
        const bits = bytesAt(set, BigInt(Math.ceil(Math.min(total, 1024) / 8))).slice();
        answers.push([set, bits]);
        for (let fd = 0; fd < Math.min(total, 1024); fd++) {
          const mask = 1 << (fd % 8);
          if ((bits[fd >> 3] & mask) === 0) {
            continue;
          }
          const file = files.get(fd)?.file;
          if (file === undefined) {
            fail(E.BADF);
          }
          const pipe = file.pipe;
          const now = which === 2 ? false
            : pipe === undefined ? true
              : which === 0 ? !file.writes && (pipe.length > 0 || pipe.writers === 0)
                : file.writes && (pipe.length < PIPE_CAPACITY || pipe.readers === 0);
          if (now) {
            ready += 1;
          } else {
            bits[fd >> 3] &= ~mask;
          }
        }
      });
      if (ready === 0 && (timeout === 0n || view(timeout, 16n).getBigInt64(0, true) !== 0n
        || view(timeout, 16n).getBigInt64(8, true) !== 0n)) {
        fail(E.NOSYS);
      }
      for (const [set, bits] of answers) {
        bytesAt(set, BigInt(bits.length)).set(bits);
      }
      return BigInt(ready);
    },
    close_range: (first, last, flags) => {
      if ((uint(flags) & ~6) !== 0 || uint(first) > uint(last)) {
        fail(E.INVAL);
      }
      for (const [fd, entry] of [...files]) {
        if (fd >= uint(first) && fd <= uint(last)) {
          if ((uint(flags) & 4) !== 0) {
            entry.cloexec = true;
          } else {
            closeFd(fd);
          }
        }
      }
      return 0n;
    },
    gettimeofday: (time, _zone) => {
      const now = Date.now();
      if (time !== 0n) {
        const target = view(time, 16n);
        target.setBigInt64(0, BigInt(Math.floor(now / 1000)), true);
        target.setBigInt64(8, BigInt((now % 1000) * 1000), true);
      }
      return 0n;
    },
    pselect6: (count, readSet, writeSet, errorSet, timeout, _mask) =>
      calls.select(count, readSet, writeSet, errorSet, timeout),
    dup: (fd) => BigInt(addFile(openFile(fd), false)),
    dup2: (fd, target) => (int(fd) === int(target) ? (openFile(fd), target) : calls.dup3(fd, target, 0n)),
    dup3: (fd, target, flags) => {
      const file = openFile(fd);
      const to = int(target);
      if (to === int(fd)) {
        fail(E.INVAL);
      }
      if (to < 0 || to >= 1024) {
        fail(E.BADF);
      }
      if (files.has(to)) {
        closeFd(to);
      }
      files.set(to, { file, cloexec: (uint(flags) & O.CLOEXEC) !== 0 });
      file.references = (file.references ?? 0) + 1;
      return BigInt(to);
    },
    fcntl: (fd, command, argument) => {
      const file = openFile(fd);
      const entry = files.get(int(fd));
      switch (int(command)) {
        case 0:
          return BigInt(addFile(file, false, int(argument)));
        case 1030:
          return BigInt(addFile(file, true, int(argument)));
        case 1:
          return entry.cloexec ? 1n : 0n;
        case 2:
          entry.cloexec = (int(argument) & 1) !== 0;
          return 0n;
        case 3:
          return BigInt(file.flags & ~(O.CREAT | O.EXCL | O.TRUNC | O.CLOEXEC));
        case 4: {
          const settable = O.APPEND | O.NONBLOCK;
          file.flags = (file.flags & ~settable) | (int(argument) & settable);
          return 0n;
        }
        default:
          return fail(E.INVAL);
      }
    },
    symlink: (target, path) => calls.symlinkat(target, BigInt(AT_FDCWD), path),
    link: (from, to) => calls.linkat(BigInt(AT_FDCWD), from, BigInt(AT_FDCWD), to, 0n),
    pipe: (out) => calls.pipe2(out, 0n),
    clock_nanosleep: (clock, flags, asked, _left) => {
      const spec = view(asked, 16n);
      const seconds = spec.getBigInt64(0, true);
      const nanoseconds = spec.getBigInt64(8, true);
      if (seconds < 0n || nanoseconds < 0n || nanoseconds >= 1_000_000_000n) {
        fail(E.INVAL);
      }
      let left = seconds * 1_000_000_000n + nanoseconds;
      // An absolute time counts from the epoch of its clock.
      if ((int(flags) & 1) !== 0) {
        left -= int(clock) === 0 ? now() : BigInt(Math.round(performance.now() * 1e6));
      }
      return sleep(left > 0n ? left : 0n);
    },
    // Both offsets are optional pointers, and a file without one moves its own.
    copy_file_range: (from, fromOffset, to, toOffset, length, _flags) => {
      const source = readable(from);
      const target = writable(to);
      if (source.inode.data === null || target.inode.data === null || (target.flags & O.APPEND) !== 0) {
        fail(target.inode.data === null || source.inode.data === null ? E.INVAL : E.BADF);
      }
      const at = (file, pointer) => (pointer === 0n ? file.offset : offsetOf(file, view(pointer, 8n).getBigInt64(0, true)));
      const readAt = at(source, fromOffset);
      const writeAt = at(target, toOffset);
      const count = Math.max(0, Math.min(Number(length), source.inode.size - readAt));
      const moved = writeFrom(target, source.inode.data.slice(readAt, readAt + count), writeAt);
      for (const [file, pointer, start] of [[source, fromOffset, readAt], [target, toOffset, writeAt]]) {
        if (pointer === 0n) {
          file.offset = start + moved;
        } else {
          view(pointer, 8n).setBigInt64(0, BigInt(start + moved), true);
        }
      }
      return BigInt(moved);
    },
    poll: (entries, count, milliseconds) => {
      const total = Number(uint(count));
      if (total > 1024) {
        fail(E.INVAL);
      }
      const look = () => {
        let ready = 0;
        for (let i = 0; i < total; i++) {
          const entry = view(entries + BigInt(i * 8), 8n);
          const fd = entry.getInt32(0, true);
          const wanted = entry.getInt16(4, true);
          let events = 0;
          if (fd >= 0) {
            const file = files.get(fd)?.file;
            if (file === undefined) {
              events = 0x20;
            } else if (file.pipe !== undefined) {
              const pipe = file.pipe;
              if (file.writes) {
                events = (pipe.length < PIPE_CAPACITY ? 4 & wanted : 0) | (pipe.readers === 0 ? 8 : 0);
              } else {
                events = (pipe.length > 0 ? 1 & wanted : 0) | (pipe.writers === 0 ? 0x10 : 0);
              }
            } else {
              events = wanted & 5;
            }
          }
          entry.setInt16(6, events, true);
          ready += events !== 0 ? 1 : 0;
        }
        return ready;
      };
      const timeout = int(milliseconds);
      const first = look();
      if (first > 0 || timeout === 0) {
        return BigInt(first);
      }
      const deadline = timeout < 0 ? Infinity : performance.now() + timeout;
      const again = async () => {
        for (;;) {
          await (yieldThread() ?? new Promise((resolveLater) => setTimeout(resolveLater, 1)));
          const ready = look();
          if (ready > 0 || performance.now() >= deadline) {
            return BigInt(ready);
          }
        }
      };
      return again();
    },
    pipe2: (out, rawFlags) => {
      const flags = uint(rawFlags);
      const pipe = { chunks: [], length: 0, readers: 1, writers: 1 };
      const inode = makeInode(S.IFIFO | 0o600);
      const ends = [false, true].map((writes) =>
        addFile({ inode, offset: 0, flags: (writes ? 1 : 0) | (flags & O.NONBLOCK), pipe, writes },
          (flags & O.CLOEXEC) !== 0));
      const target = view(out, 8n);
      target.setInt32(0, ends[0], true);
      target.setInt32(4, ends[1], true);
      return 0n;
    },
    ioctl: (fd) => (openFile(fd), fail(E.NOTTY)),
    ioctl_tcgets: (fd) => (openFile(fd), fail(E.NOTTY)),
    getpid: () => BigInt(processId),
    getppid: () => 1n,
    getuid: () => 1000n,
    geteuid: () => 1000n,
    getgid: () => 1000n,
    getegid: () => 1000n,
    rt_sigprocmask: () => 0n,
    rt_sigprocmask_block: () => 0n,
    sched_yield: () => {
      const yielded = yieldThread();
      return yielded === undefined ? 0n : yielded.then(() => 0n);
    },
  };

  return {
    flush() {
      if (stdoutIsFile) {
        writeOut(outputFile.inode.data.subarray(0, outputFile.inode.size));
        outputFile.inode.size = 0;
      }
    },
    // Makes a directory and its parents, for the paths a program is given.
    makeDirectories(path) {
      let directory = root;
      for (const name of path.split("/").filter((part) => part !== "")) {
        let next = directory.entries.get(name);
        if (next === undefined) {
          next = makeInode(S.IFDIR | 0o755, directory);
          link(directory, name, next);
        }
        directory = next;
      }
    },
    // Returns the result, or minus the error number. A call that has to wait returns a promise of it.
    call(name, args) {
      // The library names each `fcntl` after its command, which it also passes.
      const known = name.startsWith("fcntl_") ? "fcntl" : name.startsWith("close_range_") ? "close_range" : name;
      const handler = Object.hasOwn(calls, known) ? calls[known] : null;
      if (handler === null) {
        return -BigInt(E.NOSYS);
      }
      try {
        return handler(...args);
      } catch (error) {
        if (error instanceof Failure) {
          return -BigInt(error.errno);
        }
        throw error;
      }
    },
  };
}
