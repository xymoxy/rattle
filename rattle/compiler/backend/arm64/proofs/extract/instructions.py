# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Reads an A64 word that the emitter gives, and says in AnTT what it does to the processor."""

CC="eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv".split()
def f(w,s,n): return (w>>s)&((1<<n)-1)
def R(i): return f"(x cpu {i} % 2 ^ 64)"
def put(d,v,c="cpu"): return f"put {d} ({v}) {c}" if c=="cpu" else f"put {d} ({v}) ({c})"
def desc(w):
    d,n,m=f(w,0,5),f(w,5,5),f(w,16,5)
    top=w>>21
    if top==0x8B000000>>21: return "add",put(d,f"x cpu {n} + x cpu {m}")
    if top==0xCB000000>>21: return "sub",put(d,f"x cpu {n} % 2 ^ 64 + (2 ^ 64 - x cpu {m} % 2 ^ 64)")
    if top==0xAB000000>>21:
        return "adds",put(d,f"x cpu {n} + x cpu {m}",f"set_flags (add_with_carry 64 {R(n)} {R(m)} false).1 cpu")
    if top==0xEB000000>>21:
        fl=f"set_flags (sub_with_borrow 64 {R(n)} {R(m)} true).1 cpu"
        if d==31: return "cmp",f"skip ({fl})"
        return "subs",put(d,f"x cpu {n} % 2 ^ 64 + (2 ^ 64 - x cpu {m} % 2 ^ 64)",fl)
    if w>>22==0xF1000000>>22 and d==31:
        return "cmpi",f"skip (set_flags (sub_with_borrow 64 {R(n)} {f(w,10,12)} true).1 cpu)"
    if top==0x8A000000>>21: return "and",put(d,f"bit_and {R(n)} {R(m)}")
    if top==0xAA000000>>21: return ("mov",put(d,f"x cpu {m}")) if n==31 else ("orr",put(d,f"bit_or {R(n)} {R(m)}"))
    if top==0xCA000000>>21: return "eor",put(d,f"bit_xor {R(n)} {R(m)}")
    if top==0xAA200000>>21: return "mvn",put(d,f"2 ^ 64 - 1 - x cpu {m} % 2 ^ 64")
    if top==0x9AC00000>>21:
        o=f(w,10,6); nm={8:"lsl",9:"lsr",10:"asr",11:"ror",2:"udiv",3:"sdiv"}[o]
        return nm+"v",put(d,f"{'shift_'+nm if o>3 else nm+'_op'} 64 {R(n)} {R(m)}")
    if top==0x1AC00000>>21: return "ror32",put(d,f"shift_ror 32 (x cpu {n} % 2 ^ 32) (x cpu {m} % 2 ^ 32)")
    if w>>22 in (0xD3400000>>22,0x93400000>>22):
        s=w>>22==0x93400000>>22; r,i=f(w,16,6),f(w,10,6)
        if r==0: return ("sxt" if s else "uxt"),put(d,f"sign_extend {i+1} 64 (x cpu {n})" if s else f"x cpu {n} % 2 ^ {i+1}")
        return ("sbfm" if s else "ubfm"),put(d,f"{'s' if s else 'u'}bfm_op 64 {R(n)} {r} {i}")
    if w>>23==0xD2800000>>23: return "movz",put(d,str(f(w,5,16)<<(16*f(w,21,2))))
    if w>>23==0x92800000>>23: return "movn",put(d,str((2**64-1)-(f(w,5,16)<<(16*f(w,21,2)))))
    if w>>23==0xF2800000>>23:
        h=f(w,21,2); return "movk",put(d,f"bit_or (bit_and {R(d)} {2**64-1-(0xffff<<(16*h))}) {f(w,5,16)<<(16*h)}")
    if top==0x9B000000>>21:
        a=f(w,10,5)
        if w>>15&1: return "msub",put(d,f"msub_op 64 {R(n)} {R(m)} {R(a)}")
        return "mul",put(d,f"{R(n)} * {R(m)}")
    if top==0x9BC00000>>21: return "umulh",put(d,f"umulh_op {R(n)} {R(m)}")
    if top==0x9B400000>>21: return "smulh",put(d,f"smulh_op {R(n)} {R(m)}")
    if top==0x9A800000>>21:
        c=CC[f(w,12,4)]
        if f(w,10,2)==1: return "cset",put(d,f"cond (cond_holds {c} cpu.registers.nzcv) 0 1")
        return "csel",put(d,f"cond (cond_holds {c} cpu.registers.nzcv) (x cpu {n}) (x cpu {m})")
    if w>>24==0x54: return "bcond",f"jump (cond_holds {CC[f(w,0,4)]} cpu.registers.nzcv) {f(w,5,19)} cpu"
    if w>>24 in(0xB4,0xB5): return "cb",f"jump ({'not ' if w>>24==0xB5 else ''}(eqb (x cpu {d} % 2 ^ 64) 0)) {f(w,5,19)} cpu" .replace("(not (eqb","(not (eqb")
    return None,None
