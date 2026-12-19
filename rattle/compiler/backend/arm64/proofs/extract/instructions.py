# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Reads an A64 word that the emitter gives, and says in AnTT what it does to the processor."""

CC="eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv".split()
def f(w,s,n): return (w>>s)&((1<<n)-1)
def R(i): return "0" if i==31 else f"(x cpu {i} % 2 ^ 64)"
def RR(i): return "0" if i==31 else f"(x cpu {i} % 2 ^ 64 % 2 ^ 64)"
def X(i): return "0" if i==31 else f"x cpu {i}"
def signed(v,bits): return v+2**64-2**bits if v>>(bits-1) else v
FMT={0:("binary32",32),1:("binary64",64)}
def put_v(d,v): return f"put_v {d} ({v}) cpu"
FP2={2:"fp_add",3:"fp_sub",0:"fp_mul",1:"fp_div",4:"fp_max",5:"fp_min",6:"fp_maxnm",7:"fp_minnm"}
WAY={8:"ties_even",9:"toward_positive",10:"toward_negative",11:"toward_zero",12:"ties_away"}
def desc_float(w):
    d,n,m=f(w,0,5),f(w,5,5),f(w,16,5); ty=f(w,22,2)
    if w>>24 not in (0x1E,0x9E) or ty>1: return None
    F,B=FMT[ty]; wide=w>>31
    if f(w,21,1)==0: return None
    if f(w,10,6)==0:
        rmode,op=f(w,19,2),f(w,16,3)
        if (rmode,op)==(0,7): return "fmov_to_v",put_v(d,f"{X(n)} % 2 ^ 64 % 2 ^ {B}")
        if (rmode,op)==(0,6): return "fmov_to_x",put(d,f"cpu.registers.v {n} % 2 ^ {B}")
        if not wide: return None
        if (rmode,op)==(0,2): return "scvtf",put_v(d,f"scvtf 64 {F} {RR(n)}")
        if (rmode,op)==(0,3): return "ucvtf",put_v(d,f"ucvtf 64 {F} {RR(n)}")
        if (rmode,op)==(3,0): return "fcvtzs",put(d,f"fcvtzs {F} 64 (cpu.registers.v {n})")
        if (rmode,op)==(3,1): return "fcvtzu",put(d,f"fcvtzu {F} 64 (cpu.registers.v {n})")
        return None
    if wide: return None
    if f(w,10,6)==8: return "fcmp",f"skip (set_flags (fp_cmp {F} (cpu.registers.v {n}) (cpu.registers.v {m})) cpu)"
    if f(w,10,2)==2 and f(w,12,4) in FP2: return FP2[f(w,12,4)],put_v(d,f"{FP2[f(w,12,4)]} {F} (cpu.registers.v {n}) (cpu.registers.v {m})")
    if f(w,10,5)==16:
        o=f(w,15,6); a=f"(cpu.registers.v {n})"
        if o==1: return "fabs",put_v(d,f"fp_abs {F} {a}")
        if o==2: return "fneg",put_v(d,f"fp_neg {F} {a}")
        if o==3: return "fsqrt",put_v(d,f"fp_sqrt {F} {a}")
        if o in (4,5): return "fcvt",put_v(d,f"fp_cvt {F} {FMT[o-4][0]} {a}")
        if o in WAY: return "frint",put_v(d,f"fp_rint {WAY[o]} {F} {a}")
    return None
def put(d,v,c="cpu"): return f"put {d} ({v}) {c}" if c=="cpu" else f"put {d} ({v}) ({c})"
def desc(w):
    d,n,m=f(w,0,5),f(w,5,5),f(w,16,5)
    top=w>>21
    if desc_float(w): return desc_float(w)
    if w>>10==0x0E205800>>10: return "cnt_8b",put_v(d,f"cnt8 (cpu.registers.v {n})")
    if w>>10==0x0E31B800>>10: return "addv_8b",put_v(d,f"addv8 (cpu.registers.v {n})")
    if w>>10==0x0E013C00>>10: return "umov_b0",put(d,f"get_lane 8 (cpu.registers.v {n}) 0")
    if w>>26==5: return "b",f"jump true {signed(f(w,0,26),26)} cpu"
    c="cond cpu.registers.nzcv.c 1 0"
    for base,k in ((0x9A000000,"adc"),(0xBA000000,"adcs"),(0xDA000000,"sbc"),(0xFA000000,"sbcs")):
        if w>>21==base>>21 and f(w,10,6)==0:
            sub=k[0]=="s"
            v=f"{R(n)} + (2 ^ 64 - 1 - {R(m)}) + {c}" if sub else f"{R(n)} + {R(m)} + {c}"
            fl=f"set_flags ({'sub_with_borrow' if sub else 'add_with_carry'} 64 {R(n)} {R(m)} cpu.registers.nzcv.c).1 cpu"
            return (k,put(d,v,fl)) if k[-1]=="s" and len(k)==4 else (k,put(d,v))
    if w>>22 in (0x91000000>>22,0xD1000000>>22) and n!=31 and d!=31:
        i=f(w,10,12)
        return ("addi",put(d,f"{X(n)} + {i}")) if w>>22==0x91000000>>22 else ("subi",put(d,f"{R(n)} + (2 ^ 64 - {i})"))
    if w>>12==0xDAC00000>>12 and f(w,10,2)==0 and f(w,12,9)==0: return "rbit",put(d,f"mirrored 64 ({RR(n)} % 2 ^ 64) 0")
    if w>>10==0xDAC01000>>10: return "clz",put(d,f"leading 64 ({RR(n)} % 2 ^ 64)")
    if w>>10==0xDAC00C00>>10: return "rev64",put(d,f"rev64_op {RR(n)}")
    if w>>10==0x5AC00400>>10: return "rev16",put(d,f"rev16_op 32 (x cpu {n} % 2 ^ 64 % 2 ^ 32)")
    if w>>10==0x5AC00800>>10: return "rev32",put(d,f"rev32_op (x cpu {n} % 2 ^ 64 % 2 ^ 32 % 2 ^ 32) % 2 ^ 32 % 2 ^ 32")
    if top==0x8B000000>>21: return "add",put(d,f"x cpu {n} + x cpu {m}")
    if top==0xCB000000>>21: return "sub",put(d,f"{X(n)} % 2 ^ 64 + (2 ^ 64 - x cpu {m} % 2 ^ 64)")
    if top==0xAB000000>>21:
        return "adds",put(d,f"x cpu {n} + x cpu {m}",f"set_flags (add_with_carry 64 {R(n)} {R(m)} false).1 cpu")
    if top==0xEB000000>>21:
        fl=f"set_flags (sub_with_borrow 64 {R(n)} {R(m)} true).1 cpu"
        if d==31: return "cmp",f"skip ({fl})"
        return "subs",put(d,f"{X(n)} % 2 ^ 64 + (2 ^ 64 - x cpu {m} % 2 ^ 64)",fl)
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
        return "csel",put(d,f"cond (cond_holds {c} cpu.registers.nzcv) ({X(n)}) ({X(m)})")
    if w>>24==0x54: return "bcond",f"jump (cond_holds {CC[f(w,0,4)]} cpu.registers.nzcv) {signed(f(w,5,19),19)} cpu"
    if w>>24 in(0xB4,0xB5): return "cb",f"jump ({'not ' if w>>24==0xB5 else ''}(eqb (x cpu {d} % 2 ^ 64) 0)) {signed(f(w,5,19),19)} cpu" .replace("(not (eqb","(not (eqb")
    return None,None
