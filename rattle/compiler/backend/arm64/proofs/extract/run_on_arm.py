#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a C program that runs the emitted words on a real ARM64 processor and compares results.

usage: extract.py RATTLE_DIR RATTLE_BINARY --words > words.txt
       run_on_arm.py words.txt > test.c && clang -O1 -w -o test test.c && ./test

This tests what the proofs assume: that the processor does what the model says.
"""

import random
import sys

B={t:(int(t[1:]),t[0]=="i") for t in "u8 u16 u32 u64 i8 i16 i32 i64".split()}
rows=[]
for l in open(sys.argv[1]):
    p=l.split()
    if p[0] in("shl:saturating","shr:saturating","div:saturating"): continue
    rows.append((p[0],p[1],list(map(int,p[3:]))))
def rng(t): w,s=B[t]; return (-(1<<w-1),(1<<w-1)-1) if s else (0,(1<<w)-1)
def wrap(t,n): w,s=B[t]; n%=1<<w; return n-(1<<w) if s and n>>(w-1) else n
def tdiv(a,b): q=abs(a)//abs(b); return -q if (a<0)!=(b<0) else q
def spec(k,t,a,b):
    w,s=B[t]; lo,hi=rng(t); o,_,m=k.partition(":")
    def res(n):
        if m=="strict": return n if lo<=n<=hi else None
        return wrap(t,n) if m=="wrapping" else max(lo,min(hi,n))
    M=(1<<w)-1
    if o=="add": return res(a+b)
    if o=="sub": return res(a-b)
    if o=="mul": return res(a*b)
    if o=="div": return None if b==0 else res(tdiv(a,b))
    if o=="rem": return None if b==0 or res(tdiv(a,b)) is None else a-tdiv(a,b)*b
    if o in("shl","shr"):
        if m=="strict" and not 0<=b<w: return None
        n=b%w; return wrap(t,a<<n) if o=="shl" else a>>n
    if o=="min": return min(a,b)
    if o=="max": return max(a,b)
    if o=="bit_and": return a&b
    if o=="bit_or": return a|b
    if o=="bit_xor": return a^b
    if o=="bit_nand": return wrap(t,M-((a&M)&(b&M)))
    if o in("rotate_left","rotate_right"):
        n=b%w; n=(w-n)%w if o=="rotate_left" else n; x=a&M; return wrap(t,(x>>n)|(x<<(w-n)))
    if o=="three_way": return (a>b)-(a<b)
    return int({"eq":a==b,"ne":a!=b,"lt":a<b,"le":a<=b,"gt":a>b,"ge":a>=b}[o])
random.seed(7); out=["#include <stdint.h>\n#include <stdio.h>\ntypedef uint64_t u;"]
data=[];N=0
for i,(k,t,ws) in enumerate(rows):
    # the panic jump (br x16) is replaced by brk, so that reaching it would stop the program
    body="".join(f".long 0x{(0xd4200000 if q==0xd61f0200 else q):08x}\\n" for q in ws)
    out.append(f'__attribute__((naked)) static u f{i}(u a,u b){{__asm__("{body}ret\\n");}}')
    w,s=B[t]; lo,hi=rng(t); edge=sorted({lo,lo+1,-1,0,1,2,hi-1,hi,w-1,w,w+1}&set(range(-70,71))|{lo,lo+1,hi-1,hi}); edge=[e for e in edge if lo<=e<=hi]
    pairs=[(a,b) for a in edge for b in edge]+[(random.randint(lo,hi),random.choice([random.randint(lo,hi),random.choice(edge)])) for _ in range(400)]
    for a,b in pairs:
        r=spec(k,t,a,b)
        if r is None: continue
        bits=(8 if k=="three_way" else w); e=r%(1<<bits)
        junk=lambda v:(v%(1<<w))|(random.getrandbits(64)>>w<<w)&(2**64-1)   # anything above the operand's width
        data.append((i,junk(a),junk(b),e)); N+=1
out.append("static u (*const fs[])(u,u)={"+",".join(f"f{i}" for i in range(len(rows)))+"};")
out.append("static const char*const names[]={"+",".join(f'"{k} {t}"' for k,t,_ in rows)+"};")
out.append("static const struct{u i,a,b,e;} d[]={"+",\n".join("{%d,%dull,%dull,%dull}"%x for x in data)+"};")
out.append('''int main(void){unsigned n=sizeof d/sizeof*d,bad=0,byf[512]={0};for(unsigned k=0;k<n;k++){u r=fs[d[k].i](d[k].a,d[k].b);if(r!=d[k].e){bad++;if(!byf[d[k].i]++)printf("DIFF %s a=%llx b=%llx got=%llx want=%llx\\n",names[d[k].i],d[k].a,d[k].b,r,d[k].e);}}printf("%u cases, %u sequences, %u differences\\n",n,(unsigned)(sizeof fs/sizeof*fs),bad);}''')
print("\n".join(out))
