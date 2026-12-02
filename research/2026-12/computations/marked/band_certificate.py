"""Plain-Python replay of modulus, exhaustive intervals and every polynomial certificate, with no lattice machinery."""
from pathlib import Path
from math import isqrt,gcd,prod
from hashlib import sha256
import sys,json,gzip
here=Path(__file__).resolve().parent
sys.set_int_max_str_digits(350000)
def divlin(f,root,mod=0):
    q=[0]*(len(f)-1);t=f[-1]
    for i in range(len(f)-1,0,-1):
        q[i-1]=t;t=t*root+f[i-1]
        if mod:t%=mod
    return q,t
def check_band(N,d,r,e):
    l,u=e['lo'],e['hi'];mid=(l+u)//2;x=max(mid-l,u-mid);B=r+d*l
    D=N**e['m'];inv=pow(d,-1,N);C=(r*inv+mid)%N
    # C is mathematically defined modulo N. When divided by increasing powers of a true divisor the representative may differ by N.
    assert x>=0 and 0<B and gcd(N,d)==1
    roots=set(e['roots']);small_mod=e['mod'];rest=set(range(small_mod))
    for f in e['polys']:
        assert any(f)
        bound=0
        for a in reversed(f):bound=bound*x+abs(a)
        assert bound < B**e['m']
        q=f[:];mod=D
        for _ in range(e['m']):
            q,v=divlin(q,-C,mod);assert v%mod==0;mod//=N
        q=f[:]
        while not q[-1]:q.pop()
        for v in sorted(roots):
            while len(q)>1:
                a,rem=divlin(q,v)
                if rem:break
                q=a
        survivors=set()
        for w in rest:
            a=0
            for t in reversed(q):a=(a*w+t)%small_mod
            if not a:survivors.add(w)
        rest=survivors
    assert not rest
    return {r+d*(mid+v) for v in roots if l<=mid+v<=u and N%(r+d*(mid+v))==0}
