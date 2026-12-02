from pathlib import Path
from hashlib import sha256
from math import isqrt
from collections import Counter
import json
here=Path(__file__).resolve().parent
def eq(d,a,e,b,q,m,ch):
    u=(q+2)*m-2;v=u+4
    au,be=(q*(m-1),q*(m+1)) if ch==0 else ((2*q+2)*m-q-2,q-2-2*m)
    return a*u+d*d-d*au,b*v+e*e-e*be
def at(f,k):
    x,y=f(0,k);xx,yy=f(1,k)
    return x*(yy-y)-y*(xx-x)
def quad(f):
    c=f(0);l=f(-1);r=f(1)
    assert (l+r)%2==0 and (r-l)%2==0
    a=(l+r)//2-c;b=(r-l)//2
    assert f(2)==4*a+2*b+c
    return a,b,c
def variants(F):return [[k for k in F if k!=p] for p in [0,*F]]
def products(F):
    P,N=1,0
    for p in F:P,N=P*p,N*p+P
    return P,N
def main():
    x,y=json.loads((here/'blocks.json').read_text());old=json.loads((here/'results.json').read_bytes())
    groups=[[products(lst) for lst in variants(T)] for T in (x,y)]
    stats=Counter();digest=sha256()
    for flip,(X,Y) in enumerate([groups,groups[::-1]]):
      for ch in (0,1):
        for d,a in X:
          for e,b in Y:
            f=lambda q,m:eq(d,a,e,b,q,m,ch)
            M=quad(lambda m:at(f,m));Q=quad(lambda q:at(lambda m,t:f(t,m),q))
            ell=2*d*e-d*b-e*a;assert Q[0] in (ell,-ell) and ell
            D=M[1]**2-4*M[0]*M[2]
            assert D==Q[1]**2-4*Q[0]*Q[2] and D>0
            s=isqrt(D);assert s*s<D<(s+1)*(s+1)
            stats[(flip,ch)]+=1;digest.update(s.to_bytes((s.bit_length()+7)//8,'big')+b'\0')
    print('opposite elimination, four-point interpolation',sorted(stats.items()))
    print('strictly bracketed',sum(stats.values()),'floor-root stream sha256',digest.hexdigest())
    assert all(r['integer q roots']==0 and r['nonsquare']==11024 for r in old['cases'].values())
if __name__=='__main__':main()

