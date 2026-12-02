"""Eliminate m for fixed product/numerator pairs and recover both additional factors."""
from pathlib import Path
from math import gcd,prod,isqrt
from collections import Counter
from hashlib import sha256
import json,itertools,sys
here=Path(__file__).resolve().parent
def data(F):
    d=prod(F);return d,sum(d//p for p in F)
def target(q,m,branch):
    return (q*(m-1),q*(m+1)) if branch=='regular' else ((2*q+2)*m-q-2,q-2-2*m)
def coefficients(d,a,e,b,branch):
    if branch=='regular':
        return (d,d*d-2*a),(d-a,-2*a),(-e,e*e+2*b),(e-b,-2*b)
    return (d,d*d+2*d-2*a),(2*d-a,2*(d-a)),(-e,e*e+2*e+2*b),(-b,-2*(e+b))
def polynomial(N,D,T,G):
    return (N[0]*G[0]-T[0]*D[0],N[0]*G[1]+N[1]*G[0]-T[0]*D[1]-T[1]*D[0],N[1]*G[1]-T[1]*D[1])
def integer_roots(f):
    A,B,C=f
    if not A:
        if not B:return ('identity' if not C else 'constant'),set()
        return 'linear',({-C//B} if (-C)%B==0 else set())
    delta=B*B-4*A*C
    if delta<0:return 'negative',set()
    v=isqrt(delta)
    if v*v!=delta:return 'nonsquare',set()
    return 'square',{i//(2*A) for i in (-B-v,-B+v) if i%(2*A)==0}
def val(t,q):return t[0]*q+t[1]
def reconstruct(d,a,e,b,q,ch):
    N,D,T,G=coefficients(d,a,e,b,ch)
    L,C,R,E=[val(p,q) for p in (N,D,T,G)]
    if not C and L or not E and R:return 'zero denominator inconsistent',None
    if not C and not E:return 'unconstrained m',None
    numerator,denominator=(L,C) if C else (R,E)
    m,rem=divmod(numerator,denominator)
    if rem or C*m!=L or E*m!=R:return 'nonintegral m',None
    if m<1 or m%2==0:return 'sign/parity m',None
    U,V=(q+2)*m-2,(q+2)*m+2
    x,s=divmod(U,d);z,t=divmod(V,e)
    if s or t or min(x,z)<=1:return 'nonintegral or trivial tail',None
    av,bv=target(q,m,ch)
    assert (a*x+d,b*z+e)==(av,bv)
    y=(q+2)*m*m-2
    assert U*V==(q+2)*y+2*q and av*V+bv*U==2*q*y
    return 'raw integer completion',(m,x,z,y)
def trial(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def changes(F):
    yield 0,F
    for i,p in enumerate(F):yield p,F[:i]+F[i+1:]
def run():
    path=here/'blocks.json'
    S,T=json.loads(path.read_text())
    assert len(S)==103 and len(T)==105 and len(set(S+T))==208 and all(trial(v) for v in S+T)
    groups=[[(p,*data(F)) for p,F in changes(U)] for U in (S,T)]
    stats={};hits=[];stream=sha256()
    for name,(left,right) in zip(('designated','swapped'),(groups,groups[::-1])):
      for ch in ('regular','biased'):
        cnt=Counter()
        for (p,d,a),(r,e,b) in itertools.product(left,right):
            cnt['pairs']+=1
            kind,qs=integer_roots(polynomial(*coefficients(d,a,e,b,ch)))
            cnt[kind]+=1;cnt['integer q roots']+=len(qs)
            if kind=='identity':hits.append([name,ch,p,r,'identity'])
            for q in sorted(qs):
                if q<3 or q%2==0:continue
                cnt['positive odd q']+=1
                status,raw=reconstruct(d,a,e,b,q,ch);cnt[status]+=1
                hits.append([name,ch,p,r,q,status,raw])
            stream.update(json.dumps([name,ch,p,r,kind,sorted(qs)],separators=(',',':')).encode()+b'\n')
        stats[name+'/'+ch]=dict(cnt)
        print(name,ch,dict(cnt),flush=True)
    out=dict(source=sha256(path.read_bytes()).hexdigest(),cases=stats,root_stream=stream.hexdigest(),candidate_rows=hits)
    (here/'results.json').write_text(json.dumps(out,indent=2)+'\n')
    print('candidate rows',len(hits),'flow',stream.hexdigest(),flush=True)
if __name__=='__main__':run()

