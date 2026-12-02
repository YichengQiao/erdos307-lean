from pathlib import Path
from math import prod,isqrt
from itertools import product
import json
here=Path(__file__).resolve().parent
G=json.loads((here/'../squarefree-halves/mass-seed.json').read_text())['groups']
def records(X):
    for x in [None]+X:
        F=[p for p in X if p!=x];D=prod(F)
        yield D,sum(D//p for p in F)
def determinant(q,d,a,e,b,bi):
    def eq(m):
        U=(q+2)*m-2;V=U+4
        p=(2*q+2)*m-q-2 if bi else q*(m-1)
        t=q-2-2*m if bi else q*(m+1)
        return a*U+d*d-d*p,b*V+e*e-e*t
    u,v=eq(0);z,w=eq(1)
    return u*w-v*z
for left,right in ((G[0],G[1]),(G[1],G[0])):
    L=list(records(left));R=list(records(right))
    for bi in (0,1):
        n=0
        for (d,a),(e,b) in product(L,R):
            M,Z,P=[determinant(q,d,a,e,b,bi) for q in (-1,0,1)]
            A2=P+M-2*Z; B2=P-M
            dd=B2**2-8*A2*Z
            assert A2 and dd>0 and isqrt(dd)**2!=dd
            n+=1
        print('original U core size',len(left),'biased',bi,'nonzero quadratic, positive nonsquare discriminant',n)
