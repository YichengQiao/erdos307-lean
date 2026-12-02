from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
P=[p for p in range(2,1081) if all(p%q for q in range(2,isqrt(p)+1))]
def mass(X):return sum((F(1,p) for p in X),F())
def num(X):return sum(prod(X)//p for p in X)
Z=1700384808;assert 11*(Z-1)**10<prod(P[1:51]) and mass(P[:58])+F(3,3001)<2
assert int(1/(2-mass(P[:58])-F(1,3001)-F(1,Z)))==1079
hits=comps=omitted=0
for S in combinations(P[:6],2):
    d,n=prod(S),num(S);eligible=[p for p in P[:20] if p not in S]
    for Q in combinations(eligible,3):
        comps+=1;D,A=prod(Q),num(Q)
        pair=A%d==0 and (D-n*(A//d))%d==0
        mod=d*d;values=[n*pow(q,-1,mod)%mod for q in Q]
        whole=sum(values)%mod==d%mod
        remains={n*pow(q,-1,mod)%mod:q for q in Q[1:] if q>Q[1]}
        last=remains.get((d-sum(values[:2]))%mod)
        assert pair==whole==(last==Q[2])
        if whole:hits+=1
    for q in eligible[:4]:
        bound=mass(eligible[:4])-F(1,q)
        assert max(mass(x) for x in combinations(eligible[:10],3) if q not in x)==bound
        omitted+=1
assert hits and (num((3,7))*num((5,29,47))-21*prod((5,29,47)))%441==0
print('Exact thresholds; modular positive S=(3,7), Q=(5,29,47); small cases',comps,'positive',hits,'forced-deletion extrema',omitted)

