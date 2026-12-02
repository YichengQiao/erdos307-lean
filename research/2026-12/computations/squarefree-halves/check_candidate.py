from halves import data,here,gp
from fractions import Fraction as Q
import json
d=json.loads((here/'mass-seed.json').read_text());j=json.loads((here/'mass-candidate.json').read_text())['index'];m=d['residue']+j*d['period']
for F,(W,sg) in zip(d['groups'],[(5*m-2,-1),(5*m+2,1)]):
    D,N=data(F);R=W//D;threshold=Q(3*W+sg*9,5*W)-Q(N,D)
    assert threshold>0 and D*R==W
    lo=(threshold.denominator+threshold.numerator-1)//threshold.numerator
    ans=gp(f'v={R};forprime(p=3,5000000,if(v%p==0,print(p)))')
    fac=[int(a) for a in ans]
    print('block',sg,'fixed count',len(F),'residual digits',len(str(R)),'least allowed further prime',lo,'found through 5000000',fac)
    for p in fac:print('verified prime divides block and disqualifies',W%p==0,p<lo)
