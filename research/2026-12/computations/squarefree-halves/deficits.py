from fractions import Fraction as Q
from halves import data,here,ps
from math import prod
import json
raw=json.loads((here/'positive-first.json').read_text());P=raw['P'];side=raw['Q'];v=side[-1];u=prod(side[:-1]);m=raw['parameter']
for label,W,L,t in [('U',u,side[:-1],3*(m-1)),('V',v,[v],3*(m+1))]:
    actual=data(L)[1];print('control block',label,'actual minus required numerator',actual-t)
print('control D(P)-N(Q)',raw['second_defect'])
d=json.loads((here/'mass-seed.json').read_text());j=json.loads((here/'mass-candidate.json').read_text())['index'];m=d['residue']+j*d['period']
for F,(W,sg) in zip(d['groups'],[(5*m-2,-1),(5*m+2,1)]):
    D,N=data(F);R=W//D;need=Q(3*W+sg*9,5*W)-Q(N,D)
    nr,rem=divmod(3*(m+sg)-N*R,D);assert rem==0 and nr>0 and Q(nr,R)==need
    lo=(need.denominator+need.numerator-1)//need.numerator
    k,powlo=0,1
    while powlo*lo<=R:powlo*=lo;k+=1
    # Each residual has 7 mod 8 factors in an original q=3 solution.
    k-=((k-7)%8)
    maxmin=k*need.denominator//need.numerator
    assert pow(lo,7)<=R and k>=7 and maxmin>=lo
    print('candidate block',sg,'eligible residual cardinalities',list(range(7,k+1,8)),'least unknown prime between',lo,maxmin)
    print('necessary numerator integer; positive and coprime to residual', __import__('math').gcd(nr,R)==1)
