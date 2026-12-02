"""Rebuild the exact rational frame of every mask retained by the word filter."""
from fractions import Fraction
from pathlib import Path
from math import isqrt,prod
import csv
here=Path(__file__).resolve().parent
primes=[p for p in range(2,284) if (p<=271 or p==283) and all(p%k for k in range(2,isqrt(p)+1))]
def read(name):
    return sorted(tuple(map(int,s.split()[1:])) for s in (here/name).read_text().splitlines() if s.startswith('word_mask '))
def verify(k,expected):
    L=10**k
    words=read(f'upper{k}.log')
    with (here/f'fast-{L}-bands.tsv').open() as f:
        bands=list(csv.DictReader(f,delimiter='\t'))
    assert [int(r['band']) for r in bands]==list(range(8993))
    assert [sum(int(r[s]) for r in bands) for s in ('permitted','word','positive','large','integral')]==expected
    assert len(words)==len(set(words))==expected[1]
    counts=[0]*3
    for mask,ur,vr in words:
        assert mask&1 and mask>>len(primes)==0
        X=[p for i,p in enumerate(primes) if mask>>i&1]
        Y=[p for p in primes if p not in X]
        a,b=prod(X),prod(Y)
        left=sum(Fraction(1,p) for p in X);right=sum(Fraction(1,p) for p in Y)
        assert (left.denominator,right.denominator)==(a,b)
        A,B=left.numerator,right.numerator
        e=a*b-A*B
        u=Fraction(b*b+a*B,e);v=Fraction(a*a+b*A,e)
        assert A*u+a==b*v and B*v+b==a*u
        reduce=lambda z:z.numerator*pow(z.denominator,-1,2**64)%2**64
        assert (reduce(u),reduce(v))==(ur,vr) and ur%8==vr%8 in (3,7)
        assert L<=ur<10*L or L<=vr<10*L
        counts[0]+=min(u,v)>0
        counts[1]+=min(u,v)>=L
        integral=u.denominator==v.denominator==1
        counts[2]+=(min(u,v)>=L and integral)
        print(k,mask,'both integral',integral,'both large',min(u,v)>=L)
    assert counts==expected[2:]
    if k==10: assert words==read('post10.log')
if __name__=='__main__':
    verify(10,[327210733,4,4,2,0])
    verify(9,[3272202270,1,1,1,0])
    verify(8,[32722013744,2,2,0,0])
    print('PASS: seven exact rational frames and all 8993 band totals in all three shells.')
