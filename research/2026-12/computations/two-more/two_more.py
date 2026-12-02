"""Two arbitrary fresh primes in one q=3 block; standard Python 3.
Default runs the full baseline. Add 500000 --next to enlarge the overlapping
baskets. For H=3d-5a, t=+/-9, Hrs=5d(r+s)+t implies H>0 and
(Hr-5d)s=5dr+t>0. Thus r>5d/H and Hr^2<=10dr+9 for r<=s, giving
the inclusive upper endpoint. s is recovered at unrestricted height.
For a fixed small E and three unknown primes, their smallest w satisfies
H0*w<=15*d0+9 by dividing the three-tail equation by their product.
Set D1=d0*w. H1>=1 implies the smaller remaining prime is <=10*D1+9,
and the larger <=50*D1^2+45*D1+9 since the denominator H1*r-5*D1>=1.
These uniform caps also cover arbitrary marks. The opposite block is free."""
from math import prod,isqrt
from itertools import combinations
from collections import Counter
from bisect import bisect_left,bisect_right
from hashlib import sha256
import sys,shutil,subprocess
def primes(N):
    s=bytearray(b'\1')*(N+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if s[p]:s[p*p::p]=b'\0'*((N-p*p)//p+1)
    return [p for p in range(2,N+1) if s[p]]
def interval(d,a):
    H=3*d-5*a
    if H<=0:return 1,0
    lo=5*d//H+1
    hi=(10*d+isqrt(100*d*d+36*H))//(2*H)
    assert H*(hi+1)**2>10*d*(hi+1)+9
    return max(lo,2),hi
def pairs(d,a,t,rs):
    for r in rs:
        w=(3*d-5*a)*r-5*d
        if w<=0:continue
        s,rem=divmod(5*d*r+t,w)
        if rem==0 and r<=s:yield r,s
def small():
    C=Counter();tests=0
    for d in range(1,45):
        for a in range(d+2):
            lo,hi=interval(d,a)
            for t in (9,-9):
                fast={(r,s) for r,s in pairs(d,a,t,range(lo,min(hi,35)+1)) if s<=35}
                direct={(r,s) for r in range(2,36) for s in range(r,36) if (3*d-5*a)*r*s==5*d*(r+s)+t}
                assert direct==fast;tests+=1
    for r,s in combinations((7,11,13,17,19,23,29),2):
        for t in (9,-9):
            v=r*s;k=3*v-5*(r+s);d=t*pow(k,-1,5*v)%(5*v);a=(d*k-t)//(5*v)
            lo,hi=interval(d,a)
            assert a>=0 and lo<=r<=hi and (r,s) in pairs(d,a,t,[r]);C[t]+=1
    print('cross-checked integer systems',tests,'planted coefficient positives',sorted(C.items()))
def prime(n):
    if n<10**10:return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
    if not shutil.which('gp'):raise RuntimeError('Set up gp to prove a retained large prime')
    return subprocess.check_output(['gp','-fq'],text=True,input=f'print(isprime({n}))\nquit\n').strip()=='1'
def main(limit,expanded=False):
    small(); M=(1<<2203)-1;z=4
    for _ in range(2201):z=(z*z-2)%M
    assert z==0 and prime(2203) and prime(4093)
    ps=primes(max(600,limit));head=(7,11,13,17,19,23,29,31)
    for t,n,U in [(9,2,[p for p in ps if 53<=p<=(317 if expanded else 229)]),(-9,4,[p for p in ps if 79<=p<=(193 if expanded else 163)])]:
        cap=0
        for last in (37,41,43):
            for tail in combinations(U,n):
                base=head+(last,)+tail
                d0=prod(base);h0=3*d0-5*sum(d0//p for p in base)
                if h0<=0:continue
                smallest=(15*d0+9)//h0
                D1=d0*smallest
                cap=max(cap,50*D1*D1+45*D1+9)
        print('three-tail upper bound for every mark and both companion primes',t,cap)
        assert cap<M
        for mark in (4093,M):
            C=Counter();nexts=[];found=[];h=sha256()
            for last in (37,41,43):
                for tail in combinations(U,n):
                    F=head+(last,)+tail+(mark,)
                    d=prod(F);a=sum(d//p for p in F);lo,hi=interval(d,a)
                    C['universe']+=1
                    if hi<lo:C['impossible_interval']+=1;continue
                    if hi>limit:C['deferred']+=1;nexts.append((hi,last,tail));continue
                    C['exhaustive']+=1
                    rs=[p for p in ps[bisect_left(ps,lo):bisect_right(ps,hi)] if p>=7 and p not in F]
                    C['tested_r']+=len(rs)
                    for r,s in pairs(d,a,t,rs):
                        C['integral_s']+=1
                        if s==r or s in F or not prime(s):continue
                        m,rem=divmod(d*r*s+(2 if t==9 else -2),5)
                        if rem or m<3 or m%6!=3:continue
                        Y=5*m*m-2;mate=d*r*s+(4 if t==9 else -4)
                        found.append((last,tail,r,s,m,Y,mate,prime(Y)))
                    h.update(f'{last}|{tail}|{lo}|{hi}|{len(rs)}\n'.encode())
            print('U' if t>0 else 'V','M2203' if mark==M else mark,dict(C),'ordered interval digest',h.hexdigest())
            print('first deferred',sorted(nexts)[:3],'complete half hits',found)
    from fractions import Fraction
    for tail in ((53,59),(101,107,127,151)):
        F=head+(41,)+tail+(M,);D=prod(F);C=sum(D//p for p in F)
        assert 3*D>5*C
        w=1;h=Fraction();size=0
        for p in ps:
            if p<7 or p in F:continue
            if w*p>4*D-4:break
            w*=p;h+=Fraction(1,p);size+=1
        assert size>=210 and h>Fraction(3,5)+Fraction(9,5*(4*D-4))
        print('raw opposite-block mass and product test passes for',tail,'using',size,'actual primes')
    print('The argument limit selects complete core intervals; s is unbounded.')
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 500000, '--next' in sys.argv[2:])
