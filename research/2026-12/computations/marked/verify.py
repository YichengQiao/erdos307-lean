"""Replay the 29 + 3 + 4 + 2 complete marked-core exclusions."""
from pathlib import Path
from itertools import product
from math import gcd, isqrt, prod
import argparse
import gzip
import json
import time

from arithmetic import coefficients, pari
from band_certificate import check_band
from latest_certificate import run as check_latest
from arithmetic import certify_peeled_primes

ROOT = Path(__file__).resolve().parent
OPEN = {6, 16, 23, 31}
LATE = {2, 9, 12, 19, 22, 27, 34, 38, 41} | OPEN
def is_small_prime(x):
    return x >= 2 and all(x % p for p in range(2, isqrt(x)+1))

def inputs():
    rows = json.loads((ROOT / 'data/results.json').read_bytes())['rows']
    assert len(rows) == 42
    shape = [(tuple(r['left']), tuple(r['right_core'])) for r in rows]
    assert len(set(shape)) == 42
    used = set()
    states = []
    for i, row in enumerate(rows):
        left, right = row['left'], row['right_core']
        assert len(set(left + right)) == len(left + right)
        used.update(left + right)
        s, a = coefficients(left)
        t0, b0 = coefficients(right)
        outside = [p for p in range(2, 997) if is_small_prime(p) and p not in left+right]
        p, q = outside[:2]
        # Maximal possible left mass after adjoining two fresh primes.
        top_num = a*p*q + s*(p+q)
        top_den = s*p*q
        deficit = top_den*t0-top_num*b0
        assert deficit > 0
        upper = 2*t0*top_num//deficit
        eligible = [p for p in outside if p <= upper]
        assert upper < 997 and eligible == [row['greedy_mark']]
        mark = eligible[0]
        assert row['unresolved_labels'] == ([mark] if i in LATE else [])
        used.add(mark)
        t, b = coefficients(right+[mark])
        d, h, c = s*t-a*b, s*b, t*t
        assert d > 0 and gcd(d,h) == gcd(b,s) == gcd(t,b) == 1
        if i == 2:
            assert {2, 3} <= set(left + right + [mark])
            assert gcd(h*t, h*h+d*t*t) == 1 and d % 2 == 0
        x0 = max(2, h//d+1)
        assert d*x0 > h and (h*x0+c) >= x0*(d*x0-h)
        # Integers K=xy satisfy d*K=h*(x+y)+c.
        lo = (4*h*h)//(d*d)+1
        hi = x0*(h*x0+c)//(d*x0-h)
        first = lo+(c*pow(d,-1,h)-lo)%h
        empty = first>hi
        assert empty == (i not in LATE)
        states.append((s,a,t,b,d,h))
    prime_list = list(sorted(used))
    assert pari('v='+str(prime_list)+';print(vecmin(apply(isprime,v)))') == ['1']
    print('42 distinct inputs; prime markers unique; all', len(used), 'input primes certified; 29 empty product progressions.',flush=True)
    return states

def scan_classes(n, modulus, classes):
    """Lenstra searches in PARI. Only the modulus-cubed regime is used."""
    assert modulus**3 > n and gcd(n, modulus) == 1
    classes = list(classes)
    hits = 0
    for i in range(0,len(classes),1024):
        block = classes[i:i+1024]
        assert all(0<=v<modulus and gcd(v,modulus)==1 for v in block)
        cmd='n='+str(n)+';m='+str(modulus)+';v=['+','.join(map(str,block))+'];print(sum(j=1,#v,#divisorslenstra(n,v[j],m)))'
        count, = pari(cmd)
        hits += int(count)
    return hits

def old_norms(states):
    assert scan_classes(49,6,[1])==3
    assert scan_classes(49,6,[5])==0
    for i,factor,lift in [(22,523,15625),(41,4427041,3)]:
        s,a,t,b,d,h=states[i]
        norm = h*h+d*t*t
        assert is_small_prime(factor) and norm%factor==0 and gcd(factor,d)==1
        m = d*lift
        residues = set()
        for g in (1,factor):
            r = -h*pow(g,-1,d)%d
            residues.update(v for v in range(r,m,d) if gcd(v,m)==1)
        assert scan_classes(norm//factor,m,sorted(residues))==0
        print('row',i,'complete lifted divisor classes',len(residues),'no divisors',flush=True)
    i=19
    s,a,t,b,d,h=states[i]
    norm=h*h+d*t*t
    factor=1012657897
    assert is_small_prime(factor) and norm%factor==0 and norm%(factor*factor)!=0
    wheel=[2,3,5,7,13,19,31]
    mod=prod(wheel)
    # All genuine x,y,z exceed the wheel primes. Orient x on the unpeeled side.
    x0=max(2,h//d+1)
    assert x0>max(wheel) and s*x0*x0-t>b*max(wheel)
    allowed={}
    for p in wheel:
        allowed[p]={x for x,y,z in product(range(1,p),repeat=3)
                    if (a*x*y+s*(x+y)-t*z)%p==0 and (s*x*y-b*z-t)%p==0 and (d*x-h)%p}
    residues=[(d*x-h)%(d*mod) for x in range(mod) if all(x%p in allowed[p] for p in wheel)]
    assert len(residues)==285120 and len(set(residues))==len(residues)
    assert scan_classes(norm//factor,d*mod,residues)==0
    print('row 19 complete 285120 admissible wheel classes, no divisors',flush=True)

def middle_norms(states):
    for i in [9,12,27,34]:
        s,a,t,b,d,h=states[i]
        n=h*h+d*t*t
        r=-h%d
        assert r>0
        end=(isqrt(n)-r)//d
        doc=json.loads(gzip.decompress((ROOT/f'certificates/cert-{i}.json.gz').read_bytes()))
        assert (n,d,h)==(doc['N'],doc['d'],doc['h']) and doc['complete'] and doc['divisors']==[]
        at=0
        for row in doc['bands']:
            lo,hi=row['lo'],row['hi']
            assert at==lo<=hi<=end
            if row.get('brute'):
                assert hi-lo<20 and all(n%(r+d*k) for k in range(lo,hi+1))
            else:
                assert not check_band(n,d,r,row)
            at=hi+1
        assert at==end+1
        print('row',i,'complete bands',len(doc['bands']),'no divisors',flush=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--stage',choices=['all','initial','four','two'], default='all')
    stage=ap.parse_args().stage
    states=inputs()
    if stage in ('all','initial'):
        old_norms(states)
    if stage in ('all','four'):
        middle_norms(states)
    if stage in ('all','two'):
        certify_peeled_primes((239548949,52520489273419429400989))
        check_latest(2,239548949,12)
        check_latest(38,52520489273419429400989,1)
    if stage=='all':
        print('38 of 42 fixed input cores excluded at all heights. Open zero-based rows:',sorted(OPEN))
if __name__=='__main__':
    start=time.monotonic()
    main()
    print('Elapsed seconds:',round(time.monotonic()-start,2))

