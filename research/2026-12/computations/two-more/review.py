"""Replay the existing --next baskets only. No new support is searched."""
import ast,bisect,hashlib,itertools,os,re,subprocess,sys,tempfile
from pathlib import Path
from math import prod,isqrt
here=Path(__file__).resolve().parent
source=here
def sha(s):return hashlib.sha256(s).hexdigest()
def signed_upper(d,h):
    a,b=0,1
    while h*b*b<=10*d*b+9:b*=2
    while b-a>1:
        c=(a+b)//2
        if h*c*c<=10*d*c+9:a=c
        else:b=c
    return a
def main():
    original=(source/'two_more.py').read_bytes();log=(source/'expanded.log').read_bytes()
    with tempfile.TemporaryDirectory(prefix='307-expand-') as tmp:
        p=Path(tmp);assert list(p.iterdir())==[]
        (p/'two_more.py').write_bytes(original)
        replay=subprocess.run([sys.executable,'-I','-B','two_more.py','500000','--next'],cwd=p,capture_output=True,check=True)
        assert not replay.stderr and replay.stdout==log and len(list(p.iterdir()))==1
    print('empty directory Python -I -B replay; source sha256',sha(original))
    print('entire stdout matched archive bytes, sha256',sha(log))
    tab=bytearray([1])*500001;tab[0:2]=b'\0\0'
    for m in range(2,isqrt(500000)+1):
        if tab[m]:
            for j in range(m*m,500001,m):tab[j]=0
    primes=[p for p,prime in enumerate(tab) if prime];M=2**2203-1
    total=total_tests=empty=0
    for side,begin,end,k in [('U',53,317,2),('V',79,193,4)]:
        basket=[p for p in primes if begin<=p<=end]
        for mark in (4093,M):
            rows=tests=zero=mx=0
            for last in (37,41,43):
                for tail in itertools.combinations(basket,k):
                    factors=(7,11,13,17,19,23,29,31,last,mark)+tail
                    d=prod(factors);h=3*d-5*sum(d//p for p in factors);rows+=1
                    if h<=0:zero+=1;continue
                    low=max(7,5*d//h+1);high=signed_upper(d,h);mx=max(mx,high)
                    assert high<=500000
                    if high<2 or high<5*d//h+1:zero+=1;continue
                    count=bisect.bisect_right(primes,high)-bisect.bisect_left(primes,low)
                    if high>=low:tests+=count-sum(low<=p<=high for p in factors)
            label=str(mark) if mark==4093 else 'M2203'
            match=re.search(r'^'+side+' '+label+r' (\{[^}]*\})',log.decode(),re.M)
            stats=ast.literal_eval(match.group(1))
            assert rows==stats['universe']==stats['exhaustive']+stats.get('impossible_interval',0)
            assert zero==stats.get('impossible_interval',0) and tests==stats['tested_r'] and not stats.get('deferred',0) and not stats.get('integral_s',0)
            print(side,label,'cores',rows,'empty intervals',zero,'fresh r',tests,'max safe r inclusive',mx)
            total+=rows;total_tests+=tests;empty+=zero
    assert log.count(b'first deferred [] complete half hits []')==4
    assert (total,total_tests,empty)==(60780,1248676,430)
    print('total',total,total_tests,empty,'no deferred interval or integral s')
if __name__=='__main__':main()
