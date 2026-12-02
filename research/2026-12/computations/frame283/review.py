"""Independent CRT idempotent enumeration and descending square recovery for the 283 ledger."""
from pathlib import Path
from math import prod,isqrt,gcd
from itertools import product
from collections import Counter
import sys,os,json,subprocess,shutil,hashlib
here=Path(__file__).resolve().parent
def small(n):return [p for p in range(2,n+1) if all(p%k for k in range(2,isqrt(p)+1))]
def jac(a,b):
    assert b>0 and b%2
    a%=b;v=1
    while a:
        while a%2==0:
            a//=2
            if b%8 in (3,5):v=-v
        if a%4==b%4==3:v=-v
        a,b=b%a,a
    return v if b==1 else 0
def pari(vals):
    gps=os.getenv('GP') or shutil.which('gp');env=dict(os.environ)
    if not gps:raise SystemExit('Install PARI/GP or set GP.')
    cmd='\n'.join('print(isprime('+str(p)+'))' for p in vals)+'\nquit\n'
    out=subprocess.run([gps,'-q','-f'],env=env,input=cmd,text=True,capture_output=True,check=True)
    assert not out.stderr.strip() and out.stdout.split()==['1']*len(vals)
def tonelli(a,p):
    assert p>2 and pow(a,(p-1)//2,p)==1
    if p%4==3:return pow(a,(p+1)//4,p)
    v=p-1;s=0
    while v%2==0:s+=1;v//=2
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    c=pow(z,v,p);x=pow(a,(v+1)//2,p);t=pow(a,v,p)
    while t!=1:
        i=1;b=t*t%p
        while b!=1:i+=1;b=b*b%p
        assert i<s
        u=pow(c,1<<(s-i-1),p)
        x=x*u%p;c=u*u%p;t=t*c%p;s=i
    return x
def roots(d,fs):
    ms=[p**e for p,e in fs];M=prod(ms);bases=[]
    for (p,e),m in zip(fs,ms):
        assert gcd(d,p)==1
        z=tonelli(d,p);q=p
        while q<m:
            q*=p;z=(z-(z*z-d)*pow(2*z,-1,q))%q
        assert z*z%m==d%m
        bases.append(z*(M//m)*pow(M//m,-1,m)%M)
    return sorted({sum(s*v for s,v in zip(sign,bases))%M for sign in product((-1,1),repeat=len(bases))})
def main():
    path=here/(sys.argv[1] if len(sys.argv)>1 else 'snapshot.json');raw=path.read_bytes()
    rows=[json.loads(line) for line in raw.splitlines()] if path.suffix=='.jsonl' else json.loads(raw);upper=rows[-1]['u']
    allowed=[u for u in small(upper) if u>283 and u%4==3]
    assert [r['u'] for r in rows]==allowed
    F=small(271)+[283];d0=prod(F);c0=sum(d0//p for p in F);assert len(F)==59
    pp=set();tally=Counter();grids=[]
    snapshots=json.loads((here/'split379.json').read_bytes());f1,f2=sorted(snapshots);pp.update(snapshots)
    for row in rows:
        u=row['u'];d=d0*u;c=c0*u+d0;a,b=c+2*d,c-2*d;assert b>0
        k=row['kind'];tally[(u>1000,k)]+=1
        if k=='open':continue
        f=(a,b)[row['side']];o=a+b-f
        if k=='negative':
            div=row['divisor'];assert f%div==0 and jac(d,div)==-1
            if u==971:print('971 minus divisor',div,'quotient',f//div,'Jacobi',jac(d,div))
            if u==379:
                assert f==a and f%(f1*f2)==0 and (f1,f2)==(5780922422991481059008034484613,29755847935946197745434811712134098973426309)
                print('379',d,c,a,'factors',f1,f2,'symbols',jac(d,f1),jac(d,f2),'remaining product',f//(f1*f2))
        elif k=='grid':
            fs=row['factors'];assert all(e>=1 for p,e in fs) and prod(p**e for p,e in fs)==f and len({p for p,e in fs})==len(fs)
            pp.update(p for p,e in fs);rr=roots(d,fs);assert len(rr)==2**len(fs) and rr==sorted(row['roots'])
            zs=0;compatible=[]
            for r in rr:
                z=isqrt(d+c*f);z-=((z-r)%f)
                while z>=0 and z*z>d:
                    v=(z*z-d)//f;assert 1<=v<=c and d+v*f==z*z
                    w=isqrt(d+o*v)
                    if w*w==d+o*v:compatible.append(v)
                    zs+=1;z-=f
                    if z<0:break
            assert zs==row['sites'] and compatible==row['compatible']==[];grids.append((u,len(rr),zs))
        else:raise ValueError(k)
    pari(sorted(pp));print('PARI isprime certified',len(pp),'distinct factors. Support',F)
    print('interval totals split at 1000',dict(tally),'grid(u,roots,positions)',grids)
    print('larger-interval open',[r['u'] for r in rows if r['kind']=='open' and r['u']>1000])
    print('snapshot sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    # A real odd prime power with two square roots, followed by a second independent prime.
    fs=[(7,2),(11,1)];d=4;M=539;assert roots(d,fs)==[n for n in range(M) if n*n%M==d]
    assert jac(2,9)==1 and jac(2,15)==1 and jac(2,21)==-1
    print('True modular positives: four roots mod 539 and their complete small brute list agree.')
if __name__=='__main__':main()


