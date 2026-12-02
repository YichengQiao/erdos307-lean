"""Reconstruct both reduced norms; exhaust triples of residue units and use synthetic Horner division for every band."""
import sys,gzip,json,hashlib
from pathlib import Path
from math import prod,isqrt,gcd
from itertools import product
from arithmetic import jacobi as jac, certify_peeled_primes
sys.set_int_max_str_digits(1000000)
base=Path(__file__).resolve().parent;marks=base/'certificates'
def divide(f,z):
    high=0;parts=[]
    for a in reversed(f):parts.append(high);high=a+z*high
    return parts[:0:-1],high
def block(N,d,r,L,H,cert):
    if cert.get('brute'):
        assert H-L<=16 and not any(N%(r+i*d)==0 for i in range(L,H+1));return 0,0,0
    ctr=(L+H)//2;rad=max(H-ctr,ctr-L);Dmin=r+d*L
    c=(ctr+r*pow(d,-1,N))%N
    if c>N//2:c-=N
    m=cert['m'];p=cert['mod'];remaining=set(range(p));nj=nrt=0
    for F in cert['polys']:
        norm=0
        for val in reversed(F):norm=norm*rad+abs(val)
        assert 0<norm<Dmin**m;g=F[:]
        for k in range(m):
            g,rem=divide(g,-c);assert rem%N**(m-k)==0;nj+=1
        g=F[:]
        for z in cert['roots']:
            while len(g)>1:
                reduced,remainder=divide(g,z)
                if remainder:break
                g=reduced
        remaining={v for v in remaining if not sum(q*pow(v,j,p) for j,q in enumerate(g))%p}
    assert not remaining
    for z in cert['roots']:
        if L<=ctr+z<=H:nrt+=1;assert N%(r+d*(ctr+z))
    return len(cert['polys']),nj,nrt
def run(i,f,L):
    row=json.loads((base/'data/results.json').read_bytes())['rows'][i]
    S=row['left'];T=row['right_core']+row['unresolved_labels']
    s,t=prod(S),prod(T);a=sum(s//p for p in S);b=sum(t//q for q in T)
    d=s*t-a*b;h=b*s;norm=h*h+d*t*t;R,rem=divmod(norm,f)
    assert not rem and gcd(d*f,R)==gcd(f,d)==1
    if L==1:xs={0}
    else:
        units=[v for v in range(24) if gcd(24,v)==1];xs=set()
        odd=d;nu=0
        while odd%2==0:odd//=2;nu+=1
        for x,y,z in product(units,repeat=3):
            if ((d*x-h)*y-h*x-t*t)%24 or (b*z-s*x*y+t)%24:continue
            v=(d*x-h)%8
            if not v%2:continue
            exp=((v-1)//2)*(1+(odd-1)//2)+nu*((v*v-1)//8)
            if (-1)**(exp%2)*jac(-h,odd)==1:xs.add(x%L)
        assert xs=={5}
    mod=d*L;classes=sorted({((d*x-h)*pow(g,-1,mod))%mod for g in (1,f) for x in xs})
    total=[0,0,0];nb=0
    for j,r in enumerate(classes):
        fn=marks/f'fast-{i}-{L}-{j}-0.json.gz';doc=json.loads(gzip.decompress(fn.read_bytes()))
        end=(isqrt(R)-r)//mod
        assert doc['complete'] and (doc['R'],doc['d'],doc['r'],doc['start'],doc['end'])==(R,mod,r,0,end)
        cursor=0
        for cert in doc['bands']:
            bottom,top=cert['lo'],cert['hi'];assert cursor==bottom<=top<=end
            totals=block(R,mod,r,bottom,top,cert)
            total=[a+b for a,b in zip(total,totals)];nb+=1;cursor=top+1
        assert cursor==end+1
        print('row',i,'class',j,'bands',len(doc['bands']),'SHA256',hashlib.sha256(fn.read_bytes()).hexdigest())
    print('row',i,'normalized known prime',f,'classes',len(classes),'total bands',nb,'polynomials, Horner shifts, integral roots checked',total,'divisors 0')
if __name__=='__main__':
    factors=(239548949,52520489273419429400989);certify_peeled_primes(factors)
    run(2,factors[0],12);run(38,factors[1],1)

