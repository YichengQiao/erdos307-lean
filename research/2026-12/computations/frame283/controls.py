from math import prod,isqrt
import random
M=2**64
F=[p for p in range(2,284) if (p<=271 or p==283) and all(p%q for q in range(2,isqrt(p)+1))]
def cn(X):
    g=prod(X);return g,sum(g//p for p in X)
def check(mask):
    P=[p for i,p in enumerate(F) if mask>>i&1];Q=[p for p in F if p not in P]
    a,A=cn(P);b,B=cn(Q);e=a*b-A*B
    true=[c for c in (3,7) if (A*c+a-b*c)%8==(B*c+b-a*c)%8==0]
    assert bool(true)==(sum(P[1:])%8 in (3,7))
    if true:
        assert e%2 and len(true)==1
        i=pow(e,-1,M);u=(b*b+a*B)*i%M;v=(a*a+b*A)*i%M;assert u%8==v%8==true[0]
    return bool(true)
def plant(u,v):
    a=(-v*v)%u
    a+=max(0,(v-a)//u+1)*u
    a+=((2-a)*pow(u,-1,4)%4)*u
    b=a*u-v;A,rem=divmod(b*v-a,u);B=1
    assert not rem and a%2==0 and b%2 and A>0 and b>0
    e=a*b-A*B;assert e>0 and e%2 and divmod(b*b+a*B,e)==(u,0) and divmod(a*a+b*A,e)==(v,0)
    return (b*b+a*B)*pow(e,-1,M)%M,(a*a+b*A)*pow(e,-1,M)%M
rng=random.Random(283);masks=[1|(i<<1) for i in range(8192)]+[rng.getrandbits(59)|1 for j in range(8192)]
yes=sum(map(check,masks));cases=0
for L,U in ((10**10,10**11),(10**9,10**10),(10**8,10**9)):
    for u in (L-5,L+3,L+7,U-5,U+3):
        for v in (u+8,u+M,u+2*M+8):
            a,b=plant(u,v)
            assert not L<=min(u,v)<U or L<=a<U or L<=b<U
            cases+=1
assert plant(3,11)==(3,11)
print('true-prime trial masks',len(masks),'permitted',yes,'positive integer frame boundary/wrap tests',cases,'and 3,11')

