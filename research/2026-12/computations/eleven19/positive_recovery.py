"""Independent two-unbounded-tail recovery with synthetic opposite coefficients and an actual prime core."""
from itertools import combinations
from math import prod,isqrt
def recover(s,a,B,C):
    k,h=divmod(C,s)
    if h:return None
    l,h=divmod(B-a*k,s)
    if h or k<=0 or l<=0:return None
    disc=l*l-4*k
    if disc<0 or (g:=isqrt(disc))**2!=disc or (l-g)%2:return None
    x,z=(l-g)//2,(l+g)//2
    return (x,z) if 1<x<z and x*z==k else None
S=(2,5,7,19,23,29,31,37,41);s=prod(S);a=sum(s//p for p in S)
valid={(a*p*q+s*(p+q),s*p*q):(p,q) for p,q in combinations(range(2,65),2)}
count=good=0
for x,z in combinations(range(2,33),2):
    B0=a*x*z+s*(x+z);C0=s*x*z
    for i,j in ((0,0),(s,0),(0,s),(-s,0),(1,0),(0,1)):
        ans=recover(s,a,B0+i,C0+j)
        assert ans==valid.get((B0+i,C0+j))
        count+=1;good+=ans is not None
x,z=10007,2147483647;B=a*x*z+s*(x+z);C=s*x*z
assert recover(s,a,B,C)==(x,z)
assert all(x%v for v in range(2,isqrt(x)+1)) and all(z%v for v in range(2,isqrt(z)+1))
print('Small cases',count,'exact integer recoveries',good,'true-prime tail injection',x,z,'on a real nine-prime core; supplied opposite coefficients are synthetic.')

