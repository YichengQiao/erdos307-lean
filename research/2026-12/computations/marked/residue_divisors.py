"""Lenstra's 1984 Euclidean divisor enumeration, using exact integer roots."""
from math import gcd, isqrt


def residue_divisors(n, s, r, stats=None):
    """All positive factors of n congruent to r mod s, for s^3>=n and unit n,r."""
    assert n>0 and s>=2 and gcd(n,s)==gcd(r,s)==1 and s**3>=n
    r%=s
    ri=pow(r,-1,s)
    rr=n*ri%s
    found=set()
    def record(d):
        if d>0 and d%s==r and n%d==0:
            found.add(d)
    record(r)
    record(r+s)
    for last in (rr,rr+s):
        if n%last==0:
            record(n//last)
    if s>=n:
        return sorted(found)
    # Positive x and y remain in (sx+r)(sy+rr)=n.
    a0,b0,c0=s,0,0
    a,b,c = rr*ri%s,1,((n-r*rr)//s)*ri%s
    odd=True
    while a:
        if stats is not None:
            stats["rows"]+=1
        if odd:
            low, high=2*a*b, n//(s*s)+a*b
        else:
            low, high=-s,s
        j=low+(c-low)%s
        while j<=high:
            # The two integer roots are a*d and b*(n/d).
            su=j*s+a*r+b*rr
            discr=su*su-4*a*b*n
            if discr>=0 and (discr&63) in SQUARE64:
                delta=isqrt(discr)
                if delta*delta==discr:
                    for val in (su-delta,su+delta):
                        d,rem=divmod(val,2*a)
                        if not rem:
                            record(d)
            j+=s
        # Even remainder in [0,a); odd remainder in (0,a].
        q=(a0-(0 if odd else 1))//a
        a0,a=a,a0-q*a
        b0,b=b,b0-q*b
        c0,c=c,(c0-q*c)%s
        odd=not odd
    # Terminal row has a=0; the |c|<=s interval can locate y=1
    # as well as the y=0 boundary.
    for j in range(-s+(c+s)%s,s+1,s):
        y,rem=divmod(j,b)
        if not rem and y>=0 and n%(s*y+rr)==0:
            record(n//(s*y+rr))
    return sorted(found)


SQUARE64=frozenset((i*i)%64 for i in range(64))


def controls():
    total=positives=0
    for n in range(2,501):
        factors=[i for i in range(1,n+1) if n%i==0]
        for s in range(2,21):
            if s**3<n or gcd(s,n)!=1:
                continue
            for r in range(1,s):
                if gcd(r,s)!=1:
                    continue
                want=[i for i in factors if i%s==r]
                assert residue_divisors(n,s,r)==want,(n,s,r,want)
                total+=1
                positives+=len(want)
    return total,positives


if __name__=="__main__":
    print("direct comparisons and positive divisor occurrences",*controls())
