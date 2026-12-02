from itertools import product
def e4(t):return ((t-1)//2)%2
def e2(t):return ((t*t-1)//8)%2
for name,sg,alt,expect in [('regularU',1,0,{0,6}),('regularV',-1,0,{0,2}),('otherU',1,1,{1,7}),('otherV',-1,1,{1,7})]:
    seen=set();poss={i:set() for i in range(8)}
    for n,H,B,m in product(range(8),range(8),range(2),(1,3,5,7)):
        W=(1+2*H+4*B)%8
        lam=m-sg if not alt else (2*m-1 if sg==1 else 1)
        if (m*(n+2*H)-lam)%8:continue
        ok=(e4(W)+e2(W)+e2(m)+e4(W)*e4(m)+(sg==1)*e4(m)+B)%2==0
        poss[n].add(ok)
        if ok:seen.add(n)
    assert seen==expect and all(len(x)<=1 for x in poss.values())
    print(name,'exact reciprocity-compatible ranks',sorted(seen))
