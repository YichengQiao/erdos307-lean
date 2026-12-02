from halves import data,here,ps,gp,crt,nextp
from fractions import Fraction as Q
from math import prod,gcd
import json
def run():
    groups=[[],[]];masses=[Q(),Q()];target=Q(59,100)
    for p in ps[3:]:
        i=min(range(2),key=masses.__getitem__)
        if masses[i]+Q(1,p)>=Q(3,5):continue
        groups[i].append(p);masses[i]+=Q(1,p)
        if min(masses)>=target:break
    for i in (0,1):
        while Q(3,5)-masses[i]>Q(1,10**10):
            left=Q(3,5)-masses[i]
            p=nextp(max(7,left.denominator//left.numerator+1))
            while p in groups[0] or p in groups[1]:p=nextp(p+1)
            groups[i].append(p);masses[i]+=Q(1,p)
    assert min(masses)>=target and max(masses)<Q(3,5) and sum(masses,Q(5,6))>2
    r,h=3,6
    for G,sg in zip(groups,[1,-1]):
        for p in G:
            n=p*p
            w=pow(5,-1,n)
            a=sg*(2*w-p*9*w*w)%n
            r,h=crt(r,h,a,n)
    u,v,y=5*r-2,5*r+2,5*r*r-2
    P0=6*y;W=u*v
    assert 5*y+6==W and all(W%(p*p)!=0 and W%p==0 and (W//p-P0)%p==0 for G in groups for p in G)
    assert all(u%p==0 for p in groups[0]) and all(v%p==0 for p in groups[1])
    assert all(gcd(p,h//(p*p))==1 for G in groups for p in G)
    out=dict(q=3,groups=groups,residue=r,period=h)
    (here/'mass-seed.json').write_text(json.dumps(out,indent=1)+'\n')
    print('group sizes',list(map(len,groups)),'prime count including 2,3',sum(map(len,groups))+2,'max marked prime',max(groups[0]+groups[1]))
    print('two masses',list(map(float,masses)),'total fixed mass',float(sum(masses,Q(5,6))),'both below target',max(masses)<Q(3,5))
    print('digits parameter,period,y',len(str(r)),len(str(h)),len(str(y)),'all fixed p: v_p(W)=1, W/p == D(P) mod p',True)
if __name__=='__main__':run()
