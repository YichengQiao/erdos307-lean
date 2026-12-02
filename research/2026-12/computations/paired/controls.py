"""Positive integer synthetic coefficient models, small brute-force comparison and degeneracy regressions."""
from paired import *
def planted(m,x,z,ch):
    def pos(q):
        U,V=(q+2)*m-2,(q+2)*m+2;av,bv=target(q,m,ch)
        return U-x*av,V-z*bv
    L=next((q for q in range(x*x) if pos(q)[0]%(x*x)==0),None)
    R=next((q for q in range(z*z) if pos(q)[1]%(z*z)==0),None)
    if L is None or R is None:return
    first=L+x*x*((R-L)*pow(x*x,-1,z*z)%(z*z))
    for i in range(200):
        q=first+i*x*x*z*z;y=(q+2)*m*m-2
        if q<3 or not q%2 or not trial(q) or not trial(y):continue
        U,V=(q+2)*m-2,(q+2)*m+2
        d,e=U//x,V//z;av,bv=target(q,m,ch)
        a,rem=divmod(av-d,x);b,err=divmod(bv-e,z)
        assert not rem and not err
        if min(a,b)<1:continue
        kind,roots=integer_roots(polynomial(*coefficients(d,a,e,b,ch)))
        assert q in roots
        assert reconstruct(d,a,e,b,q,ch)==('raw integer completion',(m,x,z,y))
        return dict(branch=ch,m=m,q=q,x=x,z=z,y=y,d=d,a=a,e=e,b=b,roots=sorted(roots))
def main():
    found=[]
    for ch in ['regular','biased']:
        for x,z in [(7,11),(9,25)]:
            for m in (3,5,7,9,11,13,15,17,19,21):
                res=planted(m,x,z,ch)
                if res:found.append(res);break
    assert len(found)==4
    for o in found:print('synthetic positive integer data',o)
    count=0;true=0;zero=0
    for d,a,e,b,ch in itertools.product(range(1,7),range(1,7),range(1,7),range(1,7),('regular','biased')):
        c=coefficients(d,a,e,b,ch)
        f=polynomial(*c);typ,roots=integer_roots(f)
        for q in (1,3,5,7,9):
            N,D,T,G=[val(z,q) for z in c]
            if not D or not G:zero+=1
            for m in (1,3,5,7,9):
                U,V=(q+2)*m-2,(q+2)*m+2;A,B=target(q,m,ch)
                direct=(a*U+d*d==d*A and b*V+e*e==e*B)
                assert direct==(D*m==N and G*m==T);count+=1
                if direct:
                    true+=1;assert typ=='identity' or q in roots
    assert zero
    assert integer_roots((0,0,0))==('identity',set()) and integer_roots((0,0,12))==('constant',set())
    print('cleared equation comparisons',count,'true',true,'zero-denominator tuples',zero,'separate explicit positive controls',len(found))
    (here/'positive.json').write_text(json.dumps(found,indent=2)+'\n')
if __name__=='__main__':main()

