from halves import data,here,ps
from math import gcd,prod
from fractions import Fraction
import json
def main():
    totals=[0,0];raw_pairs=0;instances=0;examples={}
    for q in ps[1:45]:
        for m in range(3,90,2):
            u=(q+2)*m-2;v=u+4;y=(q+2)*m*m-2
            assert gcd(u,v)==1
            A=2*q*y
            tup=[(q*(m-1),q*(m+1)),((2*q+2)*m-q-2,q-2-2*m)]
            predicts={h for h in tup if min(h)>=0}
            x0=A*pow(v,-1,u)%u
            seen=set()
            for x in range(x0,A//v+1,u):
                yy=(A-x*v)//u
                assert x*v+yy*u==A and (Fraction(1,2)+Fraction(1,q)+Fraction(1,y))*(Fraction(x,u)+Fraction(yy,v))==1
                seen.add((x,yy))
                j=tup.index((x,yy));totals[j]+=1
                if yy>0 and j not in examples:
                    examples[j]=dict(q=q,m=m,U=u,V=v,Y=y,NU=x,NV=yy)
            assert seen==predicts
            raw_pairs+=len(seen);instances+=1
    print('raw positive-semidefinite lattice enumeration',instances,'instances',raw_pairs,'coefficient solns',totals)
    print('two all-positive integer numerator controls',examples)
    # Synthesize integral rows in all four one-cofactor inversions independently.
    positives={}
    for q in range(3,40,2):
        for m in range(3,260,2):
            for j,(sg,n) in enumerate(((1,q*(m-1)),(-1,q*(m+1)),(1,(2*q+2)*m-q-2),(-1,q-2-2*m))):
                if n<=0 or j in positives:continue
                w=(q+2)*m-2*sg
                for x in range(3,w,2):
                    if w%x:continue
                    D=w//x
                    if (n-D)%x:continue
                    N=(n-D)//x
                    if not 0<N<D:continue
                    A,B=[(D-N,-2*N),(D-N,-2*N),(2*D-N,2*(D-N)),(-N,-2*(D+N))][j]
                    g=gcd(A,B);a=A//g;b=B//g
                    z=a*q+b; R=sg*b*b-D*b*a+2*D*a*a
                    if R==0 or z==0:continue
                    assert R%z==0 and (A*q+B)*x==sg*q*q+D*q+2*D
                    positives[j]=[q,m,D,N,x,z,R];break
    print('planted one-cofactor resultant controls',positives)
if __name__=='__main__':main()
