from halves import data,gp,ps,here
from fractions import Fraction
from math import prod
import json
F=ps[3:64]
D,N=data(F)
code=f'd={D};forprime(x={F[-1]+1},20000000,if((d*x+2)%15==0,m=(d*x+2)/5;v=d*x+4;y=5*m^2-2;if(ispseudoprime(v)&&ispseudoprime(y),print([x,m,v,y,isprime(x),isprime(v),isprime(y)]);break)))'
x,m,v,y,*proof=json.loads(gp(code)[0]);assert proof==[1,1,1]
P=[2,3,y];Q=F+[x,v]
assert len(set(P+Q))==len(P+Q) and len(Q)==63 and data(P)[1]==prod(Q)
actual=sum(Fraction(1,p) for p in P)*sum(Fraction(1,p) for p in Q)
assert actual<1
res=dict(P=P,Q=Q,parameter=m,first_cross=data(P)[1],second_defect=data(P)[0]-data(Q)[1])
(here/'positive-first.json').write_text(json.dumps(res,indent=1)+'\n')
print('true count',len(P),len(Q),'three new gp isprime',proof,'x',x,'digits(v,y)',len(str(v)),len(str(y)))
print('first_cross_exact',data(P)[1]==prod(Q),'product',float(actual),'fails second cross',res['second_defect']>0)
