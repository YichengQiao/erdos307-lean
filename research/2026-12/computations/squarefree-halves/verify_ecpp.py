from halves import here,gp
from math import gcd,isqrt,prod
from fractions import Fraction as Q
import json,os
os.chdir(here)
s=json.loads((here/'mass-seed.json').read_text());c=json.loads((here/'mass-candidate.json').read_text())
m=s['residue']+c['index']*s['period'];y=5*m*m-2;u=5*m-2;v=u+4
assert c['y']==y and len(str(y))==2221
if not (here/'mass-y-certificate.txt').exists():
    assert gp('c=read("mass-y.ecpp");write("mass-y-certificate.txt",c);print(primecertisvalid(c))')==['1']
assert gp('c=read("mass-y-certificate.txt");print([c[1][1]=='+str(y)+',primecertisvalid(c),#c])')[0].startswith('[1, 1, ')
left=[2,3,y];G=sum(s['groups'],[])
assert len(set(left+G))==211 and all(all(p%d for d in range(2,isqrt(p)+1)) for p in G)
assert all((u*v)%p==0 and (u*v)%(p*p) and ((u*v)//p-6*y)%p==0 for p in G)
assert all(u%p==0 for p in s['groups'][0]) and all(v%p==0 for p in s['groups'][1])
assert u*v==5*y+6 and sum((Q(1,p) for p in left+G),Q())>2
print('readable ECPP [matches candidate, valid, chain length]',gp('c=read("mass-y-certificate.txt");print([c[1][1]=='+str(y)+',primecertisvalid(c),#c])')[0])
print('actual 3 left primes, 208 fixed right primes, all 211 distinct; all valuations exactly one, all 208 cross residues exact, fixed mass >2')
