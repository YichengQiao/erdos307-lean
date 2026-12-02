from pathlib import Path
from fractions import Fraction
from math import prod,isqrt
import json,hashlib,subprocess,os,shutil
here=Path(__file__).resolve().parent
src=here
seed=json.loads((src/'mass-seed.json').read_bytes()); candidate=json.loads((src/'mass-candidate.json').read_bytes())
cert=src/'mass-y.ecpp';h=hashlib.sha256(cert.read_bytes()).hexdigest()
assert h=='e70d9eb85cf6db4ae27235171bb22d86faed0924eeed8bbce615d04813e36642'
Y=candidate['y'];M=isqrt((Y+2)//5)
assert 5*M*M-2==Y and M==seed['residue']+seed['period']*candidate['index']
u,v=5*M-2,5*M+2
N=5*Y+6; D=6*Y
assert u*v==N
G,H=seed['groups']; allp=G+H
assert len(set(allp+[2,3,Y]))==211 and all(2<=p and all(p%b for b in range(2,isqrt(p)+1)) for p in allp)
for half,ps in [(u,G),(v,H)]:
    for p in ps:
        assert half%p==0 and N%(p*p)==(D*p)%(p*p)!=0
assert sum((Fraction(1,p) for p in [2,3,Y]+allp),Fraction())>2
gp=os.getenv('GP') or shutil.which('gp');env=dict(os.environ)
if not gp:raise SystemExit('Install PARI/GP or set GP.')
cmd='c=read("mass-y.ecpp");print([c[1][1]=='+str(Y)+',primecertisvalid(c),#c])\n'
out=subprocess.run([gp,'-q','-f'],cwd=src,input=cmd,text=True,capture_output=True,env=env,check=True)
assert not out.stderr.strip() and out.stdout.startswith('[1, 1, ')
print('Exact reconstruction with index',candidate['index'],'Y digits',len(str(Y)),'ECPP hash',h,'GP [match,valid,chain length]',out.stdout.strip())
print('Independent trial prime checks and congruences N == p * 6Y (mod p²) for',len(allp),'distinct forced factors, with intended two block assignments. 211 support entries distinct, fixed mass > 2.')
