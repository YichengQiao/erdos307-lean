from halves import data,here
from fractions import Fraction as Q
from pathlib import Path
import os,re,shutil,subprocess,json,sys
from halves import gp
seed=json.loads((here/'mass-seed.json').read_text());j=json.loads((here/'mass-candidate.json').read_text())['index']
m=seed['residue']+j*seed['period']
env=dict(os.environ);exe=env.get('ECM') or shutil.which('ecm')
if not exe:raise SystemExit('Install GMP-ECM or set ECM.')
start,count,B1,B2=map(int,sys.argv[1:] or [0,60,4500,500000])
for i in range(start,start+count):
    for F,(W,sg) in zip(seed['groups'],[(5*m-2,-1),(5*m+2,1)]):
        D,N=data(F);R=W//D;target=Q(3*W+9*sg,5*W)-Q(N,D)
        lo=(target.denominator+target.numerator-1)//target.numerator
        sig=67239+13*i
        t=subprocess.run([exe,'-sigma',str(sig),str(B1),str(B2)],input=str(R)+'\n',text=True,env=env,capture_output=True)
        if i==start:print('sample gmp-ecm:',t.stdout[-440:],t.stderr[:250],flush=True)
        for f in re.findall(r'Factor found in step \d+:\s*([0-9]+)',t.stdout,re.I):
            f=int(f);assert R%f==0 and 1<f<R
            print('factor',f,'bound',lo,'block',sg,'sigma',sig,flush=True)
            isprime=(gp('print(isprime('+str(f)+'))')==['1'])
            mism=(5*(W//f)-sg*9)%f
            if f<lo or (isprime and mism):
                print('excludes exact candidate at index',j,flush=True)
                (here/'mass-elimination.json').write_text(json.dumps(dict(index=j,block=sg,factor=f,strict_upper=lo,sigma=sig,certified_prime=isprime,local_remainder=mism))+'\n')
                raise SystemExit(0)
    if i%10==9: print('completed curves per block',i+1,flush=True)
