from small import *
from fractions import Fraction as Q
from functools import lru_cache
import os,subprocess,shutil
def data(P):
 d=prod(P);return d,sum(d//p for p in P)
ps=sieve(100000)
def gp(code,stack="256M"):
 e=dict(os.environ);exe=e.get('GP') or shutil.which('gp')
 if not exe:raise SystemExit("Install PARI/GP or set GP to its executable.")
 r=subprocess.run([exe,'-fq','-s',stack],input=code+'\nquit\n',text=True,env=e,check=True,capture_output=True)
 assert not r.stderr.strip(),r.stderr
 return r.stdout.strip().splitlines()
@lru_cache(None)
def nextp(n):
 if n<ps[-1]:return next(x for x in ps if x>=n)
 return int(gp('print(nextprime('+str(n)+'))')[0])
def crt(r,h,v,m):
 g=gcd(h,m)
 if (v-r)%g:return None
 w=m//g
 return (r+h*((v-r)//g*pow(h//g,-1,w)%w))%(h*w),h*w
