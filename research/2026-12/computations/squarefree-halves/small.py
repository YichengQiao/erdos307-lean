from math import prod,isqrt,gcd
from pathlib import Path
import json
here=Path(__file__).resolve().parent
def sieve(N):
 a=bytearray(b'\1')*(N+1);a[:2]=b'\0\0'
 for p in range(2,isqrt(N)+1):
  if a[p]:a[p*p::p]=b'\0'*((N-p*p)//p+1)
 return [p for p in range(2,N+1) if a[p]]
def scan(last=101,card=9):
 ps=sieve(last)[1:];cnt=0;rows=[]
 def rec(i,m,n,r,S):
  nonlocal cnt
  if r:
   cnt+=1
   for sign in [1,-1]:
    B=m-n;J=B*B-sign*8*n
    if J<0:continue
    g=isqrt(J)
    if g*g!=J:continue
    for q in {(sign*(B+g))//2,(sign*(B-g))//2}:
     if q<=2 or q in S or (q+2)*n!=q*m-sign*q*q or gcd(m,(q+2)*q)>1:continue
     k,rem=divmod(m+sign*2,q+2)
     if rem or k<1 or k%2==0:continue
     if q>10**7:raise ValueError(('large q needs certification',q))
     if any(q%j==0 for j in range(2,isqrt(q)+1)):continue
     rows.append(dict(S=list(S),u=m,n=n,q=q,sign=sign,parameter=k,y=(q+2)*k*k-2))
  if r<card:
   for j in range(i,len(ps)):
    p=ps[j];rec(j+1,m*p,n*p+m,r+1,S+(p,))
 rec(0,1,0,0,())
 print('squarefree odd supports, prime-q half rows',cnt,len(rows),rows[:12])
 (here/'small.json').write_text(json.dumps(rows,indent=1)+'\n')
if __name__=='__main__':scan()
