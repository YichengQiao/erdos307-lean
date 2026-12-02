from halves import data,gp,ps,here
from math import gcd
from collections import Counter
import json,hashlib

def cores():
    result=set()
    odd=ps[1:]
    for i in (0,1,2,3,4,5,7,11):
        for n in (1,2,3,4,5,8,9,60,61,94,95,138,139,198,199,206,207,220,221,250,251):
            for off in (0,1,3):
                F=tuple(odd[i:i+n-1]+[odd[i+n-1+off]])
                D,N=data(F)
                if 2*N>=D and 1000*N<997*D:result.add(F)
    for n in (60, 88, 110, 140, 178, 220, 260, 302):
        for i in (0,16,23,40,67):
            for off in (0,2):
                F=tuple(odd[i:i+n-1]+[odd[i+n-1+off]])
                D,N=data(F)
                if 3*N>=5*D or 3*N<D:result.add(F)
    return sorted(result,key=lambda v:(len(v),v))

def run():
    ledger=[];work=[]
    for F in cores():
        D,N=data(F)
        for name,sg,A,B in [('regularU',1,D-N,-2*N),('regularV',-1,D-N,-2*N),('otherU',1,2*D-N,2*(D-N)),('otherV',-1,-N,-2*(D+N))]:
            g=gcd(A,B);a=A//g;b=B//g
            R=abs(sg*b*b-D*b*a+2*D*a*a);l=abs(a)
            assert R>0 and gcd(l,R)==1
            # R>0 explicitly rules out a common root of the two polynomials.
            k=1
            while (k*l)**3<=R or gcd(k,R)>1:k+=1
            h=k*l
            row=dict(F=F,case=name,classes=0,divisors=0,pairs=[])
            ledger.append(row)
            for jsg in (1,-1):
                rem=(jsg*b)%l
                for r in range(rem,h,l):
                    if gcd(r,h)==1:
                        row['classes']+=1
                        work.append((row,R,r,h,a,b,A,B,jsg,sg,D,N))
    for i in range(0,len(work),200):
        group=work[i:i+200]
        out=gp('\n'.join(f'print(divisorslenstra({R},{r},{h}))' for row,R,r,h,*_ in group));assert len(out)==len(group)
        for (row,R,r,h,a,b,A,B,jsg,sg,D,N),vals in zip(group,out):
            for v in json.loads(vals):
                assert R%v==0 and v%h==r
                row['divisors']+=1
                q,rr=divmod(jsg*v-b,a)
                if rr or q<=2 or q%2==0:continue
                x,rr=divmod(sg*q*q+D*q+2*D,A*q+B)
                if rr or x<=2 or x%2==0:continue
                m,rr=divmod(D*x+sg*2,q+2)
                if rr or m<1 or m%2==0:continue
                if row['case'].startswith('regular'):assert x*N+D==q*(m-sg)
                elif sg==1:assert x*N+D==(2*q+2)*m-q-2
                else:assert x*N+D==q-2-2*m
                row['pairs'].append([q,x,m])
    (here/'inverse-results.json').write_text(json.dumps(ledger,separators=(',',':'))+'\n')
    print('core sizes',sorted(Counter(map(len,cores())).items()))
    print('distinct cores',len(cores()),'at least 61',sum(len(F)>=61 for F in cores()))
    print('cases',len(ledger),'Lenstra classes',len(work),'divisors',sum(r['divisors'] for r in ledger),'integral positive odd q,x,m',sum(len(r['pairs']) for r in ledger))
    for r in ledger:
        if r['pairs']:print(len(r['F']),r['F'][0],r['case'],r['pairs'])
    print('SHA256',hashlib.sha256((here/'inverse-results.json').read_bytes()).hexdigest())
if __name__=='__main__':run()
