from halves import gp,here
from math import prod
import sys,json
def run(limit):
    code=('forstep(m=3,%d,2,forprime(a=m+1,3*m,d=a-m;h=m*a;c=2*(m+1)^2;w=h^2+d*c;fordiv(w,k,if(k^2<w && (k+h)%%d==0 && (w/k+h)%%d==0,b=(k+h)/d;v=(w/k+h)/d;if(a<b && isprime(b) && isprime(v),V=a*b*v;q=(V-2)/m-2;y=(q+2)*m^2-2;print([m,a,b,v,q,y,isprime(q),isprime(y)]))))))'%limit)
    rows=[json.loads(line) for line in gp(code)]
    for m,a,b,c,q,y,qp,yp in rows:
        assert a<b<c and m<a<=3*m and (q+2)*m+2==a*b*c and a*b+a*c+b*c==q-2-2*m
    (here/'alternate-triples.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print('3 <= odd m <=',limit,'all distinct prime triples on V',len(rows),'q prime',sum(v[6] for v in rows),'q,y both prime',sum(v[6] and v[7] for v in rows))
    print('earliest positive rows',rows[:5])
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 1201)
