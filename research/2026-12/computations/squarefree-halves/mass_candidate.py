from halves import gp,here,ps
import json
def run():
    d=json.loads((here/'mass-seed.json').read_text());r=d['residue'];h=d['period']
    fixed=set(sum(d['groups'],[]));ok=bytearray([1])*30000
    for p in ps:
        if p<7 or p in fixed:continue
        for sg in (1,-1):
            first=(2*sg-5*r)*pow(5*h,-1,p)%p
            allowed=(sg*(2-9*p*pow(5,-1,p*p))-5*r)*pow(5*h,-1,p*p)%(p*p)
            for j in range(first,len(ok),p):
                if j%(p*p)!=allowed:ok[j]=0
    good=[i for i,f in enumerate(ok) if f]
    print('indices 0..29999; surviving local prime checks through',ps[-1],len(good),flush=True)
    for start in range(0,len(good),160):
        code='v='+str(good[start:start+160])+';r='+str(r)+';h='+str(h)+';for(i=1,#v,y=5*(r+h*v[i])^2-2;if(ispseudoprime(y),print(v[i]);break))'
        out=gp(code)
        if out:
            j=int(out[0]);m=r+j*h;y=5*m*m-2
            print('BPSW probable prime index',j,'digits',len(str(y)),flush=True)
            (here/'mass-candidate.json').write_text(json.dumps(dict(index=j,y=y))+'\n')
            return
    print('no probable prime tested',flush=True)
if __name__=='__main__':run()
