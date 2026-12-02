from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import tarfile,sys
def run(work):
    with tarfile.open(work/'src/eleven-second7-source.tar.gz') as tar:
        name=next(n for n in tar.getnames() if n.endswith('/eleven-second7/check.py'))
        code=tar.extractfile(name).read()
    ctx={'__file__':str(Path(__file__).resolve()),'__name__':'frozen_single_square'}
    exec(compile(code,name,'exec'),ctx)
    primes,mass,alt=(ctx[k] for k in ('P','mass','alternate_high'))
    totals=[0]*5;stream=sha256();n=0
    files=sorted((work/'native').glob('high.19.*.input'));assert len(files)==803
    for f in files:
        raw=f.read_bytes().splitlines()
        ix=int.from_bytes(sha256(('wave5-all-shards:'+f.name).encode()).digest(),'big')%len(raw)
        for ln in ([raw[ix]] if f!=files[-1] else raw):
            stream.update(ln+b'\n');S=tuple(map(int,ln.split()));Q=[p for p in primes if p not in S];assert S[:4]==(2,5,7,19)
            L=1/(mass(S)+F(1,3001)+F(1,1700384808));gap=L-mass(Q[:49]);cap=min(1079,1//gap) if gap>0 else 1079
            largest=mass(Q[:51]);forced=sum(largest-F(1,p)<L for p in Q[:50])
            got=alt((*S,cap,forced,int(L*2**41)-50));totals=[a+b for a,b in zip(totals,got)];n+=1
    print('803 strata, complete final shard:',n,'sample digest',stream.hexdigest(),'visits, weak hits, integral products, integral sums, recovered pairs',totals);assert totals[-1]==0
if __name__=='__main__':run(Path(sys.argv[1]))

