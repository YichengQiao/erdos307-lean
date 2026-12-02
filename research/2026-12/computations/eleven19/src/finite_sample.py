"""Select actual rows before looking at their decisions. Compare the original scanner and the accelerated scanner."""
from prepare import base,src,here,subst
import os,sys,random,subprocess,tarfile,tempfile
from pathlib import Path
from collections import Counter
tags=list(map(int,sys.argv[1:])) if len(sys.argv)>1 else [13,17]
with tempfile.TemporaryDirectory() as tmp:
    loc=Path(tmp)
    raw=(src/'finite.cpp').read_text()
    code=subst(raw,[('#define E307_RIGHT_COUNT 49','#define E307_RIGHT_COUNT 50'),('../../../anchors/sixfixed.cpp',str(base/'archive_six.cpp')),('j<48','j<49'),('short,11','short,10'),('j<10','j<9'),('c[9]','c[8]'),('c[10]','c[9]'),('count==49','count==50'),('count!=49','count!=50'),('c.data(),46','c.data(),47'),('{47,48,45,49,44,43,42}','{48,49,46,50,45,44,43,42}')])
    p=loc/'reference.cpp';p.write_text(code)
    prefix=Path(os.getenv('GMP_PREFIX','/usr'))
    lib=prefix/'lib/x86_64-linux-gnu'
    subprocess.run(['g++','-O3','-std=c++17','-I'+str(prefix/'include'),'-I'+str(prefix/'include/x86_64-linux-gnu'),'-L'+str(lib),'-Wl,-rpath,'+str(lib),str(p),'-o',str(loc/'reference'),'-lgmpxx','-lgmp'],check=True)
    for tag in tags:
        paths=sorted(base.glob('finite.'+str(tag)+'.*.input'))
        rng=random.Random(725000+tag);sample=[]
        for path in rng.sample(paths,min(len(paths),32)):
            lines=path.read_bytes().splitlines()
            sample.extend(rng.sample(lines,min(len(lines),3)))
        inp=loc/'plan';inp.write_bytes(b'\n'.join(sample)+b'\n')
        results=[]
        for exe in [loc/'reference',base/'fast']:
            tmp1=loc/'stage1';tmp2=loc/'stage2'
            raw=subprocess.check_output([str(exe),str(inp),str(tmp1)])
            stats=list(zip(*[list(map(int,line.split()))[1:] for line in raw.splitlines()]))
            subprocess.run([str(base/'anchor'),str(tmp1),str(tmp2)],stdout=subprocess.DEVNULL,check=True)
            assert not tmp2.read_bytes()
            results.append(list(map(sum,stats)))
        assert results[0][0]==results[1][0] and len(sample)==96
        print('fourth',tag,'sample rows',len(sample),'original/fast counts',results,'post-anchor unresolved 0/0',flush=True)

