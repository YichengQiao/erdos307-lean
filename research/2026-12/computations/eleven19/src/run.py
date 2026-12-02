"""Bounded, restartable external certificate shards. All completions record an ordered input and transcript digest."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, subprocess, os, hashlib, json, time, itertools
from prepare import here,base
def sha(data):return hashlib.sha256(data).hexdigest()
def filehash(p):return sha(p.read_bytes())
def split(source, span):
    p=base/source
    with p.open('rb') as f:
        for n in itertools.count():
            rows=list(itertools.islice(f,span))
            if not rows:break
            key=source+'.%04d'%n
            path=base/(key+'.input');dat=b''.join(rows)
            if not path.exists():path.write_bytes(dat)
            else:assert path.read_bytes()==dat
            yield key,path,len(rows)
def run(it):
    key,inp,rows=it
    typ,tag,_=key.split('.')
    exe='fast' if typ=='finite' else 'high'
    outputs=here/'records'
    outputs.mkdir(exist_ok=True)
    record=outputs/(key+'.json')
    src=filehash(inp); binary=filehash(base/exe)
    if record.exists():
        old=json.loads(record.read_text())
        if old['input']==src and old['binary']==binary:return old
    start=time.monotonic()
    pending=base/(key+'.open')
    def invoke(exe,inp,pending):
        proc=subprocess.run([str(base/exe),str(inp),str(pending)],capture_output=True)
        if proc.returncode: raise ValueError((key,exe,proc.returncode,proc.stderr[-1500:]))
        agg=[];count=0
        for line in proc.stdout.splitlines():
            cells=list(map(int,line.split()));assert cells[0]==count
            if exe=='fast':assert cells[1]==sum(cells[2:])
            if not agg:agg=[0]*(len(cells)-1)
            if exe=='anchor':cells[-1]=0
            agg=[a+b for a,b in zip(agg,cells[1:],strict=True)]
            count+=1
        return count,agg,sha(proc.stdout)
    n,stats,digest=invoke(exe,inp,pending)
    assert n==rows
    layer={'key':key,'input':src,'rows':rows,'binary':binary,'statistics':stats,'transcript':digest}
    rem=pending.read_bytes()
    if rem and typ=='finite':
        f=base/(key+'.unclosed');na,sa,da=invoke('anchor',pending,f)
        assert na==stats[-1]
        layer.update(anchor_rows=na,anchor_statistics=sa,anchor_transcript=da,anchor_binary=filehash(base/'anchor'))
        rem=f.read_bytes()
    if rem:(outputs/(key+'.open')).write_bytes(rem)
    layer['open']=len(rem.splitlines());layer['seconds']=round(time.monotonic()-start,3)
    tmp=record.with_suffix('.new');tmp.write_text(json.dumps(layer,sort_keys=True)+'\n');tmp.replace(record)
    return layer
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('sector',choices=['finite','high']);ap.add_argument('fourth',type=int,choices=[19]);ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--span',type=int,default=4096);ap.add_argument('--limit',type=int)
    args=ap.parse_args(); items=list(itertools.islice(split(args.sector+'.'+str(args.fourth),args.span),args.limit))
    with ThreadPoolExecutor(args.jobs) as workers:
        for i,summary in enumerate(workers.map(run,items)):
            if i%32==0 or summary['open']:
                print(summary['key'],summary['statistics'],summary['open'],summary['seconds'],flush=True)
    print('finished',len(items),'shards',flush=True)

