from pathlib import Path
import json,hashlib,gzip,argparse
def audit(work,name,expected):
    rows=[]
    for i in range((expected+4095)//4096):
        key=f'{name}.19.{i:04d}';r=json.loads((work/'src/records'/(key+'.json')).read_bytes())
        assert r['key']==key and r['rows']==min(4096,expected-i*4096)
        assert hashlib.sha256((work/'native'/(key+'.input')).read_bytes()).hexdigest()==r['input']
        rows.append({k:v for k,v in r.items() if k not in ('binary','anchor_binary','seconds')})
    assert sum(r['rows'] for r in rows)==expected
    totals=list(map(sum,zip(*(r['statistics'] for r in rows))))
    na=sum(r.get('anchor_rows',0) for r in rows)
    anchors=[sum(r.get('anchor_statistics',[0]*4)[i] for r in rows) for i in range(3)]
    pending=sum(r['open'] for r in rows)
    if name=='finite':assert totals[0]==1836517324==sum(totals[1:]) and na==totals[-1]
    if name=='high':assert totals[-1]==pending
    raw=b''.join(json.dumps(r,sort_keys=True,separators=(',',':')).encode()+b'\n' for r in rows)
    return dict(rows=expected,shards=len(rows),counts=totals,anchor_rows=na,anchor_counts=anchors,unresolved=pending,stream_sha256=hashlib.sha256(raw).hexdigest()),raw
def both(work):
    d={};stream=b''
    for s,n in [('finite',13437504),('high',3285882)]:
        d[s],data=audit(work,s,n);stream+=data
    return d,stream
if __name__=='__main__':
    import sys
    d,stream=both(Path(sys.argv[1]));data=json.dumps(d,indent=2)+'\n'
    print(data)
    if len(sys.argv)>2:
        folder=Path(sys.argv[2]);folder.mkdir(exist_ok=True,parents=True)
        (folder/'verified.json').write_text(data);(folder/'shards.jsonl.gz').write_bytes(gzip.compress(stream,mtime=0))

