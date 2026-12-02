from math import ceil
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
def load(directory,groups=((17,1510174,250902),(13,7446492,2058273))):
    out={};hashes={}
    for tag,fr,hr in groups:
        for typ,nrows in [('finite',fr),('high',hr)]:
            sector=typ+'.'+str(tag);records=[]
            for i in range(ceil(nrows/4096)):
                key=sector+'.%04d'%i
                row=json.loads((directory/(key+'.json')).read_bytes())
                assert row['key']==key and row['rows']==min(4096,nrows-i*4096) and row['open']==0
                assert len(row['input'])==len(row['transcript'])==64
                r={k:v for k,v in row.items() if k not in ['seconds','binary','anchor_binary']}
                records.append(r)
            totals=[sum(r['statistics'][i] for r in records) for i in range(len(records[0]['statistics']))]
            assert sum(r['rows'] for r in records)==nrows
            if typ=='finite':
                anchors=[sum(r.get('anchor_statistics',[0]*4)[i] for r in records) for i in range(3)]
                assert totals[0]==sum(totals[1:]) and totals[-1]==sum(r.get('anchor_rows',0) for r in records) and anchors[-1]==0
            else:anchors=None;assert totals[-1]==0
            out[sector]=dict(rows=nrows,shards=len(records),counts=totals,anchors=anchors,open=0)
            hashes[sector]=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return {'summary':out,'stream_sha256':hashes}
if __name__=='__main__':
    import sys
    data=load(Path(sys.argv[1]) if len(sys.argv)>1 else here/'records')
    print(json.dumps(data,indent=2))

