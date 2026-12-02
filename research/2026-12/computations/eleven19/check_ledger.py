"""Verify the complete published shard stream without executing the two native searches."""
from pathlib import Path
import gzip,hashlib,json
root=Path(__file__).resolve().parent
records=gzip.decompress((root/'shards.jsonl.gz').read_bytes()).splitlines(keepends=True)
expected=json.loads((root/'verified.json').read_bytes())
offset=0
for sector in ('finite','high'):
    ref=expected[sector]; chunk=records[offset:offset+ref['shards']];offset+=len(chunk)
    assert len(chunk)==ref['shards']
    rows=[json.loads(line) for line in chunk]
    assert all(line==json.dumps(row,sort_keys=True,separators=(',',':')).encode()+b'\n' for line,row in zip(chunk,rows))
    assert [r['key'] for r in rows]==[f'{sector}.19.{i:04d}' for i in range(len(rows))]
    assert all(r['rows']==min(4096,ref['rows']-4096*i) for i,r in enumerate(rows))
    assert all(r['open']==0 for r in rows) and sum(r['rows'] for r in rows)==ref['rows']
    assert list(map(sum,zip(*(r['statistics'] for r in rows))))==ref['counts']
    assert sum(r.get('anchor_rows',0) for r in rows)==ref['anchor_rows']
    assert [sum(r.get('anchor_statistics',[0]*3)[i] for r in rows) for i in range(3)]==ref['anchor_counts']
    assert hashlib.sha256(b''.join(chunk)).hexdigest()==ref['stream_sha256']
    print(sector,ref['shards'],'ordered shards;',ref['rows'],'prefixes; zero unresolved')
assert offset==len(records)==4084
