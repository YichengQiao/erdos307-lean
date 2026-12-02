"""Check all receipts, optionally regenerating every upper-shell mask sweep."""
import argparse, hashlib, os, subprocess, sys, tempfile, shutil
from pathlib import Path
root=Path(__file__).resolve().parent
args=argparse.ArgumentParser()
args.add_argument('--full',action='store_true')
args.add_argument('--threads',type=int,default=4)
opt=args.parse_args()
assert opt.threads>0
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def report_masks(txt): return sorted(s for s in txt.splitlines() if s.startswith('word_mask '))
def run(cmd, extra=None, capture=False):
    return subprocess.run(cmd,cwd=root,env=dict(os.environ,**(extra or {})),
                          capture_output=capture,text=True,check=True)
for line in (root/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    assert sha(root/n)==h,n
if opt.full:
    # All native output is written under a disposable copy of the verified sources.
    _copy=tempfile.TemporaryDirectory(prefix='frame283-data-')
    isolated=Path(_copy.name)/'frame283'
    shutil.copytree(root,isolated)
    root=isolated
print('frozen input manifest verified',flush=True)
py=[sys.executable,'-B']
run(py+['prior/compare.py'])
run(py+['review.py','merged.jsonl'])
run(py+['controls.py'])
run(py+['verify_words.py'])
if opt.full:
    with tempfile.TemporaryDirectory(prefix='smaller-tail-replay-') as work:
        for mode,k,label in [('baseline',11,'upper-baseline'),('fast',10,'upper10'),('fast',9,'upper9'),('fast',8,'upper8'),('post',10,'post10')]:
            base=root/f'{mode}-{10**k}'
            manifest={str(base)+n:sha(Path(str(base)+n)) for n in ['-bands.tsv','-hits.tsv']}
            result=run(py+['upper.py',mode,str(10**k),str(opt.threads)],
                       {'FRAME_UPPER_TMP':work,'FRAME_UPPER_BOUND':str(10**(k+1))},True)
            for file,h in manifest.items(): assert sha(Path(file))==h,file
            ref=(root/(label+'.log')).read_text()
            assert report_masks(ref)==report_masks(result.stderr+'\n'+result.stdout)
            print(mode,k,'all regenerated bands and individual word hits match',flush=True)
print('exit=0',flush=True)
