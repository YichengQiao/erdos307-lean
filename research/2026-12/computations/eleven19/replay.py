"""Rebuild the fourth-prime-19 computation in a new temporary tree, then check every archived shard."""
from pathlib import Path
import tempfile,sys,os,subprocess,gzip,json,time,argparse
from audit import both
here=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8);ap.add_argument('--high-jobs',type=int,default=2);a=ap.parse_args()
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='wave5-eleven19-cold-') as new:
        work=Path(new)
        subprocess.run([sys.executable,'-Bu',str(here/'stage.py'),'--work',new,'--jobs',str(a.jobs),'--high-jobs',str(a.high_jobs)],check=True)
        result,stream=both(work)
        assert result==json.loads((here/'verified.json').read_bytes())
        assert stream==gzip.decompress((here/'shards.jsonl.gz').read_bytes())
        assert not any(v['unresolved'] for v in result.values())
        for name in ['controls.log','tree.log','finite-sample.log']:
            print((work/name).read_text().strip(),flush=True)
        print(json.dumps(result,indent=2),flush=True)
        subprocess.run([sys.executable,'-Bu',str(here/'positive_recovery.py')],check=True)
        subprocess.run([sys.executable,'-Bu',str(here/'sample_high.py'),new],check=True)
    print('All ordered shard data and counts reproduced in an empty tree; exit 0; seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__': main()

