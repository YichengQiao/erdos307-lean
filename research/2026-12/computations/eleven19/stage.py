"""Wave five, fourth prime 19. Build the fourth-prime-19 case in a fresh working directory."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, hashlib, os, subprocess, sys, tarfile, tempfile, json, time
HERE=Path(__file__).resolve().parent
def stage(work):
    from shutil import copytree
    src=work/'src'
    copytree(HERE/'src',src,dirs_exist_ok=True)
    return src
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--work',type=Path,required=True);ap.add_argument('--jobs',type=int,default=9);ap.add_argument('--high-jobs',type=int,default=3);ap.add_argument('--resume',action='store_true');args=ap.parse_args()
    work=args.work.resolve();src=stage(work);native=work/'native';env=dict(os.environ,E307_W4_TMP=str(native),PYTHONDONTWRITEBYTECODE='1')
    start=time.monotonic()
    def run(cmd,log):
        with (work/log).open('w') as out:subprocess.run(list(map(str,cmd)),stdout=out,stderr=subprocess.STDOUT,cwd=src,env=env,check=True)
    if not args.resume:
        run([sys.executable,'-B','controls.py'],'controls.log')
        run([sys.executable,'-B','prepare.py'],'compile.log')
        run([sys.executable,'-B','estimate_next.py'],'estimate.log')
        run([native/'tree-third7-wave4',19,native/'finite.19',native/'high.19'],'tree.log')
    def sector(name,jobs):
        run([sys.executable,'-Bu','run.py',name,19,'--jobs',jobs],name+'.log')
    with ThreadPoolExecutor(2) as pool:
        futures=[pool.submit(sector,'finite',args.jobs),pool.submit(sector,'high',args.high_jobs)]
        for f in futures:f.result()
    run([sys.executable,'-Bu','finite_sample.py',19],'finite-sample.log')
    print('Native sectors complete',work,'seconds',round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':main()

