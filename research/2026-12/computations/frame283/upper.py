"""Reproduce the pinned 10^11 mass table and scan a lower shell with a uint64 modular frame."""
from pathlib import Path
import sys,os,tempfile,subprocess,hashlib
here=Path(__file__).resolve().parent
old=here/'prior/mass'
_tmp=tempfile.TemporaryDirectory() if not os.environ.get('FRAME_UPPER_TMP') else None
work=Path(os.environ['FRAME_UPPER_TMP']) if _tmp is None else Path(_tmp.name)
work.mkdir(exist_ok=True)
def command(cmd,stdout=None):
    with (stdout.open('w') if stdout else open(os.devnull,'w')) as out:
        subprocess.run([str(x) for x in cmd],cwd=work,stdout=out,env=env,check=True)
if __name__=='__main__':
    mode=sys.argv[1];limit=int(sys.argv[2]);jobs=int(sys.argv[3]) if len(sys.argv)>3 else 7
    env=dict(os.environ,OMP_NUM_THREADS=str(jobs),PYTHONDONTWRITEBYTECODE='1')
    hints=[Path(os.getenv('GMP_PREFIX','/usr'))]
    pre=next(p for p in hints if (p/'include/gmpxx.h').is_file())
    lib=pre/'lib/x86_64-linux-gnu';env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
    core=old.parent/'core.txt';window=work/f'windows-{limit}.txt'
    command([sys.executable,old/'windows.py',core,limit,window])
    code=(old/'mass.cpp').read_text()
    if mode=='fast':
        import merge_upper
        code=merge_upper.patch(code,int(os.environ.get('FRAME_UPPER_BOUND',10**11)))
    elif mode=='post':
        import post_upper
        code=post_upper.patch(code,int(os.environ.get('FRAME_UPPER_BOUND',10**11)))
    elif mode!='baseline':raise ValueError(mode)
    source=work/(mode+'-'+str(limit)+'.cpp');source.write_text(code);program=work/(mode+'-'+str(limit)+'.out')
    command(['g++','-O3','-march=native','-std=c++20','-fopenmp','-I'+str(pre/'include'),'-I'+str(pre/'include/x86_64-linux-gnu'),'-L'+str(lib),source,'-o',program,'-lgmpxx','-lgmp'])
    bands=here/f'{mode}-{limit}-bands.tsv';hits=here/f'{mode}-{limit}-hits.tsv';log=here/f'{mode}-{limit}.log'
    command(['/usr/bin/time','-o',str(here/f'{mode}-{limit}-time.log'),program,core,window,limit,46,31,bands,hits],log)
    if mode=='baseline' and limit==10**11:
        assert bands.read_bytes()==(old/'bands11.tsv').read_bytes() and hits.read_bytes()==(old/'hits11.tsv').read_bytes()
        assert window.read_bytes()==(old/'threshold11.txt').read_bytes()
        print('All 8993 original band outputs and both window endpoints coincide byte for byte.')
    print(log.read_text())

