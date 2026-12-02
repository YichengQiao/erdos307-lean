from pathlib import Path
import argparse, tarfile, hashlib, subprocess, os
here=Path(__file__).resolve().parent
base=Path(os.environ['E307_W4_TMP'])
base.mkdir(exist_ok=True,parents=True)
src=here/'templates'
def subst(s,changes):
    for a,b in changes:
        assert s.count(a)>=1,a
        s=s.replace(a,b)
    return s
def prepare(target=None):
    def get(name):return (src/Path(name).name).read_text()
    six=get('anchors/sixfixed.cpp')
    tree=subst(get('eleven-second7/tree.cpp'),[
     ('third=std::stoi(argv[1]);','int fourth=std::stoi(argv[1]); third=11; if(fourth!=13&&fourth!=17)return 3;'),
     ('pos={0,3};visit(14,9,weight[0]+weight[3],down[0]+down[3]);','I dd=1,aa=0;U w=0,l=0;for(int q:{2,5,11,fourth}){int idx=std::lower_bound(p.begin(),p.end(),q)-p.begin();pos.push_back(idx);w+=weight[idx];l+=down[idx];aa=aa*q+dd;dd*=q;}visit(dd,aa,w,l);')])
    (base/'tree.cpp').write_text(tree)
    (base/'archive_six.cpp').write_text(six)
    (base/'archive_seven.cpp').write_text(get('anchors/seven_reciprocal.cpp'))
    a=six.index('    U prefix[lim+1]');b=six.index('    int f=0;',a)
    fs=six[:a]+'    const U* prefix=cached_h;const int* pp=cached_pp;\n'+six[b:]
    fs=fs[:fs.index('int main(int argc')]
    (base/'fast_six.cpp').write_text('#define E307_RIGHT_COUNT 50\n'+fs.replace('Result solve(','U cached_h[lim+1]{};int cached_pp[lim]{};\nResult solve('))
    anchor=subst(get('twelve13/anchor.cpp'),[('#define E307_RIGHT_COUNT 49','#define E307_RIGHT_COUNT 50'),('../../../anchors/sixfixed.cpp','archive_six.cpp'),('int,11','int,10'),('i<11','i<10'),('constexpr int n=46;','constexpr int n=47;'),('||mask!=16','||mask<=0'),('auto result=check8(s,4);','Counts result; for(int t=1;t<29;t++) if(mask & (1<<t)){ auto r=check8(s,t); result.raw+=r.raw; result.pass+=r.pass; result.bad+=r.bad; result.margin=std::min(result.margin,r.margin); } if(mask&1)return 9;')])
    (base/'anchor.cpp').write_text(anchor)
    paths=[Path(os.environ['GMP_PREFIX'])] if 'GMP_PREFIX'in os.environ else [Path('/usr')]
    pre=next(p for p in paths if (p/'include/gmpxx.h').is_file())
    lib=pre/'lib/x86_64-linux-gnu'
    for name in ('tree','fast','anchor','high'):
        if target is not None and name!=target:continue
        target_src=here/(name+'.cpp')
        if target_src.exists(): (base/(name+'.cpp')).write_bytes(target_src.read_bytes())
        if not (base/(name+'.cpp')).exists():continue
        subprocess.run(['g++','-O3','-std=c++17','-I'+str(pre/'include'),'-I'+str(pre/'include/x86_64-linux-gnu'),'-L'+str(lib),'-Wl,-rpath,'+str(lib),str(base/(name+'.cpp')),'-o',str(base/name),'-lgmpxx','-lgmp'],check=True)
if __name__=='__main__':
    import sys
    prepare(sys.argv[1] if len(sys.argv)>1 else None)


