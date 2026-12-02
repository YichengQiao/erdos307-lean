"""Measure still-open prefixes beginning 2,5,7 using the same outward-rounded envelope."""
from prepare import base,src,subst
import subprocess,tarfile
code=(src/'tree.cpp').read_text()
code=subst(code,[('third=std::stoi(argv[1]);','third=7; int fourth=std::stoi(argv[1]);'),('pos={0,3};visit(14,9,weight[0]+weight[3],down[0]+down[3]);','I D=1,N=0;U Wp=0,Lp=0;for(int q:{2,5,7,fourth}){int j=std::lower_bound(p.begin(),p.end(),q)-p.begin();pos.push_back(j);N=N*q+D;D*=q;Wp+=weight[j];Lp+=down[j];}visit(D,N,Wp,Lp);')])
p=base/'tree-third7-wave4.cpp';p.write_text(code);exe=p.with_suffix('')
subprocess.run(['g++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
for f in (19,):
    output=subprocess.check_output([str(exe),str(f)]).decode().strip()
    print('fourth',f,output,flush=True)

