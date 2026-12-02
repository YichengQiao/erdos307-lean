// Independent last-coordinate check using sum n/q == d mod d^2 and floor weights.
#include <vector>
#include <unordered_map>
#include <array>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <stdexcept>
using L=int64_t;
using I=__int128_t;
constexpr L unit=L(1)<<41;
#ifndef E307_LARGE_RIGHT
#define E307_LARGE_RIGHT 54
#endif
constexpr int K=E307_LARGE_RIGHT, coreSize=59-K;
static std::vector<int> primes;
static L mod(I v,L m){L r=v%m;return r<0?r+m:r;}
L inverse(L a,L b) {
    L m=b;I u=1,v=0;
    while(b){L k=a/b,r=a%b;a=b;b=r;I tmp=u-I(k)*v;u=v;v=tmp;}
    if(a!=1)throw std::runtime_error("bad unit");return mod(u,m);
}
struct Checker {
    std::vector<int> prime;
    std::vector<L> inv,h;
    std::unordered_map<L,int> index;
    std::array<int,coreSize> base;std::vector<int> chosen;
    L d=1,n=0,modulo,threshold,prefixes=0,hits=0,coarse=0;
    explicit Checker(std::array<int,coreSize> core):base(core){
        for(int a:core)d*=a;
        for(int a:core)n+=d/a;
        L g=1;for(int a:core)if(g<=1000000000L/a)g*=a;
        modulo=g*g;threshold=I(3001*d)*unit/(3001*n+2*d)-K;
        h.push_back(0);
        for(int q:primes)if(d%q!=0){
            prime.push_back(q);h.push_back(h.back()+unit/q);
            L value=mod(I(n)*inverse(q,modulo),modulo);
            if(index.count(value))throw std::runtime_error("nonunique last entry");
            index[value]=prime.size()-1;inv.push_back(value);
        }
    }
    void visit(int start,int left,L score,L residue){
        if(left==1){
            ++prefixes;
            auto it=index.find(mod(d-residue,modulo));
            if(it!=index.end()&&it->second>=start &&score+unit/prime[it->second]>=threshold){
                ++coarse;int last=prime[it->second];bool ok=true;
                for(int p:base){
                    L m=L(p)*p,z=mod(I(n)*inverse(last,m),m);
                    for(int q:chosen)z=(z+mod(I(n)*inverse(q,m),m))%m;
                    if(z!=d%m){ok=false;break;}
                }
                if(ok)++hits;
            }
            return;
        }
        for(int i=start;i+left<=int(prime.size());i++){
            if(score+h[i+left]-h[i]<threshold)break;
            L next=residue+inv[i];if(next>=modulo)next-=modulo;
            chosen.push_back(prime[i]);visit(i+1,left-1,score+unit/prime[i],next);chosen.pop_back();
        }
    }
    void run(){
        int f=0;L residue=0;
        while(f<K-1&&h[K+1]-unit/prime[f]<threshold){
            residue=(residue+inv[f])%modulo;chosen.push_back(prime[f]);++f;
        }
        visit(f,K-f,h[f],residue);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    for(int x=2;x<=1684;x++){
        bool ok=true;for(int i=2;i*i<=x;++i)if(x%i==0){ok=false;break;}
        if(ok)primes.push_back(x);
    }
    std::ifstream in(argv[1]);std::array<int,coreSize> c;int total=0;L prefixes=0,hits=0;
    while(in>>c[0]){
        for(int i=1;i<coreSize;i++)if(!(in>>c[i]))return 3;
        Checker ck(c);ck.run();++total;prefixes+=ck.prefixes;hits+=ck.hits;
        if(ck.hits){std::cout<<"core";for(int x:c)std::cout<<" "<<x;std::cout<<" survivors "<<ck.hits<<"\n";}
    }
    std::cout<<"cores "<<total<<" possible next-to-last prefixes "<<prefixes<<" full "<<K<<"-prime congruence hits "<<hits<<"\n";
    return hits?1:0;
}
