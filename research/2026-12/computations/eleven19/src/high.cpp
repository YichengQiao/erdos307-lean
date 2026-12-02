#include <gmpxx.h>
#define E307_LARGE_RIGHT 50
#define main archived_seven_main
#include "archive_seven.cpp"
#undef main
using Big=mpz_class;
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream input(argv[1]);std::ofstream unresolved(argv[2]);
    if(!input||!unresolved)return 3;
    for(int i=2;i<=1079;i++){bool ok=true;for(int k=2;k*k<=i;++k)if(i%k==0){ok=false;break;}if(ok)primes.push_back(i);}
    const auto all=primes;
    Big bd=1;for(int i=0;i<61;++i)bd*=all[i];
    std::vector<Big> bw;for(int i=0;i<61;++i)bw.push_back(bd/all[i]);
    Big sum58=0;for(int i=0;i<58;++i)sum58+=bw[i];
    constexpr long Z=1700384808;
    const Big scale=Big(3001)*Z;
    Big denom=(2*bd-sum58)*scale-bd*(3001+Z);
    if(denom<=0 || bd*scale/denom!=1079) return 4;
    int id=0;std::array<int,9> S;
    std::vector<int> prev,allow;Big m49,m51;
    while(input>>S[0]){
        for(int i=1;i<9;i++)if(!(input>>S[i])||S[i]<=S[i-1])return 5;
        L d=1,n=0;for(int q:S){if(I(d)*q>INT64_MAX||I(n)*q+d>INT64_MAX)return 6;n=n*q+d;d*=q;}
        if(I(3001)*d>INT64_MAX||I(3001)*n+2*d>INT64_MAX)return 7;
        std::vector<int> key;for(int p:S)if(p<=all[60])key.push_back(p);
        if(key!=prev){
            prev=key;allow.clear();m49=0;m51=0;
            for(int i=0;i<61&&allow.size()<51;++i){
                if(std::binary_search(key.begin(),key.end(),all[i]))continue;
                allow.push_back(i);m51+=bw[i];if(allow.size()==49)m49=m51;
            }
            if(allow.size()!=51)return 8;
        }
        Big tn=Big(d)*scale,td=Big(n)*scale+Big(d)*(3001+Z);
        Big nom=tn*bd;
        Big gap=nom-m49*td;
        int cap=1079;
        if(gap>0){Big vmax=bd*td/gap;if(vmax<cap)cap=vmax.get_si();}
        int f=0;while(f<49&&(m51-bw[allow[f]])*td<nom)++f;
        int count=std::upper_bound(all.begin(),all.end(),cap)-all.begin();
        int idx=count-(std::upper_bound(S.begin(),S.end(),cap)-S.begin());
        L prefixes=0,coarse=0,hits=0;
        if(idx>=50){
            primes.assign(all.begin(),all.begin()+count);
            Checker ck(S);
            Big threshold=tn*unit/td-50;ck.threshold=threshold.get_si();
            if(ck.prime.size()!=size_t(idx))return 9;
            L residue=0;
            for(int i=0;i<f;++i){ck.chosen.push_back(ck.prime[i]);residue=(residue+ck.inv[i])%ck.modulo;}
            ck.visit(f,K-f,ck.h[f],residue);
            prefixes=ck.prefixes;coarse=ck.coarse;hits=ck.hits;
        }
        std::cout<<id++<<' '<<idx<<' '<<prefixes<<' '<<coarse<<' '<<hits<<'\n';
        if(hits){for(int p:S)unresolved<<p<<' ';unresolved<<cap<<' '<<hits<<'\n';}
    }
}

