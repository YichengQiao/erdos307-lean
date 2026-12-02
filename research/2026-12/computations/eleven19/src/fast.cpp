#include "fast_six.cpp"
#include <sstream>

struct PrimeWeight {
    unsigned p;
    U ceilReciprocal, reciprocal, limit;
    bool divides(U n) const {return p==2 ? !(n&1) : n*reciprocal<=limit;}
};
int main(int argc,char** argv){
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);if(!in||!out)return 3;
    std::vector<PrimeWeight> all;
    for(unsigned p=2;p<=3000;++p){
        bool ok=true;for(unsigned k=2;k*k<=p;++k)if(p%k==0){ok=false;break;}
        if(!ok)continue;
        U r=p;
        if(p%2)for(int j=0;j<6;j++)r*=2-U(p)*r;
        if(p%2&&r*p!=1)return 4;
        all.push_back({p,(unit+p-1)/p,r,UINT64_MAX/p});
    }
    Z prim=1;for(int i=0;i<49;++i)prim*=all[i].p;
    std::array<unsigned short,10> core{};int id=0,hi;
    constexpr U lastBound=1700384808;
    while(in>>core[0]){
        for(int i=1;i<9;++i)if(!(in>>core[i])||core[i]<=core[i-1])return 5;
        if(!(in>>hi)||hi>3000||hi<0)return 6;
        U a=0,d=1;
        for(int i=0;i<9;i++){
            I n=I(a)*core[i]+d,s=I(d)*core[i];
            if(n>UINT64_MAX||s>UINT64_MAX)return 7;
            a=n;d=s;
        }
        if(I(d)*hi>UINT64_MAX||I(a)*hi+d>UINT64_MAX)return 8;
        if(Z(d)*hi*d*hi*unit>=Z(a)*core[8]*prim)return 9;
        std::array<PrimeWeight const*,118> avail{};
        int used=0;
        U maxMass=(unit+lastBound-1)/lastBound;
        for(int q:core){if(q){}}
        for(int j=0;j<9;j++)maxMass+=(unit+core[j]-1)/core[j];
        for(const auto &p:all)if(!p.divides(d)){
            avail[used]=&p;
            if(used<52)maxMass+=p.ceilReciprocal;
            if(++used==int(avail.size()))break;
        }
        if(used!=int(avail.size()))return 10;
        int should=0;
        while(should<52 && maxMass-unit/avail[should]->p<2*unit)++should;
        int candidate=0,mandatory=0,mass=0,first=0,alt=0,pending=0;
        for(const auto &xp:all){
            const U x=xp.p;if(x<=core[8])continue;if(x>U(hi))break;
            ++candidate;
            U s=d*x,n=a*x+d;
            int l=0,i=0;U cur=0,target=I(s)*unit/n-1;
            bool absent=false;
            for(;l<K && i<used;++i){
                const auto& t=*avail[i];
                if(t.p==x)continue;
                if(t.divides(n)){if(i<should){absent=true;break;}continue;}
                cached_pp[l]=t.p;
                cur+=t.ceilReciprocal;
                cached_h[++l]=cur;
            }
            if(absent){++mandatory;continue;}
            if(l!=K)return 11;
            if(cur<target){++mass;continue;}
            for(;l<lim && i<used;++i){
                const auto& t=*avail[i];
                if(t.p==x||t.divides(n))continue;
                cached_pp[l]=t.p;cur+=t.ceilReciprocal;cached_h[++l]=cur;
            }
            if(l!=lim)return 12;
            core[9]=x;
            auto initial=solve(core.data(),47);
            if(initial.last>=29)return 13;
            if(!initial.bad){++first;continue;}
            bool closed=false;
            for(int e:{48,49,46,50,45,44,43,42}){
                auto b=solve(core.data(),e);
                if(b.last>=29)return 13;
                if(!b.bad){closed=true;break;}
            }
            if(closed){++alt;continue;}
            ++pending;for(auto q:core)out<<q<<' ';out<<initial.bad<<'\n';
        }
        std::cout<<id++<<' '<<candidate<<' '<<mandatory<<' '<<mass<<' '<<first<<' '<<alt<<' '<<pending<<'\n';
    }
    return 0;
}

