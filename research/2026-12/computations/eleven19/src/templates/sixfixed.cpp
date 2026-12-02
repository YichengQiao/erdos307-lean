// All ranks in the fixed 6+1 versus 54 branch at any height.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Z=mpz_class;using U=uint64_t;using I=__uint128_t;
#ifndef E307_RIGHT_COUNT
#define E307_RIGHT_COUNT 54
#endif
constexpr int K=E307_RIGHT_COUNT,coreSize=60-K,lim=2*K+1;
constexpr U unit=U(1)<<48;
std::vector<unsigned> primes;
struct Gap{ Z num,den; };
Z inv(const Z& a,const Z& b){
    Z i;if(!mpz_invert(i.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()))throw std::runtime_error("inverse");return i;
}
Gap gap(const Z& n,const Z& d,const Z& H){
    // Inputs reduced, d>0. Return strict positive one-sided gap as an (unreduced) fraction.
    if(H==1){Z z;mpz_fdiv_r(z.get_mpz_t(),n.get_mpz_t(),d.get_mpz_t());return {z==0?d:z,d};}
    if(d<=H){Z h;if(d==1)h=H;else {Z x=inv(n,d);h=H-(H-x)%d;}return {1,d*h};}
    Z q,r,u=n,v=d, h0=0,k0=1,h1=1,k1=0,hh,kk;
    for(;;){
        mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t());
        kk=k0+q*k1;if(kk>H)break;
        hh=h0+q*h1;swap(h0,h1);swap(h1,hh);swap(k0,k1);swap(k1,kk);
        swap(u,v);swap(v,r);
    }
    Z a=(H-k0)/k1;
    hh=h0+a*h1;kk=k0+a*k1;
    if(hh*d>=n*kk){hh=h1;kk=k1;}
    return {n*kk-hh*d,d*kk};
}
struct Result {int last=-1,bad=0,maxunknown=0;long minMargin=100000;};
Result solve(const unsigned short* core,int reference){
    U s=1,a=0;
    for(int i=0;i<coreSize;i++){a=a*core[i]+s;s*=core[i];}
    U target=I(s)*unit/a-1;
    U prefix[lim+1]{};int pp[lim],sz=0;
    for(int p:primes)if(s%p && a%p){
        pp[sz]=p;prefix[sz+1]=prefix[sz]+(unit+p-1)/p;if(++sz==lim)break;
    }
    if(sz!=lim)throw std::runtime_error("prime list short");
    int f=0;
    while(f<reference && prefix[K+1]-(prefix[f+1]-prefix[f])<target)++f;
    Z B=1,N=0;for(int i=0;i<reference;i++){N=N*pp[i]+B;B*=pp[i];}
    Z den=a*B,num=s*B-a*N,rr; // coprime: mod a and mod B are both units.
    Z sq=Z(s)*s,raw=-sq*inv(a*N,B);
    mpz_fdiv_r(rr.get_mpz_t(),raw.get_mpz_t(),B.get_mpz_t());
    Z dlo=1,dhi=1;Result out;
    for(int t=0;t<=reference-f;t++){
        if(t){dlo*=pp[f+t-1];dhi*=pp[reference-t];}
        int m=K-reference+t;
        if(prefix[reference-t]+prefix[reference+m]-prefix[reference]<target)break;
        out.last=t;
        Z upper=1;int unknown=0;
        for(int j=1;j<=m;j++){
            U mass=prefix[reference-t]+prefix[reference+j-1]-prefix[reference];
            if(mass>=target)++unknown;
            else {
                U bound=I(m-j+1)*unit/(target-mass);
                if(!bound)throw std::runtime_error("zero rank");
                upper*=bound;
            }
        }
        out.maxunknown=std::max(unknown,out.maxunknown);
        for(int l=unknown;l>0;--l){
            Gap g=gap(num,den,dhi*upper);
            upper*=((l+1)*g.den)/g.num;
        }
        Gap g=gap(rr,B,dhi*dhi);
        Z left=B*dlo*g.num,right=upper*g.den;
        long margin=(long)mpz_sizeinbase(left.get_mpz_t(),2)-(long)mpz_sizeinbase(right.get_mpz_t(),2);
        out.minMargin=std::min(out.minMargin,margin);
        if(left<=right)out.bad|=1<<t;
    }
    if(out.last<0)throw std::runtime_error("core absent at the maximal-mass support");
    return out;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    for(int n=2;n<=1200;n++){bool ok=true;for(int j=2;j*j<=n;++j)if(n%j==0){ok=false;break;}if(ok)primes.push_back(n);}
    FILE* f=std::fopen(argv[1],"rb");if(!f)return 2;
    int start=std::stoi(argv[2]),end=std::stoi(argv[3]),reference=std::stoi(argv[4]);
    if(reference<42||reference>54)return 2;
    std::fseek(f,start*(2L*coreSize),SEEK_SET);
    for(int i=start;i<end;i++){
        unsigned short c[coreSize];if(std::fread(c,sizeof(c[0]),coreSize,f)!=coreSize)return 3;
        auto z=solve(c,reference);
        std::printf("%d %d %d %ld %d\n",i,z.last,z.bad,z.minMargin,z.maxunknown);
        if(i%10000==0)std::fflush(stdout);
    }
    return 0;
}
