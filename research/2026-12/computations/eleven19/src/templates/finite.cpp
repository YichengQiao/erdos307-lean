// Each text row fixes the ten smallest primes and a proven upper bound for the eleventh.
#define E307_RIGHT_COUNT 49
#define main legacy_driver
#include "../../../anchors/sixfixed.cpp"
#undef main
#include <limits>
#include <sstream>

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    std::ifstream file(argv[1]);
    std::ofstream pending(argv[2]);
    if(!file||!pending) return 3;
    for(int x=2;x<=3000;++x){
        bool prime=true;
        for(int j=2;j*j<=x;++j)if(x%j==0){prime=false;break;}
        if(prime)primes.push_back(x);
    }
    Z prim=1;for(int j=0;j<48;j++)prim*=primes[j];
    std::array<unsigned short,11> c{};
    int cap,id=0;
    while(file>>c[0]){
        for(int j=1;j<10;j++)if(!(file>>c[j])||c[j]<=c[j-1])return 4;
        if(!(file>>cap)||cap>3000)return 5;
        U s=1,a=0;
        for(int j=0;j<10;j++){
            I ns=I(s)*c[j],na=I(a)*c[j]+s;
            if(ns>=(I(1)<<60)||na>=(I(1)<<60))return 6;
            a=U(na);s=U(ns);
        }
        if(I(s)*3000>=(I(1)<<60)||I(a)*3000+s>=(I(1)<<60))return 6;
        int candidates=0,massclosed=0,single=0,alternative=0,open=0;
        for(int x:primes){
            if(x<=c[9])continue;
            if(x>cap)break;
            c[10]=x;
            U d=s*x,n=a*x+s;
            if(n<d/3 || Z(d)*d>=Z(n)*prim || Z(d)*d*unit>=Z(n)*prim)return 7;
            U target=I(d)*unit/n-1,v=0;int count=0;
            for(int p:primes)if(d%p&&n%p){
                v+=(unit+p-1)/p;if(++count==49)break;
            }
            if(count!=49)return 8;
            ++candidates;
            if(v<target){++massclosed;continue;}
            auto first=solve(c.data(),46);
            if(first.last>=30)return 9;
            if(!first.bad){++single;continue;}
            bool closed=false;
            for(int r:{47,48,45,49,44,43,42}){
                auto z=solve(c.data(),r);
                if(z.last>=30)return 9;
                if(!z.bad){closed=true;break;}
            }
            if(closed){++alternative;continue;}
            ++open;
            for(int p:c)pending<<p<<' ';
            pending<<first.bad<<'\n';
        }
        std::cout<<id++<<' '<<candidates<<' '<<massclosed<<' '<<single<<' '<<alternative<<' '<<open<<'\n';
        if(id%1000==0){std::cout.flush();pending.flush();}
    }
    return 0;
}
