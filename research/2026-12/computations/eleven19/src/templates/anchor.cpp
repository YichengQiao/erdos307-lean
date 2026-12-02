// Conditional one-pair certificates on the 1,057 surviving t=4 layers.
#define E307_RIGHT_COUNT 49
#define main base_batch_main
#include "../../../anchors/sixfixed.cpp"
#undef main
#include <string>
struct Counts{U raw=0,pass=0,bad=0;int margin=100000;};
Counts check8(const std::array<int,11>& left,int t){
    U a=0,s=1;for(int p:left){a=a*p+s;s*=p;}
    U goal=I(s)*unit/a-1;
    std::vector<int> allowed;std::vector<U>w,h{0};
    for(int p:primes)if(s%p && a%p){allowed.push_back(p);w.push_back((unit+p-1)/p);h.push_back(h.back()+w.back());}
    constexpr int n=46;
    int d=t-1,m=K-n+t;
    if(t<1)throw std::runtime_error("one-pair filter needs an omission");
    int forced=0;while(forced<n&&h[K+1]-w[forced]<goal)++forced;
    U mlim=I(m)*unit/(goal-h[n-t]);
    if(h[n-t]>=goal || mlim>=U(allowed.back()) || forced+d>=n)throw std::runtime_error("anchors bound");
    Z base=1,num=0,dmin=1;
    for(int i=0;i<n;i++){num=num*allowed[i]+base;base*=allowed[i];}
    for(int i=forced;i<forced+d;i++)dmin*=allowed[i];
    Counts v;
    for(int i=forced+d;i<n;i++){
        Z dk=1;for(int ix=i-d;ix<i;ix++)dk*=allowed[ix];
        U retained=h[n]-w[i]-(h[i]-h[i-d]);
        Z D0=base/allowed[i],N0=(num-D0)/allowed[i];
        for(int j=n;U(allowed[j])<=mlim;j++){
            ++v.raw;U init=retained+w[j];
            if(j+m>=int(h.size()))throw std::runtime_error("prime table too short");
            if(init+h[j+m]-h[j+1]<goal)continue;
            ++v.pass;
            Z b=D0*allowed[j],nn=N0*allowed[j]+D0, upper=1;
            int un=0;
            for(int rank=1;rank<m;rank++){
                U mx=init+h[j+rank]-h[j+1];
                if(mx>=goal)++un;
                else {U bound=I(m-rank)*unit/(goal-mx);upper*=bound;}
            }
            Z den=a*b,nl=s*b-a*nn;
            for(int z=un;z>0;z--){auto g=gap(nl,den,dk*upper);upper*=((z+1)*g.den)/g.num;}
            Z rr,raw=-Z(s)*s*inv(a*nn,b);
            mpz_fdiv_r(rr.get_mpz_t(),raw.get_mpz_t(),b.get_mpz_t());
            auto g=gap(rr,b,dk*dk);
            Z lo=b*dmin*g.num,hi=upper*g.den;
            int delta=mpz_sizeinbase(lo.get_mpz_t(),2)-mpz_sizeinbase(hi.get_mpz_t(),2);
            v.margin=std::min(v.margin,delta);
            if(lo<=hi){++v.bad;}
        }
    }
    return v;
}

int main(int argc,char**argv){
    if(argc!=3)return 2;
    for(int q=2;q<=20000;++q){
        bool prime=true;
        for(int i=2;i*i<=q;++i)if(q%i==0){prime=false;break;}
        if(prime)primes.push_back(q);
    }
    std::ifstream in(argv[1]);
    std::ofstream open(argv[2]);
    std::array<int,11> s{};
    int mask,id=0;
    while(in>>s[0]){
        for(int i=1;i<11;++i)if(!(in>>s[i]))return 3;
        if(!(in>>mask)||mask!=16)return 4;
        auto result=check8(s,4);
        std::cout<<id++<<' '<<result.raw<<' '<<result.pass<<' '<<result.bad<<' '<<result.margin<<'\n';
        if(result.bad){for(auto p:s)open<<p<<' ';open<<result.bad<<'\n';}
    }
}
