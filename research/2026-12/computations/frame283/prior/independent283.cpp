// Independent residue-pair join. Membership bits encode the opposite side S.
// The two coordinate rings never use a Chinese-remainder representation.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>

using U32 = std::uint32_t;
using U64 = std::uint64_t;
struct Residue { U32 x, y; };
struct Member { U32 tag, mask; };

U32 powmod(U32 a, U32 e, U32 m) {
    U64 x=a, result=1;
    while(e) {
        if(e&1) result=result*x%m;
        e>>=1;
        x=x*x%m;
    }
    return result;
}
U32 plusmod(U32 a,U32 b,U32 m) {
    U32 z=a+b;
    return z>=m ? z-m : z;
}
U32 minusmod(U32 a,U32 b,U32 m) {
    return a>=b ? a-b : a+m-b;
}
struct Domain {
    std::vector<U32> primes;
    std::vector<std::vector<U32>> inverse;
    // At an emitted mask these 8 tables get the entire opposite-side mass directly.
    std::vector<std::array<std::array<U32,256>,8>> byteSum;
    explicit Domain(std::vector<U32> p):primes(std::move(p)),inverse(primes.size()),byteSum(primes.size()) {
        if(primes.size()<2 || primes.size()>59 ||
            !std::is_sorted(primes.begin(),primes.end()) ||
            std::adjacent_find(primes.begin(),primes.end())!=primes.end())
            throw std::runtime_error("invalid support");
        // allHold adds at most one inverse below maxPrime^2 per support member.
        U32 maxPrime=primes.back();
        if(U64(maxPrime)*maxPrime > std::numeric_limits<U32>::max()/primes.size())
            throw std::runtime_error("support exceeds the residue accumulator");
        for(U32 p:primes) {
            if(p<2) throw std::runtime_error("nonprime");
            for(U32 d=2;d*d<=p;d++) if(p%d==0) throw std::runtime_error("nonprime");
        }
        for(unsigned i=0;i<primes.size();i++) {
            U32 p=primes[i], mod=p*p;
            inverse[i].resize(primes.size());
            for(unsigned j=0;j<primes.size();j++) if(i!=j) {
                inverse[i][j]=powmod(primes[j],p*(p-1)-1,mod);
                if(U64(inverse[i][j])*primes[j]%mod!=1) throw std::runtime_error("bad inverse");
            }
            for(unsigned b=0;b<8;b++) for(unsigned v=1;v<256;v++) {
                unsigned j=8*b+std::countr_zero(v);
                byteSum[i][b][v]=byteSum[i][b][v&(v-1)]+(j<primes.size()?inverse[i][j]:0);
            }
        }
    }
    bool allHold(U64 s) const {
        U64 pending=((U64(1)<<primes.size())-1)^s;
        while(pending) {
            unsigned i=std::countr_zero(pending);
            U32 value=0; U64 group=s;
            for(unsigned b=0;group;b++,group>>=8) value+=byteSum[i][b][group&255];
            if(value%(primes[i]*primes[i])!=primes[i]) return false;
            pending&=pending-1;
        }
        return true;
    }
};
struct Pieces {
    std::vector<Residue> low,high;
    unsigned half;
    U32 mx,my;
    std::vector<unsigned> positions;
    std::vector<U64> lowMask,highMask;
    Pieces(const Domain& d, unsigned i, unsigned j, bool odd)
        :mx(d.primes[i]*d.primes[i]),my(d.primes[j]*d.primes[j]) {
        for(unsigned h=odd;h<i;h+=2) positions.push_back(h);
        half=positions.size()/2;
        auto make=[&](unsigned start,unsigned count,std::vector<Residue>& vals,std::vector<U64>& masks) {
            vals.resize(U32(1)<<count); masks.resize(vals.size());
            for(U32 z=1;z<vals.size();z++) {
                unsigned p=positions[start+std::countr_zero(z)];
                auto prev=vals[z&(z-1)];
                vals[z]={plusmod(prev.x,d.inverse[i][p],mx),plusmod(prev.y,d.inverse[j][p],my)};
                masks[z]=masks[z&(z-1)]|(U64(1)<<p);
            }
        };
        make(0,half,low,lowMask);
        make(half,positions.size()-half,high,highMask);
    }
    U64 scatter(U32 m) const {return lowMask[m&(low.size()-1)]|highMask[m>>half];}
    template<class F> void each(U32 from,U32 to,bool invert,Residue target,F f) const {
        for(U32 hi=from;hi<to;hi++) {
            auto a=high[hi];
            for(U32 lo=0;lo<low.size();lo++) {
                U32 x=plusmod(a.x,low[lo].x,mx),y=plusmod(a.y,low[lo].y,my);
                if(invert) {x=minusmod(target.x,x,mx);y=minusmod(target.y,y,my);}
                f(U64(x)*my+y,(hi<<half)|lo);
            }
        }
    }
};
struct Groups {
    std::vector<U32> begin;
    std::vector<Member> data;
    Groups(const Pieces& p,bool invert,Residue goal,unsigned bits,unsigned threads) {
        U32 nb=1u<<bits, last=nb-1;
        U32 n=U32(1)<<p.positions.size();
        data.resize(n);
        std::vector<U32> counts(threads*nb,0);
        #pragma omp parallel for num_threads(threads) schedule(static)
        for(unsigned t=0;t<threads;t++) {
            U32 l=U64(t)*p.high.size()/threads,h=U64(t+1)*p.high.size()/threads;
            p.each(l,h,invert,goal,[&](U64 k,U32){++counts[t*nb+(k&last)];});
        }
        begin.resize(nb+1);
        for(U32 b=0;b<nb;b++) {
            U32 cursor=begin[b];
            for(unsigned t=0;t<threads;t++) {
                U32& cnt=counts[t*nb+b];
                auto original=cnt;cnt=cursor;cursor+=original;
            }
            begin[b+1]=cursor;
        }
        if(begin.back()!=n || ((U64(p.mx)*p.my-1)>>bits)>std::numeric_limits<U32>::max())
            throw std::runtime_error("bucket coverage or range");
        #pragma omp parallel for num_threads(threads) schedule(static)
        for(unsigned t=0;t<threads;t++) {
            U32 l=U64(t)*p.high.size()/threads,h=U64(t+1)*p.high.size()/threads;
            p.each(l,h,invert,goal,[&](U64 k,U32 mask) {
                data[counts[t*nb+(k&last)]++]={U32(k>>bits),mask};
            });
        }
    }
};
struct Result { U64 matched=0; std::vector<U64> masks; };

Result audit(const Domain& d,unsigned i,unsigned j,unsigned threads) {
    U32 p=d.primes[i],q=d.primes[j];
    U64 fixed=0;
    Residue needed{p,q};
    for(unsigned s=i+1;s<d.primes.size();s++) if(s!=j) {
        fixed|=U64(1)<<s;
        needed.x=minusmod(needed.x,d.inverse[i][s],p*p);
        needed.y=minusmod(needed.y,d.inverse[j][s],q*q);
    }
    // Odd positions, the smaller or tied list, are the lookup side.
    Pieces left(d,i,j,true),right(d,i,j,false);
    unsigned bits=std::min(10u,i/4);
    unsigned jobs=i<23 ? 1 : threads;
    Groups a(left,false,needed,bits,jobs), b(right,true,needed,bits,jobs);
    Result res;
    #pragma omp parallel for num_threads(jobs) schedule(dynamic,8)
    for(U32 g=0;g<a.begin.size()-1;g++) {
        U32 start=a.begin[g],size=a.begin[g+1]-start;
        if(size==0) continue;
        U32 capacity=std::bit_ceil(size+size);
        std::vector<U32> heads(capacity,0),next(size);
        auto slot=[capacity](U32 v){return (U64(v)*0x9e3779b185ebca87ULL)>>(64-std::countr_zero(capacity));};
        for(U32 h=0;h<size;h++) {
            U32& head=heads[slot(a.data[start+h].tag)]; next[h]=head;head=h+1;
        }
        U64 local=0;
        std::vector<U64> hits;
        for(U32 h=b.begin[g];h<b.begin[g+1];h++) {
            const auto r=b.data[h];
            for(U32 z=heads[slot(r.tag)];z;z=next[z-1]) {
                const auto l=a.data[start+z-1];
                if(l.tag!=r.tag) continue;
                ++local;
                U64 s=fixed|left.scatter(l.mask)|right.scatter(r.mask);
                if(d.allHold(s)) hits.push_back(((U64(1)<<d.primes.size())-1)^s);
            }
        }
        #pragma omp critical
        {res.matched+=local;res.masks.insert(res.masks.end(),hits.begin(),hits.end());}
    }
    std::sort(res.masks.begin(),res.masks.end());
    return res;
}
int main(int argc,char** argv) {
    if(argc!=6) {std::cerr<<"audit CORE START_I END_I THREADS RESULT_TSV\n";return 2;}
    std::ifstream src(argv[1]);std::vector<U32> ps;U32 p;
    while(src>>p) ps.push_back(p);
    Domain dom(ps);unsigned start=std::stoul(argv[2]),end=std::stoul(argv[3]), nt=std::stoul(argv[4]);
    if(start>=end || end>=ps.size() || nt<1 || nt>64) throw std::runtime_error("arguments");
    std::ofstream f(argv[5]); if(!f) throw std::runtime_error("output");
    f<<"i\tj\tp\tq\tcount\tmod_matches\tall_matches\tseconds\tR_masks\n";
    for(unsigned i=start;i<end;i++) for(unsigned j=i+1;j<ps.size();j++) {
        auto begin=std::chrono::steady_clock::now();
        auto result=audit(dom,i,j,nt);
        double secs=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
        f<<i<<'\t'<<j<<'\t'<<ps[i]<<'\t'<<ps[j]<<'\t'<<(U64(1)<<i)<<'\t'
         <<result.matched<<'\t'<<result.masks.size()<<'\t'<<secs<<'\t';
        for(auto mask:result.masks) f<<mask<<',';
        f<<'\n'; f.flush();
    }
}

