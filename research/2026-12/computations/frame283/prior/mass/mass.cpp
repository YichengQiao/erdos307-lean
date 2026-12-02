// Enumerate all core partitions whose reciprocal sum is in an input interval.
// Fix 2 on the first side. Membership masks refer to the original ascending list.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
#include <omp.h>

using I = std::int64_t;
using U = std::uint64_t;
constexpr I scale = I(1)<<60;
struct Entry { I mass; U mask; };
struct Node { I mass; U mask; int next; };
struct Range { I low, high; };
struct Counts { U mass=0, positive=0, large=0, integral=0; };

std::vector<Entry> sums(const std::vector<int>& primes,int group) {
    std::vector<Entry> out{{0,0}};
    for (unsigned i=group+1;i<primes.size();i+=4) {
        size_t n=out.size();
        out.reserve(2*n);
        for (size_t j=0;j<n;j++)
            out.push_back({out[j].mass+scale/primes[i],out[j].mask|(U(1)<<i)});
    }
    std::sort(out.begin(),out.end(),[](Entry a,Entry b){return a.mass<b.mass;});
    return out;
}

// For each first entry in increasing order the two bounds in the second array
// move monotonically left. This visits every labeled pair, including ties.
template<class F> void between(const std::vector<Entry>& left,const std::vector<Entry>& right,
                               I low,I high,F emit) {
    if (low>high || high<0 || low>left.back().mass+right.back().mass) return;
    size_t from=right.size(),to=right.size();
    for (Entry x:left) {
        if (x.mass>high) break;
        while (from && x.mass+right[from-1].mass>=low) --from;
        while (to && x.mass+right[to-1].mass>high) --to;
        for (size_t j=from;j<to;j++)
            emit(x.mass+right[j].mass,x.mask|right[j].mask);
    }
}

void check_frame(const std::vector<int>& primes,U mask,const mpz_class& threshold,
                 bool single,Counts& counts,std::vector<U>& integral) {
    mpz_class a=1,b=1,A=0,B=0;
    for (size_t i=0;i<primes.size();i++) {
        int p=primes[i];
        if ((mask>>i)&1) { A=A*p+a; a*=p; }
        else { B=B*p+b; b*=p; }
    }
    mpz_class delta=a*b-A*B;
    if (delta<=0) return;
    ++counts.positive;
    if (single) {
        // If the only new prime lies on side a, B=a*v and A*v+a=b.
        // Equivalently delta=a^2 and a divides B. Exchange sides as needed.
        if (a*B<threshold*delta && b*A<threshold*delta) return;
        ++counts.large;
        bool left=delta==a*a && B>=a*threshold && mpz_divisible_p(B.get_mpz_t(),a.get_mpz_t());
        bool right=delta==b*b && A>=b*threshold && mpz_divisible_p(A.get_mpz_t(),b.get_mpz_t());
        if (left || right) {++counts.integral;integral.push_back(mask);}
        return;
    }
    mpz_class u_num=b*b+a*B, v_num=a*a+b*A;
    if (u_num<threshold*delta || v_num<threshold*delta) return;
    ++counts.large;
    if (mpz_divisible_p(u_num.get_mpz_t(),delta.get_mpz_t()) &&
        mpz_divisible_p(v_num.get_mpz_t(),delta.get_mpz_t())) {
        ++counts.integral;
        integral.push_back(mask);
    }
}

int main(int argc,char** argv) {
    if (argc!=8 && (argc!=9 || std::string(argv[8])!="single")) {
        std::cerr<<"usage: mass CORE WINDOWS MINIMUM BAND_SHIFT BUCKET_SHIFT COUNTS HITS [single]\n";
        return 2;
    }
    std::ifstream core_input(argv[1]),window_input(argv[2]);
    std::vector<int> primes; int p;
    while (core_input>>p) primes.push_back(p);
    if (primes.size()<2 || primes.size()>60 || primes.front()!=2 ||
        !std::is_sorted(primes.begin(),primes.end()) ||
        std::adjacent_find(primes.begin(),primes.end())!=primes.end())
        throw std::runtime_error("invalid core");
    for (int n:primes) for (int i=2;i<=n/i;i++)
        if (n%i==0) throw std::runtime_error("nonprime core input");
    std::vector<Range> windows; Range w;
    while (window_input>>w.low>>w.high) {
        if (w.low>w.high || (!windows.empty() && w.low<=windows.back().high+scale/2))
            throw std::runtime_error("unordered or overlapping full-side mass windows");
        windows.push_back({w.low-scale/2,w.high-scale/2});
    }
    if (windows.empty()) throw std::runtime_error("no windows");
    mpz_class threshold(argv[3]);
    int band_bits=std::stoi(argv[4]),bucket_bits=std::stoi(argv[5]);
    if (threshold<0 || band_bits>60 || bucket_bits<0 || band_bits<bucket_bits ||
        band_bits-bucket_bits>22) throw std::runtime_error("invalid parameters");
    const I band=I(1)<<band_bits;
    const size_t buckets=size_t(1)<<(band_bits-bucket_bits);
    auto a=sums(primes,0),b=sums(primes,1),c=sums(primes,2),d=sums(primes,3);
    I max_left=a.back().mass+b.back().mass, max_right=c.back().mass+d.back().mass;
    I left_start=std::max<I>(0,windows.front().low-max_right);
    I left_end=std::min<I>(max_left,windows.back().high);
    if (left_start>left_end) throw std::runtime_error("empty left interval");
    I first_band=left_start>>band_bits, last_band=left_end>>band_bits;
    std::vector<Counts> stats(last_band-first_band+1);
    std::vector<std::vector<U>> accepted(stats.size());
    const bool dump_mass = threshold==0; // Small-instance cross-check of membership masks.
    #pragma omp parallel
    {
        std::vector<int> heads(buckets,-1);
        std::vector<Node> entries;
        #pragma omp for schedule(dynamic,4)
        for (I s=first_band;s<=last_band;s++) {
            I low=s*band, high=low+band-1;
            auto index=size_t(s-first_band);
            auto& count=stats[index];
            auto& hit=accepted[index];
            std::fill(heads.begin(),heads.end(),-1);
            entries.clear();
            between(a,b,low,high,[&](I mass,U mask) {
                size_t k=size_t((mass-low)>>bucket_bits);
                entries.push_back({mass,mask,heads[k]});
                heads[k]=int(entries.size()-1);
            });
            if (entries.empty()) continue;
            for (Range window:windows) {
                between(c,d,window.low-high,window.high-low,[&](I mass,U mask) {
                    I min=std::max(low,window.low-mass), max=std::min(high,window.high-mass);
                    size_t from=size_t((min-low)>>bucket_bits),to=size_t((max-low)>>bucket_bits);
                    for (size_t k=from;k<=to;k++) {
                        for (int n=heads[k];n>=0;n=entries[n].next) {
                            const Node& e=entries[n];
                            if (e.mass<min || e.mass>max) continue;
                            ++count.mass;
                            U full=U(1)|mask|e.mask;
                            if (dump_mass) hit.push_back(full);
                            else check_frame(primes,full,threshold,argc==9,count,hit);
                        }
                    }
                });
            }
        }
    }
    std::ofstream out(argv[6]),hits(argv[7]);
    if (!out || !hits) throw std::runtime_error("cannot open outputs");
    out<<"band\tmass\tpositive\tlarge\tintegral\n";
    hits<<"mask\n";
    Counts total;
    for (size_t i=0;i<stats.size();i++) {
        const auto& x=stats[i];
        out<<i+first_band<<'\t'<<x.mass<<'\t'<<x.positive<<'\t'<<x.large<<'\t'<<x.integral<<'\n';
        for (U m:accepted[i]) hits<<m<<'\n';
        total.mass+=x.mass; total.positive+=x.positive; total.large+=x.large; total.integral+=x.integral;
    }
    std::cout<<"bands "<<stats.size()<<" mass "<<total.mass<<" positive "<<total.positive
             <<" large "<<total.large<<" integral "<<total.integral<<"\n";
}
