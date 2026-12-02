// For squarefree odd G, G^2=1 mod 8. Represent both residue numerators modulo 2^64.
using Word=std::uint64_t;
struct Quad {Word a,A,b,B;};
std::array<std::array<Quad,1024>,6> blocks;
Word bit2=0,bit4=0,lower_word,upper_word=FRAME_SHELL_UPPER;
std::vector<unsigned> permitted;
unsigned residue(Word mask){
    return (std::popcount(mask)+2*std::popcount(mask&bit2)+4*std::popcount(mask&bit4))&7;
}
void setup_mod(const std::vector<int>& ps,Word l){
    lower_word=l;
    if(ps.size()!=59 || ps[0]!=2 || lower_word>=upper_word)throw std::runtime_error("shell inputs");
    int t=1,s=0;
    for(unsigned i=1;i<ps.size();i++){
        int p=ps[i];s=(s+p)&7;t=(t*p)&7;
        if(p&2)bit2|=Word(1)<<i;
        if(p&4)bit4|=Word(1)<<i;
    }
    for(int j=0;j<8;j++){
        bool ok=false;
        for(int e:{3,7}) if(((e*(1+2*j)+2-t*e)&7)==0 && ((t*(s-j)*e+t-2*e)&7)==0)ok=true;
        if(ok)permitted.push_back(j);
    }
    for(int i=0;i<6;i++)for(int m=0;m<1024;m++){
        Quad z={1,0,1,0};
        for(int b=0;b<10 && unsigned(1+10*i+b)<ps.size();b++){
            Word p=ps[1+10*i+b];
            if(m>>b&1){z.A=z.A*p+z.a;z.a*=p;}
            else {z.B=z.B*p+z.b;z.b*=p;}
        }
        blocks[i][m]=z;
    }
    std::cerr<<"permitted subset odd-prime sums mod 8:";
    for(auto u:permitted)std::cerr<<" "<<u;
    std::cerr<<" shell "<<lower_word<<".."<<upper_word<<" (right open)\n";
}
bool word_possible(Word mask){
    Word a=2,A=1,b=1,B=0,v=mask>>1;
    for(const auto& row:blocks){
        const auto& g=row[v&1023];v>>=10;
        A=A*g.a+a*g.A;a*=g.a;
        B=B*g.b+b*g.B;b*=g.b;
    }
    Word e=a*b-A*B;
    if(!(e&1))throw std::runtime_error("residue filter accepted an even determinant");
    Word inv=e;for(int i=0;i<5;i++)inv*=2-e*inv;
    Word u=(b*b+a*B)*inv,w=(a*a+b*A)*inv;
    if((u&7)!=(w&7)||((u&3)!=3))throw std::runtime_error("mod 8 disagreement");
    bool ok=(lower_word<=u&&u<upper_word)||(lower_word<=w&&w<upper_word);
    if(ok){
        #pragma omp critical(frame_modular_samples)
        std::cerr<<"word_mask "<<mask<<' '<<u<<' '<<w<<'\n';
    }
    return ok;
}

