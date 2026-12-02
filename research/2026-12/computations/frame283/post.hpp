using Word=std::uint64_t;
Word invodd(Word a){Word r=1;for(int k=0;k<6;k++)r*=2-a*r;return r;}
struct G {Word g,h,s;};
std::array<std::array<G,256>,8> block;
Word totalG=1,totalS=0,lowerW=0,upperW=FRAME_SHELL_UPPER;
void initpost(const std::vector<int>& ps,Word l){
    if(ps[0]!=2||ps.size()!=59)throw std::runtime_error("core");
    lowerW=l;for(size_t i=1;i<ps.size();++i){totalG*=ps[i];totalS+=invodd(ps[i]);}
    for(int i=0;i<8;i++)for(int m=0;m<256;m++){
        G u={1,1,0};for(int j=0;j<8&&size_t(1+8*i+j)<ps.size();j++)if((m>>j)&1){
            Word p=ps[1+8*i+j],v=invodd(p);u.g*=p*p;u.h*=v*v;u.s+=v;
        }
        block[i][m]=u;
    }
}
int testpost(Word mask){
    Word g=invodd(totalG),h=totalG,x=0,sub=mask>>1;
    for(const auto& t:block){const auto& r=t[sub&255];sub>>=8;g*=r.g;h*=r.h;x+=r.s;}
    Word y=totalS-x,au=1+2*x,d=2-au*y;
    if(!(d&1))return 0;
    Word k=invodd(d),u=(h+2*y)*k,v=(4*g+au)*k;
    if((u&7)!=(v&7)||(u&3)!=3)return 0;
    if((lowerW<=u&&u<upperW)||(lowerW<=v&&v<upperW)){
        #pragma omp critical(independent_words)
        std::cerr<<"word_mask "<<mask<<' '<<u<<' '<<v<<'\n';return 2;
    }
    return 1;
}

