#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
using I=__int128_t;
constexpr U W=U(1)<<48;
constexpr U Z=1700384808;
constexpr int K=50;
std::vector<int> p, pos;
std::vector<U> weight,down,h{0},g{0};
int third;
struct Data {uint64_t stages[11]{};uint64_t high=0,ans=0,cases=0; int upper=0; I maxd=0,maxa=0;};
Data cnt;
std::ofstream plan,large;

void visit(I d,I a,U lm,U ll){
    int sz=pos.size(); if(sz>=3 && p[pos[2]]!=third)return;
    U removed=0,rm;
    int ri=K;
    for(auto j:pos)if(j<ri){removed+=weight[j];++ri;}
    rm=h[ri]-removed;
    int i=pos.back()+1;
    int nl=10-sz,nBefore=std::min(i-sz,K),rest=nl+K-nBefore;
    U before;
    if(nBefore<K)before=h[i]-lm;
    else before=rm;
    U hLeft=lm+(W+Z-1)/Z;
    U all=hLeft+before+h[i+rest]-h[i];
    U leftHigh=hLeft+h[i+nl]-h[i];
    U leftLow=ll+W/Z+g[i+rest]-g[i+rest-nl];
    if(2*leftLow>all){if(I(leftLow)*(all-leftLow)<I(W)*W)return;}
    else if(2*leftHigh<all){if(I(leftHigh)*(all-leftHigh)<I(W)*W)return;}
    else if(I(all)*all<4*I(W)*W)return;
    ++cnt.stages[sz];
    I gap=I(W)*W-I(hLeft)*rm;
    I cap=gap>0?I(nl)*rm*W/gap:I(3001);
    if(sz==9){
        int lim=std::min(I(3000),cap);
        if(plan){for(int z:pos)plan<<p[z]<<' ';plan<<lim<<'\n';}
        if(cap>3000){
            ++cnt.high;
            if(large){for(int z:pos)large<<p[z]<<' ';large<<'\n';}
        }
        cnt.cases+=std::max(0,int(std::upper_bound(p.begin(),p.end(),lim)-p.begin())-i);
        cnt.maxd=std::max(cnt.maxd,d);cnt.maxa=std::max(cnt.maxa,a);
        return;
    }
    int lim=std::min(I(3000),cap);
    for(int j=i;p[j]<=lim;j++){
        if(sz==2 && p[j]!=third)continue;
        pos.push_back(j);visit(d*p[j],a*p[j]+d,lm+weight[j],ll+down[j]);pos.pop_back();
    }
}

int main(int argc,char**argv){
    if(argc<2)return 2; third=std::stoi(argv[1]);
    if(argc==4){plan.open(argv[2]);large.open(argv[3]); if(!plan||!large)return 2;}
    for(int x=2;x<=12000;x++){
        bool pr=true;for(int y=2;y*y<=x;y++)if(x%y==0){pr=false;break;}
        if(pr){
            p.push_back(x);weight.push_back((W+x-1)/x);down.push_back(W/x);
            h.push_back(h.back()+weight.back());g.push_back(g.back()+down.back());
        }
    }
    pos={0,3};visit(14,9,weight[0]+weight[3],down[0]+down[3]);
    std::cout<<"third "<<third<<" surviving degrees";for(int i=2;i<=9;i++)std::cout<<' '<<cnt.stages[i];
    std::cout<<" finite root candidates "<<cnt.cases<<" two potentially large tails "<<cnt.high
             <<" maximum decimal nine-core D,N "<<(uint64_t)cnt.maxd<<' '<<(uint64_t)cnt.maxa<<'\n';
    if(cnt.maxd>UINT64_MAX || cnt.maxa>UINT64_MAX)return 5;
}

