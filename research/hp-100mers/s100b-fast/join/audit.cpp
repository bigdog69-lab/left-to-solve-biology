// Optional orientation audit for the width-ten graph.
// Run without arguments in a directory containing dag0-22-10.
#include <bits/stdc++.h>
#include "canon.hh"
using namespace joinhp;
using namespace std;
ll cnt,pas,sas,gps,c1,c2,xtie;
int maxn;
Canon C;
void cb(int v,Half*p,int pn,Half*s,int sn){
    cnt+=ll(pn)*sn;pas+=pn;sas+=sn;gps++;
    for(int j=0;j<pn;j++)maxn=max(maxn,p[j].n);
    for(int j=0;j<sn;j++)maxn=max(maxn,s[j].n);
    C.init(s,sn);
    for(int j=0;j<pn;j++){
        const Half& h=p[j];Top a(h);
        if(a.m<0)continue;
        for(int k=0;k<C.bl;k++){
            auto& b=C.blocks[k];
            u32 q=b.test(a);
            if(k==C.bl-1&&(sn&31))q&=(1u<<(sn&31))-1;
            if(!q)continue;
            c1+=__builtin_popcount(q);
            V shift=_mm512_min_epu16(vv(a.w),_mm512_load_si512(b.pad[a.f]));
            V same=_mm512_load_si512(b.bottom[a.f]),opp=_mm512_load_si512(b.bottom[a.f^1]);
            u32 tie=_mm512_cmpeq_epu16_mask(vv(a.t),same)|_mm512_cmpeq_epu16_mask(vv(a.t),_mm512_srlv_epi16(opp,shift))|_mm512_cmpeq_epu16_mask(vv(a.t),_mm512_srlv_epi16(vv(a.r),shift));
            tie&=q;c2+=__builtin_popcount(q^tie);
            while(tie){
                int id=__builtin_ctz(tie);tie&=tie-1;
                auto& t=s[32*k+id];
                int r[32],n=joinrows(r,h,t);int m=min(a.w,int(b.pad[a.f][id]));
                if(tied(r,n,m))xtie++;
            }
        }
    }
    if(gps%200000==0)cerr<<clock()/1e6<<"s "<<gps<<" "<<cnt<<" "<<c1<<" "<<c2<<" "<<xtie<<endl;
}
int main(int argc,char**argv){
    each(cb,argc>1?atoi(argv[1]):1,argc>2?atoi(argv[2]):0,argc>3?argv[3]:"dag0-22-10");
    cout<<clock()/1e6<<" CPU s, "<<gps<<" groups "<<pas<<" P "<<sas<<" S "<<cnt<<" paths. maxn "<<maxn<<" canonical1 "<<c1<<" strict "<<c2<<" tie "<<xtie<<" exact "<<c2+xtie<<endl;
    if(argc==1||atoi(argv[1])==1)assert(c2+xtie==18310655164LL);
}
