#pragma once
#include "bridge.hh"
#include <immintrin.h>
namespace joinhp {
using V=__m512i;
inline V vv(int x){return _mm512_set1_epi16(x);}
struct Top{
    int f,t,r,w,sh,n,m;
    Top(const Half& h){
        f=h.flip;t=h.row[h.n-1];if(f)t=rev[t];r=rev[t];
        w=f?h.shift:W-h.shift-h.width;sh=f?W-h.shift-h.width:h.shift;
        n=h.n;m=0;if(t>r){m=-1;return;}
        while((r>>(m+1))>=t)m++;
    }
};
struct Block{
    alignas(64) u16 bottom[2][32];
    alignas(64) u16 pad[2][32];
    alignas(64) u16 n[32];
    u32 mask[2];
    void init(const Half *a,int l){
        u32 lo=0,hi=0;
        for(int i=0;i<l;i++){
            const Half& s=a[i];int b=s.row[s.n-1],h=W-s.shift-s.width;
            n[i]=s.n;bottom[0][i]=b;bottom[1][i]=rev[b];pad[0][i]=h;pad[1][i]=s.shift;
            lo|=u32(!s.shift)<<i;hi|=u32(!h)<<i;
        }
        mask[0]=lo;mask[1]=hi;
    }
    u32 test(const Top& a) const{
        V t=vv(a.t),b=_mm512_load_si512(bottom[a.f]),r=_mm512_load_si512(bottom[a.f^1]);
        V p=_mm512_min_epu16(vv(a.w),_mm512_load_si512(pad[a.f]));
        V h=_mm512_add_epi16(vv(a.n-11),_mm512_load_si512(n));
        u32 q=_mm512_cmple_epu16_mask(t,b);
        q&=_mm512_cmple_epu16_mask(t,_mm512_srlv_epi16(r,p));
        q&=_mm512_cmple_epi16_mask(p,vv(a.m));
        q&=_mm512_cmple_epi16_mask(_mm512_abs_epi16(h),_mm512_add_epi16(vv(1),p));
        return q&(a.sh?mask[a.f]:0xffffffffu);
    }
};
inline int joinrows(int *r,const Half& p,const Half& s){
    if(!p.flip){
        for(int i=0;i<p.n;i++)r[i]=p.row[p.n-1-i];
        for(int i=0;i<s.n;i++)r[p.n+i]=s.row[i];
    }else{
        for(int i=0;i<p.n;i++)r[i]=rev[p.row[p.n-1-i]];
        for(int i=0;i<s.n;i++)r[p.n+i]=rev[s.row[i]];
    }
    return p.n+s.n;
}
inline bool tied(int*r,int n,int sh){
    auto eq=[&](bool hor,bool vert){
        for(int i=0;i<n;i++){
            int x=r[vert?n-1-i:i];if(hor)x=rev[x]>>sh;
            if(r[i]!=x)return r[i]<x;
        }
        return true;
    };
    return eq(false,true)&&eq(true,false)&&eq(true,true);
}
struct Canon{
    std::vector<Block> blocks;
    int bl;
    void init(const Half* a,int n){
        bl=(n+31)>>5;
        if(bl>int(blocks.size()))blocks.resize(bl);
        for(int i=0;i<bl;i++)blocks[i].init(a+32*i,std::min(n-32*i,32));
    }
};
}
