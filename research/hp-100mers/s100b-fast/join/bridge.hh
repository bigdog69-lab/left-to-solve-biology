#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <vector>
#include <iostream>
#include <ctime>

namespace joinhp {
using ll = long long;
using u16 = std::uint16_t;
using u32 = std::uint32_t;
constexpr int W=10, M=1<<W;
inline int rev[M];
struct Half{
    alignas(32) u16 row[32];  // row[0] is nearest join, remaining entries after n zeroed
    int n,width,shift,flip,col; // shift and width of mask col; flip=1 iff rows reversed from root frame (prefix only)
};
struct Edge{ u32 v; u16 step; };
struct Graph {
    std::vector<Edge> backward;
    std::vector<u32> start,to,off;
    std::vector<u16> step;
    std::vector<int> pa,sa;
    int root;
    void init(const char* path){
        for(int i=1;i<M;i++)rev[i]=(rev[i>>1]>>1)|((i&1)<<(W-1));
        std::ifstream f(path,std::ios::binary);assert(f);
        auto read=[&](auto& x){size_t n;f.read((char*)&n,sizeof(n));x.resize(n);f.read((char*)x.data(),n*sizeof(x[0]));assert(f);};
        std::vector<ll> S;
        read(to);read(step);read(off);read(S);
        int N=S.size();root=N-1;std::vector<ll> P(N);P[root]=1;
        for(int i=root;i>=2;i--)for(int j=off[i];j<off[i+1];j++)P[to[j]]+=P[i];
        offS.resize(N);start.resize(N+1);pa.resize(N);sa.resize(N);
        for(int i=2;i<N;i++)for(int j=off[i];j<off[i+1];j++)if(to[j]!=1&&P[i]<=S[to[j]])start[to[j]]++;
        for(int i=1;i<=N;i++)start[i]+=start[i-1];
        backward.resize(start[N]);
        ll verify=0;
        for(int i=2;i<N;i++)for(int j=off[i];j<off[i+1];j++){
            auto q=to[j];
            if(q!=1&&P[i]<=S[q]){
                backward[--start[q]]={u32(i),step[j]};
                pa[q]+=P[i];
            }else sa[i]+=S[q];
        }
        pa[root]=sa[1]=1;
        for(int i=1;i<N;i++)verify+=ll(pa[i])*sa[i];
        std::cerr<<verify<<" exp "<<S[root]<<" root "<<sa[root]<<" end "<<pa[1]<<std::endl;
        assert(verify==S[root]&&sa[root]==0&&pa[1]==0);
        for(int i=2;i<N;i++)if(sa[i]){
            int a=off[i],b=off[i+1],k=b;
            for(int j=b-1;j>=a;j--)if(to[j]==1||P[i]>S[to[j]]){--k;to[k]=to[j];step[k]=step[j];}
            // separate start index kept in startS to preserve previous node end
            offS[i]=k;
        }
    }
    std::vector<u32> offS;
    Half* cur;
    u16 buf[32]{};
    template<bool pre>void gen(int v,int n=0,int flip=0,int col=0){
        if(v==(pre?root:1)){
            Half& h=*cur++;
            std::copy_n(buf,32,h.row);
            h.n=n;h.flip=pre?flip:0;h.col=col;
            h.shift=__builtin_ctz(col);h.width=32-__builtin_clz(col)-h.shift;return;
        }
        if constexpr(pre){
            for(int j=start[v];j<start[v+1];j++){
                auto [p,z]=backward[j];int f=flip^(z>>W),y=z&(M-1);
                buf[n]=f?rev[y]:y;
                gen<true>(p,n+1,f,col|buf[n]);
            }
        }else{
            for(int j=offS[v];j<off[v+1];j++){
                int z=step[j],y=z&(M-1);
                buf[n]=flip?rev[y]:y;
                gen<false>(to[j],n+1,flip^(z>>W),col|buf[n]);
            }
        }
        buf[n]=0;
    }
};
inline u32 hash32(u32 x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;x^=x>>16;return x;}
template<class F> void each(F fn,int stride=1,int phase=0,const char* path="../dag0-22-10"){
    Graph g;g.init(path);
    std::vector<Half> P(*std::max_element(g.pa.begin(),g.pa.end())),S(*std::max_element(g.sa.begin(),g.sa.end()));
    std::cerr<<"join graph ready "<<std::clock()/1e6<<" s\n";
    for(int i=2;i<g.root;i++)if(g.pa[i]&&g.sa[i]&&hash32(i)%stride==u32(phase)){
        g.cur=P.data();g.gen<true>(i);assert(g.cur==P.data()+g.pa[i]);
        g.cur=S.data();g.gen<false>(i);assert(g.cur==S.data()+g.sa[i]);
        fn(i,P.data(),g.pa[i],S.data(),g.sa[i]);
    }
}
}
