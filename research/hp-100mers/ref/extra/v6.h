#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <string>

#include "m6new.h"
namespace bp {
// Coordinates are (x+12) + 37*(y+12). The longest ordinary P gap has
// length eleven. Horizontal padding and vertical margins cover every site.
constexpr int stride=37, off=12*stride+12, area=46*stride;
constexpr int dir[4]={1,-1,stride,-stride};
inline thread_local std::string last;
inline const std::string& solution() { return last; }

enum Role : unsigned {
    End=1, Plain=2, Regular=4, Flank=8, Solo=16, Q=32,
    PairFlank=64, PairQ=128, MiddleQ=256, Bridge=512, Inside=1024
};
constexpr char seqA[]=" PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH";
constexpr char seqB[]=" PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH";
static_assert(sizeof(seqA)==102 && sizeof(seqB)==102,"length");
constexpr int orderB[]={
   84,83,85,86,87,88,82,81,80,79,78,77,76,75,74,89,90,91,
   59,60,61,62,63,64,20,19,18,17,16,21,22,23,24,
   15,14,13,12,11,10,9,8,7,6,5,4,25,26,27,
   73,72,71,70,69,68,67,66,65,98,99,100,
   36,37,38,39,40,41,42,43,44,45,46,47,48,49
};
constexpr int orderA[]={
   55,56,57,58,54,59,86,87,88,89,90,85,84,83,
   97,98,99,100,7,8,9,10,38,37,36,35,34,33,32,39,
   44,45,43,42,41,40,19,18,17,16,20,25,26,27,24,23,22,21,
   53,52,51,50,49,48,47,46,60,61,62,63,64,65,77,78,79,80,81,82
};
struct Item { int i, prev, cross, len; unsigned mask; };
struct Gap { int i, end; };
template<bool A> struct Plan {
    static const int count=A?68:74;
    static const int gaps=A?5:4;
    Item op[count];
    Gap gap[gaps];

    Plan(){
        const char *s=A?seqA:seqB;
        const int *order=A?orderA:orderB;
        bool seen[102]={};
        char t[102];
        std::memcpy(t,s,sizeof t);
        for (int i=2;i<100;i++) if(t[i]=='P'&&s[i-1]=='H'&&s[i+1]=='H')t[i]='Q';
        for (int k=0;k<count;k++){
            int i=order[k];
            assert(i>=1 && i<=100 && !seen[i]);
            unsigned mask=0;
            if(t[i]=='P')mask=Bridge;
            else if(t[i]=='Q'){
                bool l=i>3 && t[i-3]=='Q'&&t[i-2]=='H';
                bool r=i<98&&t[i+3]=='Q'&&t[i+2]=='H';
                mask=l&&r?MiddleQ:l||r?PairQ:Q;
            }else{
                bool q=t[i-1]=='Q'||t[i+1]=='Q';
                bool p=t[i-1]=='P'||t[i+1]=='P';
                bool pair=q && ((t[i-1]=='Q' && t[i+1]=='H' && t[i+2]=='Q')
                    ||(t[i+1]=='Q' && t[i-1]=='H' && t[i-2]=='Q'));
                mask=i==100?End:p&&q?Solo:p?Regular:pair?PairFlank:q?Flank:Plain;
            }
            int l=i-1,r=i+1;
            while (l>0 && !seen[l]) l--;
            while (r<=100 && !seen[r])r++;
            if (r>100) r=0;
            if (!l || (r && r-i<i-l)) std::swap(l,r);
            int prev=l && std::abs(i-l)==1?l:0;
            int cross=prev?r:l;
            op[k]={i,prev,cross,std::abs(i-cross),mask};
            seen[i]=true;
        }
        int n=0;
        for (int i=100;i>0;i--) if(!seen[i]){
            int hi=i+1;
            while(i>0&&!seen[i]){assert(t[i]=='P');i--;}
            assert(n<gaps);
            gap[n++]={hi,i};
        }
        assert(n==gaps);
    }
};

template<bool A> inline const Plan<A>& plan(){
    static const Plan<A> v;
    return v;
}
inline int dist(int a,int b){
    return std::abs(a%stride-b%stride)+std::abs(a/stride-b/stride);
}
inline int bits(int x){ return __builtin_popcount(unsigned(x)); }
inline int degree2(int l,int r,int u,int d){ return (l&r)|(u&d)|((l|r)&(u|d)); }
inline int degree3(int l,int r,int u,int d){ return (l&r&(u|d))|(u&d&(l|r)); }
inline int near(const int *a,int j){return (a[j]<<1)|(a[j]>>1)|a[j-1]|a[j+1];}

template<bool A> struct Search {
    static constexpr int count = Plan<A>::count;
    unsigned short allowed[area];
    int at[101];
    m6::Domains dom;
    int starts[4][2][56], ns[4][2];
    int slip[2];  // excess of interior-capable indices over actual interiors
    int odd;
    const Plan<A>& todo;
    Search():todo(plan<A>()){}
    static int kind(unsigned m){
        return m==Solo?0:(m& (Q|MiddleQ|PairQ))?1:m==Regular?2:3;
    }
    bool init(const int *rows,int n){
        int h[26]={}, x[26]={}, in[26], three[26], one[26], two[26], f[26]={};
        int t[26]={}, d[26]={}, forced[26]={}, req[26]={};
        int ni[2]={},nx[2]={},nh[2]={};
        for(int j=1;j<=n;j++) h[j]=rows[j-1];
        for(int j=1;j<=n;j++){
            int v=h[j], l=v<<1,r=v>>1,u=h[j-1],b=h[j+1];
            two[j]=degree2(l,r,u,b);
            three[j]=degree3(l,r,u,b);
            one[j]=l|r|u|b;
            x[j]=two[j]&~v;
            in[j]=v&l&r&u&b;
            f[j]=x[j]&~three[j];
            int c=(j-1)&1;
            for (int z=0;z<2;z++){
                int m=z?0xAAA:0x555;
                nh[z^c]+=bits(v&m); ni[z^c]+=bits(in[j]&m); nx[z^c]+=bits(x[j]&m);
            }
        }
        if(nh[0]+nh[1]!=(A?55:56) || nh[0]>28|| nh[1]>28)return false;
        for(int c=0;c<2;c++){
            bool isodd=nh[c]==28;
            int quota=A&&!isodd?5:4;
            slip[c]=(A&&!isodd?14:13)-ni[c];
            if(slip[c]<0||nx[c]<quota)return false;
            if(nx[c]==quota){
                for(int j=1;j<=n;j++){
                    int m=((j-1+c)&1)?0xAAA:0x555;
                    forced[j]|=f[j]&m;
                    req[j]|=x[j]&m;
                }
            }
        }
        for(int j=1;j<=n;j++)t[j]=h[j]&near(x,j)&one[j];
        for(int j=1;j<=n;j++)d[j]=t[j]&near(t,j);
        std::memset(ns,0,sizeof ns);
        std::memset(allowed,0,sizeof allowed);
        // Outside rows and columns supply the extra ordinary P sites in HPPH.
        for(int j=0;j<=n+1;j++){
            int base=off+(j-1)*stride;
            for(int i=-1;i<=11;i++)
                allowed[base+i]=Bridge;
            if(j==0||j>n)continue;
            int v=h[j], fc=near(forced,j);
            if(v&degree2(forced[j]<<1,forced[j]>>1,forced[j-1],forced[j+1]))return false;
            int mx=near(x,j),rd=near(d,j);
            int mid=degree2(d[j]<<1,d[j]>>1,d[j-1],d[j+1]);
            for(int m=x[j];m;m&=m-1){
                int i=__builtin_ctz(unsigned(m)),bit=1<<i,u=base+i;
                int c=(i+j-1)&1;
                allowed[u]=Q | ((req[j]&bit)?0u:Bridge) | ((rd&bit)?PairQ:0u) | ((mid&bit)?MiddleQ:0u);
                starts[1][c][ns[1][c]++]=u;
            }
            for(int m=v;m;m&=m-1){
                int i=__builtin_ctz(unsigned(m)),bit=1<<i,u=base+i;
                int c=(i+j-1)&1;
                unsigned a=0;
                if(!(fc&bit)){
                    if(two[j]&bit)a|=Plain;
                    if(one[j]&bit)a|=End;
                    if((one[j]&~in[j]&bit) && !(fc&bit))a|=Regular;
                }
                if(in[j]&bit)a|=Inside;
                if(t[j]&bit)a|=Flank;
                if(d[j]&bit)a|=PairFlank;
                if(mx&~three[j]&bit)a|=Solo;
                if(!a)return false;
                allowed[u]=a;
                if(a&Solo)starts[0][c][ns[0][c]++]=u;
                if(a&Regular)starts[2][c][ns[2][c]++]=u;
            }
        }
        if(ns[0][0]+ns[0][1]<3)return false;
        odd=nh[0]==28?0:1;
        return true;
    }
    bool fill(int g,int i,int u){
        int end=todo.gap[g].end;
        int e=end?at[end]:0;
        if(end&&dist(u,e)>i-end)return false;
        if(i==end+1) {
            if(g+1==Plan<A>::gaps) return true;
            int j=todo.gap[g+1].i;
            return fill(g+1,j,at[j]);
        }
        for(int delta:dir){
            int v=u+delta;
            if(allowed[v]==0){
                at[i-1]=v;
                allowed[v]=1;
                if(fill(g,i-1,v))return true;
                allowed[v]=0;
            }
        }
        return false;
    }
    bool complete(){
        unsigned short tmp[area]={};
        for(int k=0;k<count;k++)tmp[at[todo.op[k].i]]=1;
        std::swap_ranges(allowed,allowed+area,tmp);
        int i=todo.gap[0].i;
        bool ok=fill(0,i,at[i]);
        std::swap_ranges(allowed,allowed+area,tmp);
        return ok;
    }
    bool dfs(int k){
        if(k==count)return complete();
        auto a=todo.op[k];
        int c=odd^((a.i-1)&1);
        bool plain=(a.mask&(End|Plain))!=0;
        int base=a.prev?at[a.prev]:0;
        int group=kind(a.mask);
        const int *lst=base?dir:starts[group][c];
        int len=base?4:ns[group][c];
        for(int j=0;j<len;j++){
            int v=base+lst[j];
            unsigned m=allowed[v];
            if((m&a.mask)==0)continue;
            if(A&&!(dom.masks[a.i][(v/stride-12)&31]&(1<<(v%stride-10))))continue;
            if(a.cross && dist(v,at[a.cross])>a.len)continue;
            bool charge=plain&&!(m&Inside);
            if(charge && !slip[c])continue;
            at[a.i]=v;
            allowed[v]=0;
            slip[c]-=charge;
            if(dfs(k+1))return true;
            slip[c]+=charge;
            allowed[v]=m;
        }
        return false;
    }
    bool run(const int *rows,int n){
        if(n<1 || n>22)return false;
        if(A&&!m6::passA(rows,n,&dom))return false;
        if(!init(rows,n))return false;
        bool ok=false;
        for(int j=0;j<(A?1:2);j++,odd^=1){
            if(ns[0][odd]<2 || ns[0][odd^1]<1) continue;
            if(dfs(0)){ok=true;break;}
        }
        if(ok){
            last.clear();
            for (int i=1;i<=100;i++){
                if(i>1){
                    int delta=at[i]-at[i-1];
                    assert(delta==1||delta==-1||delta==stride||delta==-stride);
                    last.push_back(delta==1?'R':delta==-1?'L':delta==stride?'U':'D');
                }
                for(int j=1;j<i;j++)assert(at[i]!=at[j]);
            }
        }
        return ok;
    }
};
inline bool pass(const int *rows,int nrows) { return Search<false>().run(rows,nrows); }
inline bool passA(const int *rows,int nrows) { return Search<true>().run(rows,nrows); }
} // bp
