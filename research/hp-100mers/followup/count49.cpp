#include <immintrin.h>
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
using u64=uint64_t;
using u16=uint16_t;
using u8=uint8_t;
#ifndef WIDTH
#define WIDTH 10
#endif
constexpr int W=WIDTH,M=1<<W, EVEN=(M-1)&0x555, ODD=(M-1)&0xaaa;
int A,N,P,Q,I,split;
int cnt[M],rev[M],runs[M],area[W+1][30],md[W+1][57];
int pc(int x){return __builtin_popcount(x);}
template<typename... Args>void logg(Args... args){cerr<<clock()/1e6<<"s ";((cerr << args << " "), ...);cerr<<"\n";}
struct Edge {u16 y,ready; int next;};
struct State {int x,t;};
vector<State> st;
vector<Edge> trans[M][24];
struct Score {u8 v[10];};
vector<Score> cost;
int *dindex,S;
auto ix(int z,int n,int d){return (n*24+d)*S+z;}
int steps;
void init(){
 for(int x=0;x<M;x++){
  cnt[x]=pc(x); runs[x]=pc(x&~(x<<1));
  for(int j=0;j<W;j++)rev[x]=rev[x]*2+((x>>j)&1);
 }
 for(int k=0;k<=W;k++){
  for(int d=0;d<=P;d++)for(int j=0;j<=d;j++)area[k][d]=max(area[k][d],j*min(W,k+d-j));
  for(int n=0;n<=N;n++){int d=0;while(d<=P&&area[k][d]<n)d++;md[k][n]=d;}
 }
 vector<int> id(M*M,-1);
 for(int x=0;x<M;x++)for(int y=0;y<M;y++){
  int l=(y<<1)&(M-1),r=y>>1,ready=~y & ((l&r) | (x&(l|r)));
  int t=(y&l&r&x)|(~y&(l|r|x)&~ready),key=y*M+t,k2=rev[y]*M+rev[t];int key0=min(key,k2);
  if(id[key0]<0){id[key0]=st.size();st.push_back({key0/M,key0%M});}
  if(!x&&!y)continue;
  int c=runs[y]+pc(y&~x);
  trans[x][c].push_back({(u16)y,(u16)ready,2*id[key0]+(k2<key)});
 }
 for(auto &a:trans)for(auto &b:a)sort(b.begin(),b.end(),[](Edge i, Edge j){return cnt[i.y]>cnt[j.y];});
 S=st.size(); dindex=(int*)calloc((N+1)*24*S,sizeof(int));
 cost.reserve(6000000);cost.push_back({});logg("states",S);
}
ll work=0;
template<class T>inline void each(int z,int n,int d,T fn){
 auto [x,t]=st[z];
 for(int c=!!(x==0);c<=d;c++){
  int r=d-c;
  if(W+area[W][r]<n)break;
  for(auto e:trans[x][c]){
   int y=e.y,k=cnt[y];if(k+area[k][r]<n)break;if(k>n)continue;
   fn(e,n-k,r);
  }
 }
}
int solve(int z,int n,int d){
 int& idx=dindex[ix(z,n,d)];if(idx)return idx;
 auto [x,t]=st[z];Score val;memset(&val,63,sizeof(val));
 if(!n)val.v[0]=0;
 else each(z,n,d,[&](Edge e,int r,int b){
   int y=e.y,q=pc(e.ready)+pc(t&~x&y),i=pc(t&x&y);
   auto& sc=cost[solve(e.next>>1,r,b)];work++;
   for(int j=0;j<=Q;j++)val.v[j]=min<int>(val.v[j],i+sc.v[max(0,j-q)]);
 });
 idx=cost.size();cost.push_back(val);return idx;
}
struct Node {int key,link; ll count;};
vector<int> start;
deque<Node> graph;
ll tested=0,colwork=0,live=0,livework=0;
struct C {int h,q,r,i,j;
 int key() const {return h + (q<<5) + (r<<8) + (i<<11)+(j<<15);}
 C flip() const{return C{h,r,q,j,i};}
};
template<class T>inline void successors(int z,int n,int d,C c,T fn){
 auto [x,t]=st[z];
 each(z,n,d,[&](Edge e,int a,int b){
   int y=e.y,B=t&~x&y,F=t&x&y;
   int u=c.h-pc(y&EVEN);if(u<0||u>a)return;
   int i=c.i-pc(F&ODD),j=c.j-pc(F&EVEN);if(i<0||j<0)return;
   int q=max(0,c.q-pc(e.ready&EVEN)-pc(B&ODD)),r=max(0,c.r-pc(e.ready&ODD)-pc(B&EVEN));
   int to=dindex[ix(e.next>>1,a,b)];
   if(cost[to].v[q+r]>i+j)return;
   bool sw=!(W%2==0&&(e.next&1));
   fn(e,a,b,sw?C{a-u,r,q,j,i}:C{u,q,r,i,j},to);
 });
}
u64 mix(u64 x){ x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}

constexpr int L=26;
constexpr u64 SZ=1ull<<L;
using keyt=uint64_t;
keyt *memo;
ll calcs=0;
ll lookup(int z,int n,int d,C c,int id){
 if(!n)return 1;
 u64 key=(u64(id)<<19)|c.key();
 u64 pos=mix(key)&(SZ-1);
 u64 row=pos&~7ULL;
 __m512i bucket=_mm512_loadu_si512(memo+row);
 __mmask8 found=_mm512_cmpeq_epi64_mask(_mm512_srli_epi64(bucket,22),_mm512_set1_epi64(key));
 if(found)return memo[row+__builtin_ctz(found)]&0x3fffff;
 __mmask8 empty=_mm512_cmpeq_epi64_mask(bucket,_mm512_setzero_si512());
 int slot=empty?__builtin_ctz(empty):int(pos&7ULL);
 ll result=0;
 successors(z,n,d,c,[&](Edge e,int a,int b,C nc,int t){
   ll nxt=lookup(e.next>>1,a,b,nc,t);colwork++;result+=nxt;
   if(n==55)logg("root",e.y,a,nxt,result,calcs);
 });
 live+=result!=0;
 if(result<0x400000)memo[row+slot]=(key<<22)|result;
 if(++calcs%5000000==0)logg("colored",calcs,live,colwork);
 return result;
}
int main(){
 A=1;N=55;P=22;Q=9;I=27;
 init();int root=solve(0,N,P);logg("DP states",root,"work",work,"min",int(cost[root].v[Q]));assert(root<(1<<23));
 memo=(u64*)calloc(SZ,sizeof(u64));
 C c={28,4,5,13,14};
 ll rt=lookup(0,N,P,c,root);logg("paths",rt,"colored",calcs,live,colwork);
}
