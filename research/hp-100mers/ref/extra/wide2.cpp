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
int gap(int x){
 if(!x)return 0;
 int end=32-__builtin_clz(x);
 return ((1<<end)-(x&-x))^x;
}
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
  if constexpr(W==11){
   int a=gap(x),b=gap(y);
   if((a&(a<<1))||(b&(b<<1))||(x&b)||(y&a)||(a&b)) continue;
   if((a&(a<<2))||(b&(b<<2)))continue;
  }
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
// Intern complete continuation sets. Identical lists of (row, reflection, child)
// have exactly the same language, even when reached from different states.
struct Arc {unsigned dest;u16 step;};
vector<unsigned> to={0},off={0,1,1};vector<u16> step={0};vector<ll> paths={0,1};
u64 mix(u64 x){ x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
constexpr int HT=1<<24;
unsigned *tab;
int intern(Arc *buf,int len){
 if(!len)return 0;
 u64 h=len;
 ll sum=0;
 for(int i=0;i<len;i++){
  h=(h^((u64(buf[i].dest)<<12)+buf[i].step))*0x100000001b3ULL;sum+=paths[buf[i].dest];
 }
 unsigned pos=mix(h)&(HT-1);
 for(int k=0;k<24;k++){
  unsigned j=tab[pos];if(!j)break;
  int a=off[j];
  if(off[j+1]-a==len&&paths[j]==sum){
   int i=0;while(i<len&&step[a+i]==buf[i].step&&to[a+i]==buf[i].dest)i++;
   if(i==len)return j;
  }
  pos=(pos+1)&(HT-1);
 }
 int idx=paths.size();
 tab[pos]=idx;
 for(int i=0;i<len;i++){step.push_back(buf[i].step);to.push_back(buf[i].dest);}
 off.push_back(to.size());paths.push_back(sum);return idx;
}
#ifndef LGT
#define LGT 25
#endif
constexpr u64 SZ=1ULL<<LGT;
u64 *memo;
ll calcs=0;
int lookup(int z,int n,int d,C c,int id){
 if(!n)return 1;
 u64 key=(u64(id)<<19)|c.key();
 u64 pos=mix(key)&(SZ-1);
 int l=0;
 for(;l<16;l++){
  u64 el=memo[(pos+l)&(SZ-1)];
  if((el>>24)==key)return el&0xffffff;
  if(!el)break;
 }
 Arc buf[M];int len=0;
 successors(z,n,d,c,[&](Edge e,int a,int b,C nc,int t){
   int nxt=lookup(e.next>>1,a,b,nc,t);colwork++;if(nxt)buf[len++]={unsigned(nxt),u16(e.y+(e.next&1)*M)};
 });
 int result=intern(buf,len);
 live+=result!=0;livework+=len;
 if(result<0x1000000)memo[(pos+(l==16?0:l))&(SZ-1)]=(key<<24)|result;
 if(++calcs%5000000==0)logg("colored",calcs,live,colwork,livework,paths.size(),to.size());
 return result;
}
void search(int root);
int main(int argc,char** argv){
 A=argc>1?atoi(argv[1]):0; N=56-A;P=argc>2?atoi(argv[2]):22-A;Q=8+A;I=26+A;split=argc>3?atoi(argv[3]):28;
 init();int root=solve(0,N,P);logg("DP states",root,"work",work,"min",int(cost[root].v[Q]));assert(root<(1<<21));
 memo=(u64*)calloc(SZ,sizeof(u64));tab=(unsigned*)calloc(HT,sizeof(unsigned));
 C c={28,4,4+A,13,13+A};if(split==2)c={27,5,4,14,13};
 int rt=lookup(0,N,P,c,root);logg("paths",paths[rt],"colored",calcs,live,colwork,livework,paths.size(),to.size());
 free(memo);free(tab); free(dindex);vector<Score>().swap(cost);
 string prefix=string(split==2?"dagp":"dag")+to_string(A)+"-"+to_string(P)+"-"+to_string(W);
 ofstream f(prefix,ios::binary);
 auto dump=[&](auto &v){size_t n=v.size(); f.write((char*)&n,sizeof(n));f.write((char*)v.data(),n*sizeof(v[0]));};
 dump(to);dump(step);dump(off);dump(paths);f.close();assert(f);assert(rt==paths.size()-1);
}
