// S100b's width-ten graph. Build with g++ -O3 -march=native -std=gnu++17.
// This specializes ref/dag.cpp for ./dag_fast 0 22. See dag_fast.md.
#include <bits/stdc++.h>
#include <sys/resource.h>
#if defined(NDEBUG)
#error Keep assertions enabled
#endif
using namespace std;
using ll=long long;
using u64=uint64_t;
using u16=uint16_t;
using u8=uint8_t;
#ifndef WIDTH
#define WIDTH 10
#endif
constexpr int W=WIDTH,M=1<<W, EVEN=(M-1)&0x555, ODD=(M-1)&0xaaa;
int A,N,P,Q;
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
 cost.reserve(2000000);cost.push_back({});logg("states",S);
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

// The low 32 bits identify an uncolored state and its row, including reflection.
// The high 32 bits cache the color charges, which are independent of the prefix.
vector<u64> edges;
vector<unsigned> edgeend={0};
int solve(int z,int n,int d){
 int& idx=dindex[ix(z,n,d)];if(idx)return idx;
 auto [x,t]=st[z];Score val;memset(&val,63,sizeof(val));
 u64 buf[M];int len=0;
 if(!n)val.v[0]=0;
 else each(z,n,d,[&](Edge e,int r,int b){
   int y=e.y,q=pc(e.ready)+pc(t&~x&y),i=pc(t&x&y);
   int id=solve(e.next>>1,r,b);
   auto& sc=cost[id];work++;
   int B=t&~x&y,F=t&x&y;
   int qe=pc(e.ready&EVEN)+pc(B&ODD), qo=q-qe;
   int ie=pc(F&ODD),io=i-ie;
   // n, even H, two interior charges and two X credits occupy 6,3,3,3,4,4 bits.
   unsigned charge = r | (pc(y&EVEN)<<6) | (ie<<9) | (io<<12) | (qe<<15) | (qo<<19);
   unsigned code=y+(e.next&1)*M;
   buf[len++]=id|(u64(code)<<21)|(u64(charge)<<32);
   for(int j=0;j<=Q;j++)val.v[j]=min<int>(val.v[j],i+sc.v[max(0,j-q)]);
 });
 edges.insert(edges.end(),buf,buf+len);edgeend.push_back(edges.size());
 idx=cost.size();cost.push_back(val);return idx;
}
ll colwork=0,live=0,livework=0;
struct C {int h,q,r,i,j;
 int key() const {return h + (q<<5) + (r<<8) + (i<<11)+(j<<15);}
};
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
#define LGT 26
#endif
constexpr u64 SZ=1ULL<<LGT;
u64 *memo;
ll calcs=0;

struct Next { u64 key;unsigned step,pos; };
int lookup(u64 key, unsigned pos){
 int l=0;
 for(;l<16;l++){
  u64 el=memo[(pos+l)&(SZ-1)];
  if((el>>24)==key)return el&0xffffff;
  if(!el)break;
 }
 int id=key>>19, h=key&31,q=(key>>5)&7,r=(key>>8)&7,i=(key>>11)&15,j=(key>>15)&15;
 // Compute in the original row order. Prefetching a slot is only a hint.
 // Lookup still checks its complete key after recursion into earlier siblings.
 Next cand[M];int num=0;
 for(unsigned a=edgeend[id-1];a<edgeend[id];a++){
   u64 arc=edges[a];unsigned w=arc>>32;
   int n=w&63,u=h-int((w>>6)&7);
   if(u<0 || u>n)continue;
   int di=i-int((w>>9)&7),dj=j-int((w>>12)&7);
   if(di<0||dj<0)continue;
   int dq=max(0,q-int((w>>15)&15)),dr=max(0,r-int((w>>19)&15));
   int child=arc&0x1fffff;
   if(cost[child].v[dq+dr]>di+dj)continue;
   unsigned code=unsigned(arc)>>21;
   // Exhausted H means terminal 1 after the incoming checks.
   if(!n){cand[num++]={0,code,0};continue;}
   C c=code>=M?C{u,dq,dr,di,dj}:C{n-u,dr,dq,dj,di};
   u64 k=(u64(child)<<19)|c.key();
   unsigned p=mix(k)&(SZ-1);
   __builtin_prefetch(memo+p);
   cand[num++]={k,code,p};
 }
 Arc buf[M];int len=0;
 for(int a=0;a<num;a++){
   auto x=cand[a];
   int nxt=x.key?lookup(x.key,x.pos):1;
   if(nxt)buf[len++]={unsigned(nxt),u16(x.step)};
 }
 colwork+=num;
 int result=intern(buf,len);
 live+=result!=0;livework+=len;
 if(result<0x1000000)memo[(pos+(l==16?0:l))&(SZ-1)]=(key<<24)|result;
 if(++calcs%5000000==0)logg("colored",calcs,live,colwork,livework,paths.size(),to.size());
 return result;
}

int main(int argc,char** argv){
 A=argc>1?atoi(argv[1]):0; N=56-A;P=argc>2?atoi(argv[2]):22-A;Q=8+A;
 assert(W==10&&A==0&&P==22);
 edges.reserve(68000000);edgeend.reserve(2000000);
 init();int root=solve(0,N,P);logg("DP states",root,"work",work,"min",int(cost[root].v[Q]));assert(root<(1<<21));
 free(dindex);
 to.reserve(52000000);step.reserve(52000000);off.reserve(2300000);paths.reserve(2300000);
 memo=(u64*)calloc(SZ,sizeof(u64));tab=(unsigned*)calloc(HT,sizeof(unsigned));
 C c={28,4,4+A,13,13+A};
 u64 key=(u64(root)<<19)|c.key(); int rt=lookup(key,mix(key)&(SZ-1));logg("paths",paths[rt],"colored",calcs,live,colwork,livework,paths.size(),to.size());
 assert(paths[rt]==179308362334LL);
 free(memo);free(tab);vector<Score>().swap(cost);
 vector<u64>().swap(edges);vector<unsigned>().swap(edgeend);
 string prefix=string("dag")+to_string(A)+"-"+to_string(P)+"-"+to_string(W);
 ofstream f(prefix,ios::binary);
 auto dump=[&](auto &v){size_t n=v.size(); f.write((char*)&n,sizeof(n));f.write((char*)v.data(),n*sizeof(v[0]));};
 dump(to);dump(step);dump(off);dump(paths);f.close();assert(f);assert(rt==paths.size()-1);
 struct rusage u; getrusage(RUSAGE_SELF, &u);
 logg("RSS MiB",u.ru_maxrss/1024);
}
