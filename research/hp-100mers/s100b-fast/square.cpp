// S100b, 11 x 11 equality case. See square.md for the geometric reduction.
#include <bits/stdc++.h>
#include "../ref/a06/place.h"
#include "v2.h"
#ifdef NDEBUG
#error "This replay requires assertions"
#endif
using namespace std;


int pop(int n){return __builtin_popcount(n);}
int rev(int n) {int a=0;for(int j=0;j<11;j++)a+=((n>>j)&1)<<(10-j);return a;}
int rng(int a,int b) { return (1<<(b+1))-(1<<a); }
struct Edge{int t,delta,pc,i,xe,xo,ie,io;};
struct State{int x,l,r,b,pre;vector<Edge> edges;};
vector<State> states;
map<array<int,4>,int> ix;
// b marks previously reached sides. p stores possible interiors of this row.
int get(int l,int r,int b,int pre){
 int x=rng(l,r),p=pre&x&(x<<1)&(x>>1);
 b|=(l==0)|((r==10)<<1);auto key=array{l,r,b,p};
 auto [it,ok]=ix.emplace(key,states.size());if(ok)states.push_back({x,l,r,b,p});
 return it->second;
}
// Overlapping intervals, moving outward until an extreme is reached.
void init(){
 for(int l=0;l<=10;l++)for(int r=l;r<=10;r++)get(l,r,0,0);
 for(int i=0;i<states.size();i++){
  auto [x,l,r,b,p,e]=states[i];
  for(int L=(b&1)?l:0;L<=((b&1)?r:l);L++)for(int R=(b&2)?max(l,L):r;R<=((b&2)?r:10);R++){
   int y=rng(L,R),a=get(L,R,b,x),delta=__builtin_popcount(y&0x555)-__builtin_popcount(y&0xaaa);
 
   // New X corners. Colors are relative to (0, current row).
   int xe=(L<l?l%2:L>l?1-L%2:0)+(R>r?r%2:R<r?1-R%2:0);
   int xo=(L!=l)+(R!=r)-xe;
   states[i].edges.push_back({a,delta,R-L+1,pop(p&y),xe,xo,pop(p&y&0x555),pop(p&y&0xaaa)});
  }
 }
}
// Minimum additional interiors for at least k more X corners, k=0..8.
struct Score{unsigned char d[9];};
Score *memo;int N;
Score& cost(int n,int h,int s){
 Score &z=memo[((n*11+h)*N+s)];if(z.d[0]!=100)return z;memset(&z,63,sizeof(z));
 if(!h){if(!n&&states[s].b==3)z.d[0]=0;return z;}
 if(n<h||n>11*h)return z;
 for(auto e:states[s].edges)if(e.pc<=n){
  auto &v=cost(n-e.pc,h-1,e.t);
  for(int i=0;i<=8;i++)z.d[i]=min<int>(z.d[i],v.d[max(0,i-e.xe-e.xo)]+e.i);
 }
 return z;
}
using ll=long long;
int rows[24];
ll leaves,canonical,placements;
int revs[2048]={};

using U=unsigned long long;
constexpr int SS=1<<22;
struct Mem{U k;int dest;};
Mem memtable[SS];int occ;
struct Link{unsigned t,y;};
struct Node{unsigned from,to;};
vector<Link> arc;
vector<Node> graph={{0,0},{0,0}};
// Exact suffix state: n sites, h rows still to add to profile s.
// d is the signed color imbalance. ie,io are remaining interior allowances,
// xe,xo outstanding X requirements. Each transition swaps the colors.
int dag(int n,int h,int s,int d,int ie,int io,int xe,int xo){
 if(!h) return n==0&&d==0&&states[s].b==3&&xe+xo==0;
 assert(n>=0&&n<=56&&h>=1&&h<=10&&s>=0&&s<N&&d>=-11&&d<=11&&ie>=0&&ie<=13&&io>=0&&io<=13&&xe>=0&&xe<=4&&xo>=0&&xo<=4);
 U key=((((((U(n)*11+h)*1024+s)*23+(11+d))*14+ie)*14+io)*5+xe)*5+xo;
 unsigned j=(key*0x9e3779b97f4a7c15ULL)>>(64-22);
 while(memtable[j].k&&memtable[j].k!=key)j=(j+1)&(SS-1);
 if(memtable[j].k)return memtable[j].dest;
 memtable[j].k=key; ++occ; assert(occ<SS*9/10);
 auto &a=states[s];Link children[66];int z=0;
 for(auto e:a.edges){
   if(e.pc>n||ie<e.ie||io<e.io)continue;
   int u=max(xe-e.xe,0),v=max(xo-e.xo,0),m=n-e.pc;
   int dd=e.delta-d;if(abs(dd)>=h)continue;
   auto &k=memo[(m*11+h-1)*N+e.t];if(k.d[u+v]>ie+io-e.i)continue;
   unsigned t=dag(m,h-1,e.t,dd,io-e.io,ie-e.ie,v,u);
   if(t){ assert(z<66); children[z++]={t,unsigned(states[e.t].x)}; }
 }
 if(z==0) return 0;
 unsigned id=graph.size(),base=arc.size();arc.insert(arc.end(),children,children+z);
 graph.push_back({base,base+z});return memtable[j].dest=id;
}
int btop,mode;
__attribute__((noinline)) void check(){
 if(!bq::pass(rows,11))return;
 ++placements;
 if(bp::pass(rows,11)){
  cerr << "Counterexample " << bp::solution() << endl;
  exit(1);
 }
}
// In mode 0, require the top row to be minimal over all eight images.
void leaf(){
 leaves++;
 if(!mode){
 int a=rows[0],b=rows[10];if(a>b||a>revs[b])return;
 int l=0,r=0;
 for(int j=0;j<11;j++){l|=(rows[j]&1)<<j;r|=(rows[j]>>10)<<j;}
 if(a>l||a>r||a>revs[l]||a>revs[r])return;
 }
 canonical++;check();
}
// Reject early if either extreme column, or its reversal, must be smaller.
void run(int id,int h,int phase){

 if(!h){leaf();return;}
 if(!mode&&h<=btop&&phase!=3)return;
 int last=rows[10-h];if(!mode&&h>=10-btop&&((phase&1&&!(last&1))||(phase&2&&!(last&1024))))return;
 auto [base,end]=graph[id];
 for(int j=base;j<end;j++){
  auto [x,y]=arc[j];
  rows[11-h]=y;run(x,h-1,phase|(y&1)|((y&1024)>>9));
 }
}
void start_scan(int n,int h,int i,int d,int xe=4,int xo=4){
 assert(i>=0&&i<N&&N==states.size()); auto &c=cost(n,h,i);if(c.d[xe+xo]>26)return;
 auto id=dag(n,h,i,d,13,13,xe,xo);if(id)run(id,h,states[i].b);
}
int main(){
 init();
 N=states.size();int k=0;for(auto&a:states)k+=a.edges.size();
 assert(N==956 && k==21309);cerr<<"N "<<N<<" edges "<<k<<endl;memo=new Score[57*11*N];memset(memo,100,57*11*N*sizeof(Score));
 for(int i=0;i<2048;i++)revs[i]=rev(i);
 for(mode=0;mode<=2;mode++){
 // 0 connected, 1 diagonal singleton, 2 straight singleton.
 if(mode==0)for(int r=0;r<=10;r++)for(int l=0;l<=min(r,10-r);l++){
   int i=get(l,r,0,0),x=states[i].x,d=pop(x&0x555)-pop(x&0xaaa),n=56-pop(x);
   rows[0]=x;btop=r;start_scan(n,10,i,d);
 }else if(mode==1){
   rows[0]=1;
   for(int r=1;r<=10;r++){
    rows[1]=rng(1,r);
    int i=get(1,r,1,0),d=pop(rows[1]&0x555)-pop(rows[1]&0xaaa)-1;
    start_scan(55-r,9,i,d,2,4);
   }
 }else{
   rows[1]=0;
   for(int x=0;x<=5;x++)for(int l=0;l<=x;l++)for(int r=x;r<=10;r++){
    rows[0]=1<<x;rows[2]=rng(l,r);
    int i=get(l,r,0,0),d=pop(rows[2]&0x555)-pop(rows[2]&0xaaa)+1-2*(x&1);
    start_scan(55-pop(rows[2]),8,i,d,4-(x&1),3+(x&1));
   }
 }
 static const ll expectedLeaves[]={290885712,292466184,306842784};
 static const ll expectedCanon[]={203065455,204645927,219022527};
 cerr << "cumulative mode " << mode << " leaves " << leaves << " canonical " << canonical
      << " placements " << placements << " solutions 0" << endl;
 assert(leaves==expectedLeaves[mode] && canonical==expectedCanon[mode]);
 assert(placements==12970);
 }
 assert(occ==1180501 && graph.size()==772749 && arc.size()==4333510);
 delete[] memo;
}
