#include<bits/stdc++.h>
#include<omp.h>
#include "../ref/a05/filter.h"
#include "../ref/extra/v6.h"
#ifdef AFILT
#include "../followup/exactA.h"
#include "extend.h"

#endif
using namespace std;
using ll=long long;
using u16=uint16_t;
#ifndef WIDTH
#define WIDTH 10
#endif
constexpr int W=WIDTH,M=1<<W;
static_assert(W==10);
constexpr int A=1,P=22; int rev[M],width[M],sh[M],thr;
vector<unsigned> to,off;vector<u16> step;vector<ll> paths;
struct Work{int n,idx,f,col;int rows[24];};
vector<Work> jobs;
void build(int idx,int n,int f,int col,int* rows){
 if(paths[idx]<20000000){
   Work w={n,idx,f,col};copy_n(rows,n,w.rows);jobs.push_back(w);return;
 }
 for(int j=off[idx];j<off[idx+1];j++){
   int z=step[j];int y=z&(M-1);if(f)y=rev[y];rows[n]=y;
   build(to[j],n+1,f^(z/M),col|y,rows);
 }
}
struct Stats{ll path=0,canon=0,filter=0,passed=0;};
inline bool canonical(int *r,int n,int c){
 int w=width[c];if(w>n || w+n>P)return false;
 if(W==11&&w<11)return false;
 int k=sh[c];
 if(k>0 && (!A||k>1))return false;
 int t=r[0]>>k,b=r[n-1]>>k;
 if(A&&w==W){return (n&1)? t<=b:t<=rev[b];}
 int s=W-w;
 if(t>b||t>(rev[t]>>s)||t>(rev[b]>>s))return false;
 for(int j=1;j<min(n,3);j++){
  if((r[j-1]>>k)!=(r[n-j]>>k)&& (r[j-1]>>k)!=(rev[r[n-j]>>k]>>s) && (r[j-1]>>k)!=(rev[r[j-1]>>k]>>s))break;
  // Exact lexicographic tie-breaking when the first rows match.
  if(j==1){
   for(int tr=1;tr<4;tr++)for(int i=0;i<n;i++){
    int a=r[i]>>k,d=r[(tr&1)?n-1-i:i]>>k;if(tr&2)d=rev[d]>>s;
    if(a<d)break;if(a>d)return false;
   }
   break;
  }
 }
 return true;
}
struct Bounds {int all,any,height,offset;};
vector<Bounds> sub;
int minw[M];
void bounds(){
 sub.resize(paths.size());
 for(int i=2;i<paths.size();i++){
   int a=M-1,b=0,h=0;
   for(int r=off[i];r<off[i+1];r++){
     auto v=sub[to[r]]; int z=step[r];int y=z&(M-1);
     a&=y|(z>=M?rev[v.all]:v.all);b|=y|(z>=M?rev[v.any]:v.any);h=max(h,v.height+1);
   }
   sub[i]={a,b,h};
 }
 for(int i=1;i<M;i++){
   int w=32-__builtin_clz(i);
   while(w<=W && (rev[i]>>(W-w))<i)w++;
   minw[i]=w;
 }
}
#ifndef MAXPATH
#define MAXPATH 63
#endif
#ifndef MINREF
#define MINREF 128
#endif
// A suffix entry stores up to five rows, column union, last row, height,
// and half-perimeter with an empty preceding row. At concatenation subtract
// the shared edges between the last prefix row and the first suffix row.
struct Tail{
 u16 row[5], col, last; uint8_t n,p;
};
static_assert(sizeof(Tail)==16);
vector<Tail>buf;
inline int delta(int y,int last){return __builtin_popcount(y&~last)+__builtin_popcount(y&~(y>>1));}
void fillcache(int idx,Tail t,int f,int p){
 if(idx==1){t.p=p;t.last=t.row[t.n-1];buf.push_back(t);return;}
 for(int j=off[idx];j<off[idx+1];j++){
  int z=step[j],y=z&(M-1);if(f)y=rev[y];
  Tail u=t;u.row[u.n++]=y;u.col|=y;fillcache(to[j],u,f^(z/M),p+delta(y,t.n?t.row[t.n-1]:0));
 }
}
// For often-used small subgraphs, materialize the exact list of continuations
// in both incoming orientations, using the same order and reflection transition.
// The reference counts select which subgraphs to cache. They never reject a path.
void cache(){
 vector<ll>ref(paths.size());ref.back()=1;
 for(int i=ref.size()-1;i>=2;--i)
  for(int j=off[i];j<off[i+1];j++)ref[to[j]]+=ref[i];
 auto yes=[&](int i){return sub[i].height<=5&&paths[i]<=MAXPATH&&ref[i]>=MINREF;};
 ll seen=1;
 for(int i=2;i<paths.size();i++)if(yes(i))seen+=2*paths[i];
 assert(seen<38500000);buf.reserve(seen);buf.push_back({});
 for(int i=2;i<paths.size();i++)if(yes(i)){
  sub[i].offset=buf.size();
  fillcache(i,{},0,0);fillcache(i,{},1,0);
 }
 assert(seen==buf.size());
}
struct Context{int t,w0,w1;};
inline Context init(int *r){return {r[0],minw[r[0]],minw[r[0]>>1]};}
__attribute__((noinline)) void run(int*r,int n,int col,int p,Stats& stat){
   ++stat.canon;
   if(n==width[col]){
     int t=0,u=0,k=sh[col];for(int j=0;j<n;j++){t|=((r[j]>>k)&1)<<j;u|=((r[j]>>(k+n-1))&1)<<j;}
     // In a 10 x 10 box both diagonal reflections preserve checkerboard phase.
     // In a narrower square a shift of zero or one permits all reflections.
     int top=r[0]>>k;
     if(top>t || top>(rev[u]>>(10-n)))return;
     if(n<10 && (top>u || top>(rev[t]>>(10-n))))return;
   }
   // p<=21 was excluded by a separate replay.
   if(p<22)return;
   if(A){
#ifdef AFILT
    if(!sweep::pass(r,n)||!exactA::pass(r,n))return;
#endif
   }else if(!bf::pass(r,n))return;
   ++stat.filter;
   if(!(A?bp::passA(r,n):bp::pass(r,n)))return;
   ++stat.passed;
   #pragma omp critical
   {cout<<"SOLUTION "<<bp::solution()<<endl;}
   return;
}
// Cheap necessary first-row comparisons. Exact tie handling follows.
inline bool feasible(int n,int c,int b,Context con){
 int w=width[c];
 int k=sh[c],a=con.t;
 if(k>1||w>n||w+n>P)return false;
 if(w==10)return a<=((n&1)?b:rev[b]);
 if(w<(k?con.w1:con.w0))return false;
 return (a>>k)<=min(b>>k,rev[b]>>(10-w-k));
}
void scan(int idx,int n,int f,int col,int*r,Stats& stat,int p,Context ctx){
 auto v=sub[idx];
 if(idx==1){
  ++stat.path;
  if(canonical(r,n,col))run(r,n,col,p,stat);
  return;
 }
 int may=col|(f?rev[v.any]:v.any),must=col|(f?rev[v.all]:v.all);
 int maxh=n+v.height,w=width[must];
 if(!(may&3)||w>maxh||w+n>21){stat.path+=paths[idx];return;}
 // Every occupied column union extends must and is contained in may.
 // For width below 10, normalized row 0 must not exceed its own reflection.
 // When may excludes column zero, only shift 1 is possible.
 if(!(may&1)){
  if(ctx.w1>maxh||ctx.w1>9){stat.path+=paths[idx];return;}
 }else if(must&1){
  if(ctx.w0>maxh&&maxh<10){stat.path+=paths[idx];return;}
 }
 if(v.offset){
  int sz=paths[idx],last=r[n-1];stat.path+=sz;
  const Tail*t=buf.data()+v.offset+sz*f;
  for(int i=0;i<sz;i++){
   const auto&b=t[i];int c=col|b.col,h=n+b.n;
   if(!feasible(h,c,b.last,ctx))continue;
   for(int j=0;j<5;j++)r[n+j]=b.row[j];
   if(width[c]==10||canonical(r,h,c))run(r,h,c,p+b.p-__builtin_popcount(b.row[0]&last),stat);
  }
  return;
 }
 for(int j=off[idx];j<off[idx+1];j++){
  int z=step[j],y=z&(M-1);if(f)y=rev[y];r[n]=y;
  scan(to[j],n+1,f^(z/M),col|y,r,stat,p+delta(y,r[n-1]),ctx);
 }
}
int main(int argc,char**argv){
 if(argc<4)return 2;
 assert(atoi(argv[1])==1&&atoi(argv[2])==22);thr=atoi(argv[3]);
 assert(A==1&&P==22&&thr>0);
#ifndef AFILT
#error Require the A filters
#endif
 double start=omp_get_wtime();
 for(int i=1;i<M;i++){sh[i]=__builtin_ctz(i);width[i]=32-__builtin_clz(i)-sh[i];
 for(int j=0;j<W;j++)rev[i]=2*rev[i]+((i>>j)&1);}
 string prefix=string("dag")+to_string(A)+"-"+to_string(P)+"-"+to_string(W);
 ifstream f(prefix,ios::binary);assert(f);
 auto read=[&](auto& x){size_t n;f.read((char*)&n,sizeof(n));x.resize(n);f.read((char*)x.data(),n*sizeof(x[0]));assert(f);};
 read(to);read(step);read(off);read(paths);
 bounds();cache();jobs.reserve(2800000);int rows[30]={};
 build(paths.size()-1,0,0,0,rows);
 int num=jobs.size();
 // Portable deterministic job order for resumption.
 mt19937 gen(1987);
 for(int i=num-1;i>0;--i)swap(jobs[i],jobs[gen()%(i+1)]);
 cerr<<"jobs "<<num<<" paths "<<paths.back()<<" after "<<omp_get_wtime()-start<<endl;
 int startjob=argc>4?atoi(argv[4]):0,endjob=argc>5?min(num,atoi(argv[5])):num;
 Stats total;int done=0;
 #pragma omp parallel for schedule(dynamic,4) num_threads(thr)
 for(int i=startjob;i<endjob;i++){
   auto &job=jobs[i];Stats st;
   assert(job.n>0&&job.n<24);
   Context ctx=init(job.rows);
   int prefix=0;
   for(int t=0;t<job.n;t++)prefix+=__builtin_popcount(job.rows[t]&~(job.rows[t]>>1))+__builtin_popcount(job.rows[t]&~(t?job.rows[t-1]:0));
   scan(job.idx,job.n,job.f,job.col,job.rows,st,prefix,ctx);assert(st.path==paths[job.idx]);
   #pragma omp critical
   {
     done++;
     total.path+=st.path;total.canon+=st.canon;total.filter+=st.filter;total.passed+=st.passed;
     if(done%1000==0||done==endjob-startjob)cerr<<done<<" of "<<endjob-startjob<<" in "<<omp_get_wtime()-start<<" paths "<<total.path<<" canonical "<<total.canon<<" filtered "<<total.filter<<" passed "<<total.passed<<endl;
   }
 }

 if(!startjob&&endjob==num)assert(total.path==paths.back());
}
