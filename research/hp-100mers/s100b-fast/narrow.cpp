#include<bits/stdc++.h>
#include<omp.h>
#include "../ref/a05/filter.h"
#include "../ref/a06/place.h"
#include "v2.h"
using namespace std;
using ll=long long;
using u16=uint16_t;
using u64=uint64_t;
#if defined(NDEBUG) || defined(TRACE) || defined(BF_RECORD) || defined(AFILT)
#error Use the production settings with assertions enabled.
#endif
constexpr int W=10,M=1<<W;
int rev[M],width[M],minw[M],thr;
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
inline bool ties(int*r,int n,int w){
 for(int tr=1;tr<4;tr++)for(int i=0;i<n;i++){
   int a=r[i],d=r[(tr&1)?n-1-i:i];if(tr&2)d=rev[d]>>(W-w);
   if(a<d)break;
   if(a>d)return false;
 }
 return true;
}
__attribute__((noinline)) void check(int*r,int n,int w,int b,Stats& st){
 int t=r[0];
 if(t==b||t==(rev[b]>>(W-w))||t==(rev[t]>>(W-w))){
   if(!ties(r,n,w))return;
 }
 ++st.canon;
 if(n==w){
  int a=0,c=0;
  for(int i=0;i<n;i++){a|=(r[i]&1)<<i;c|=(r[i]>>(n-1))<<i;}
  if(t>min(min(a,c),min(rev[a],rev[c])>>(10-n)))return;
 }
 if(!bq::pass(r,n)||!bf::pass(r,n))return;
 ++st.filter;
 if(!bp::pass(r,n))return;
 ++st.passed;
 #pragma omp critical
 {cout<<"SOLUTION "<<bp::solution()<<endl;}
}
struct Bounds{u16 always,maybe,mx; uint8_t lo,hi;unsigned cache;};
vector<Bounds> sub;
#ifndef CUT
#define CUT 128
#endif
#ifndef MINF
#define MINF 256
#endif
struct Tail{u16 r[6],c,n;};
vector<Tail> pool;
int lim(int y){return min(rev[y],y);}
void fillcache(int v,int f,Tail b){
 if(v==1){pool.push_back(b);return;}
 for(int j=off[v];j<off[v+1];j++){
  int z=step[j],y=z%M; if(f)y=rev[y];
  auto a=b;a.r[a.n++]=y;a.c|=y;fillcache(to[j],f^(z/M),a);
 }
}
void bounds(){
 sub.resize(paths.size());
 vector<ll> in(paths.size());in.back()=1;
 for(int i=paths.size()-1;i>=2;i--)for(int j=off[i];j<off[i+1];j++)in[to[j]]+=in[i];
 for(int i=2;i<paths.size();i++){
   int a=M-1,b=0,h=0,l=24,w=0;
   for(int r=off[i];r<off[i+1];r++){
     auto v=sub[to[r]];int z=step[r],y=z%M;
     a&=y|(z>=M?rev[v.always]:v.always);b|=y|(z>=M?rev[v.maybe]:v.maybe);
     h=max(h,v.hi+1);l=min(l,v.lo+1);w=max(w,to[r]==1?lim(y):v.mx);
   }
   sub[i]={(u16)a,(u16)b,(u16)w,(uint8_t)l,(uint8_t)h,0};
 }
 vector<int> freq(paths.size());
 auto cached=[&](int i){return paths[i]<=CUT&&in[i]>=MINF&&sub[i].hi<=6;};
 for(int i=2;i<paths.size();i++)if(!cached(i))for(int j=off[i];j<off[i+1];j++)freq[to[j]]=1;
 ll num=1;for(int i=2;i<paths.size();i++)if(freq[i]&&cached(i))num+=2*paths[i];
 cerr<<"cache "<<num*16/1e6<<" MB"<<endl;
 pool.reserve(num);pool.push_back({});
 for(int i=2;i<paths.size();i++)if(freq[i]&&cached(i)){
  sub[i].cache=pool.size();
  for(int f=0;f<2;f++) {
   auto m=pool.size();fillcache(i,f,{});assert(pool.size()==m+paths[i]);
  }
 }
 for(int i=1;i<M;i++){
   int w=width[i];while(w<=W&&(rev[i]>>(W-w))<i)w++;minw[i]=w;
 }
}
struct Context{int t,mi;};
inline void leaf(int n,int col,int b,int*r,Context x,Stats& st){
 int w=width[col]; if(!(col&1)||w<x.mi||w>n||w+n>22||x.t>b||x.t>(rev[b]>>(W-w)))return;
 check(r,n,w,b,st);
}
void scan(int idx,int n,int f,int col,int*r,Context x,Stats& st){
 auto v=sub[idx];
 st.path+=paths[idx];
 if(idx==1){leaf(n,col,r[n-1],r,x,st);return;}
 if(x.t>v.mx)return;
 int may=col|(f?rev[v.maybe]:v.maybe);
 int must=col|(f?rev[v.always]:v.always);
 int w=max(width[must],x.mi),ma=min({width[may],n+v.hi,22-n-v.lo});
 if(!(may&1)||w>ma)return;
 if(v.cache){
  const auto*t=pool.data()+v.cache+paths[idx]*f;
  for(int i=0;i<paths[idx];i++){
   const auto&z=t[i];int c=col|z.c,h=n+z.n,k=width[c],b=z.r[z.n-1];
   if(!(c&1)||k<x.mi||k>h||k+h>22||x.t>b||x.t>(rev[b]>>(W-k)))continue;
   for(int j=0;j<6;j++)r[n+j]=z.r[j];
   check(r,h,k,b,st);
  }return;
 }
 st.path-=paths[idx];
 for(int j=off[idx];j<off[idx+1];j++){
   int z=step[j],y=z%M;if(f)y=rev[y];
   r[n]=y;scan(to[j],n+1,f^(z/M),col|y,r,x,st);
 }
}
int main(int argc,char**argv){
 assert(argc==4);
 assert(atoi(argv[1])==0&&atoi(argv[2])==22);thr=atoi(argv[3]);
 double start=omp_get_wtime();
 for(int i=1;i<M;i++){width[i]=32-__builtin_clz(i);
 for(int j=0;j<W;j++)rev[i]=2*rev[i]+((i>>j)&1);}
 string prefix="dag0-22-10";
 ifstream f(prefix,ios::binary);assert(f);
 auto read=[&](auto& x){size_t n;f.read((char*)&n,sizeof(n));x.resize(n);f.read((char*)x.data(),n*sizeof(x[0]));assert(f);};
 read(to);read(step);read(off);read(paths);
 bounds();int rows[30]={};
 build(paths.size()-1,0,0,0,rows);
 int num=jobs.size();
 shuffle(jobs.begin(),jobs.end(),mt19937(1987));
 cerr<<"jobs "<<num<<" paths "<<paths.back()<<" after "<<omp_get_wtime()-start<<endl;
 int startjob=0,endjob=num;
 Stats total;int done=0;
 #pragma omp parallel for schedule(dynamic,4) num_threads(thr)
 for(int i=startjob;i<endjob;i++){
   auto &job=jobs[i];Stats st;
   scan(job.idx,job.n,job.f,job.col,job.rows,{job.rows[0],minw[job.rows[0]]},st);assert(st.path==paths[job.idx]);
   #pragma omp critical
   {
     done++;
     total.path+=st.path;total.canon+=st.canon;total.filter+=st.filter;total.passed+=st.passed;
     if(done%25000==0||done==endjob-startjob)cerr<<done<<" of "<<endjob-startjob<<" in "<<omp_get_wtime()-start<<" paths "<<total.path<<" canonical "<<total.canon<<" filtered "<<total.filter<<" passed "<<total.passed<<endl;
   }
 }
 assert(total.path==179308362334LL && total.path==paths.back() && total.canon==18310655164LL);
 if(total.passed)return 1;
}
