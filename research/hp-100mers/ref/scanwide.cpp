#include<bits/stdc++.h>
#include<omp.h>
#include "a05/filter.h"
#include "a06/place.h"
#ifdef AFILT
#include "a05/filterA.h"
#endif
using namespace std;
using ll=long long;
using u16=uint16_t;
#ifndef WIDTH
#define WIDTH 10
#endif
constexpr int W=WIDTH,M=1<<W;
int A,P,rev[M],width[M],sh[M],thr;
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
struct Bounds {int all,any,height;};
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
// In the 11 by 11 box all K rows and columns are intervals. Q sites have
// degree two, are pairwise nonadjacent, and the two H across a straight Q
// use its two bonds. Such a Q is alone in its transverse K line.
int gap[M], span[M];
vector<unsigned> lengths;
vector<int> ends;
void wide_bounds(){
 for(int i=1;i<M;i++){
  span[i]=(1<<(32-__builtin_clz(i)))-(i&-i);gap[i]=span[i]^i;
 }
 lengths.resize(paths.size());lengths[1]=1;
 for(int i=2;i<paths.size();i++)for(int j=off[i];j<off[i+1];j++)lengths[i]|=(lengths[to[j]]<<1)&4095;
}
bool viable(int *r,int n,int idx,int f,int col){
 if(n>11||!(lengths[idx]&(1u<<(11-n))))return false;
 int prev=0,seen=0,voidcol=0;
 for(int k=0;k<n;k++){
  int y=r[k];if(!y) continue;
  if(y&(seen&~prev))return false;
  seen|=y;prev=y;voidcol|=gap[y];
  if(seen&voidcol)return false;
 }
 auto u=sub[idx];
 int may=f?rev[u.any]:u.any;
 int mask=(col|may);if(!mask||span[mask]!=M-1)return false;
 return true;
}
void scan(int idx,int n,int f,int col,int *r,Stats& stat){
 if(!viable(r,n,idx,f,col)){stat.path+=paths[idx];return;}
 if(idx==1){
   ++stat.path;
   if(!canonical(r,n,col))return;
   ++stat.canon;
   if(A){
#ifdef AFILT
    if(!af::pass(r,n))return;
#endif
   }else if(!bf::pass(r,n))return;
   ++stat.filter;
   if(!(A?bp::passA(r,n):bp::pass(r,n)))return;
   ++stat.passed;
   #pragma omp critical
   {cout<<"SOLUTION "<<bp::solution()<<endl;}
   return;
 }
 if(!A&&n&&paths[idx]>8){
   auto v=sub[idx];
   int may=col|(f?rev[v.any]:v.any),must=col|(f?rev[v.all]:v.all);
   int w=max(32-__builtin_clz(must),minw[r[0]]);
   if(!(may&1)||w>W||w>n+v.height||w>32-__builtin_clz(may)||(W==11&&!(may&(1<<(W-1))))){stat.path+=paths[idx];return;}
 }
 for(int j=off[idx];j<off[idx+1];j++){
   int z=step[j],y=z&(M-1);if(f)y=rev[y];
   r[n]=y;scan(to[j],n+1,f^(z/M),col|y,r,stat);
 }
}
int main(int argc,char**argv){
 A=atoi(argv[1]);P=atoi(argv[2]);thr=atoi(argv[3]);
 double start=omp_get_wtime();
 for(int i=1;i<M;i++){sh[i]=__builtin_ctz(i);width[i]=32-__builtin_clz(i)-sh[i];
 for(int j=0;j<W;j++)rev[i]=2*rev[i]+((i>>j)&1);}
 string prefix=string("dag")+to_string(A)+"-"+to_string(P)+"-"+to_string(W);
 ifstream f(prefix,ios::binary);assert(f);
 auto read=[&](auto& x){size_t n;f.read((char*)&n,sizeof(n));x.resize(n);f.read((char*)x.data(),n*sizeof(x[0]));assert(f);};
 read(to);read(step);read(off);read(paths);
 bounds();wide_bounds();int rows[30]={};
 build(paths.size()-1,0,0,0,rows);
 int num=jobs.size();
 shuffle(jobs.begin(),jobs.end(),mt19937(1987));
 cerr<<"jobs "<<num<<" paths "<<paths.back()<<" after "<<omp_get_wtime()-start<<endl;
 int startjob=argc>4?atoi(argv[4]):0,endjob=argc>5?min(num,atoi(argv[5])):num;
 Stats total;int done=0;
 #pragma omp parallel for schedule(dynamic,4) num_threads(thr)
 for(int i=startjob;i<endjob;i++){
   auto &job=jobs[i];Stats st;
   scan(job.idx,job.n,job.f,job.col,job.rows,st);assert(st.path==paths[job.idx]);
   #pragma omp critical
   {
     done++;
     total.path+=st.path;total.canon+=st.canon;total.filter+=st.filter;total.passed+=st.passed;
     if(done%50000==0||done==endjob-startjob)cerr<<done<<" of "<<endjob-startjob<<" in "<<omp_get_wtime()-start<<" paths "<<total.path<<" canonical "<<total.canon<<" filtered "<<total.filter<<" passed "<<total.passed<<endl;
   }
 }
 if(!startjob&&endjob==num)assert(total.path==paths.back());
}
