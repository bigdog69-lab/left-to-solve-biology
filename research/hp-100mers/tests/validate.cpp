#include "../ref/a06/motif.h"
#include "../ref/a06/place.h"
#include "../ref/a05/filterA.h"
#include "../ref/a05/filter.h"
#include <cstdio>
#include <iostream>
#include <set>
#include <cassert>
template<bool A>
int check(const std::string &s){
 using namespace bp;
 const char* seq=A?seqA:seqB;
 int tested=0;
 for(int phase=0;phase<8;phase++) {
   int x[101]={},y[101]={};
   int l=1000,r=-1000,t=l,b=r;
   for(int i=1;i<=100;i++){
     char d=i>1?s[i-2]:' ';
     int dx=(d=='R')-(d=='L'),dy=(d=='U')-(d=='D');
     if(phase&1)std::swap(dx,dy);
     x[i]=x[i-1]+(phase&2?-dx:dx);y[i]=y[i-1]+(phase&4?-dy:dy);
     if(seq[i]=='H'){l=std::min(l,x[i]);r=std::max(r,x[i]);t=std::min(t,y[i]);b=std::max(b,y[i]);}
   }
   if(r-l>10 || b-t>21)continue;
   int n=b-t+1,rows[22]={};
   int sh=(10-r+l);
   if((phase&2)==0)sh=0;
   for(int i=1;i<=100;i++){
     x[i]+=sh-l;y[i]-=t;
     if(seq[i]=='H')rows[y[i]]|=1<<x[i];
   }
   if(A){assert(m6::passA(rows,n));assert(af::pass(rows,n));}else{assert(bf::pass(rows,n));}
   Search<A> g; assert(g.init(rows,n));int ph=(x[1]+y[1])&1;
   if(A)assert(g.odd==ph);
   assert(g.ns[0][ph]>=2&&g.ns[0][ph^1]>=1);
   for(int k=0;k<g.count;k++){
     auto a=g.todo.op[k];int i=a.i;
     int c=ph^((i-1)&1),v=off+x[i]+stride*y[i];
     g.at[i]=v;int m=g.allowed[v];
     assert(m&a.mask);g.allowed[v]=0;
     if(a.prev){assert(dist(v,g.at[a.prev])==1);}
     else{
       int g0=g.kind(a.mask);
       auto *min=g.starts[g0][c];
       auto *lim=min+g.ns[g0][c];
       assert(std::find(min,lim,v)!=lim);
     }
     if(a.cross)assert(dist(v,g.at[a.cross])<=a.len);
     if((a.mask&(Plain|End))&&!(m&Inside))assert(--g.slip[c]>=0);
   }
   assert(!g.slip[0]&&!g.slip[1]);
   tested++;
 }
 return tested;
}
int main(){
 int k=0,a=0,b=0,score;
 std::string s;
 while(std::cin>>score>>s){
   if(s.size()!=99)continue;
   int u=0;std::set<int> seen;seen.insert(0);
   for(char c:s){
     u+=c=='U'?201:c=='D'?-201:c=='L'?-1:1;
     assert(seen.insert(u).second);
   }
   a+=check<true>(s);b+=check<false>(s);k++;
 }
 std::cout<<k<<" walks A "<<a<<" B "<<b<<"\n";
}
