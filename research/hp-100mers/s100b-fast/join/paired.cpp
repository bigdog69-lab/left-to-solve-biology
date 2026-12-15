#include "plus.hpp"
#include "canon.hh"
#include "../v2.h"
#include "../../ref/a05/filter.h"
#include "../../ref/a06/place.h"
using joinhp::Half;
#if defined(NDEBUG) || defined(TRACE) || defined(BF_RECORD) || defined(AFILT)
#error Use production settings.
#endif
ll filtered=0, canon=0;
inline void testpair(const joinhp::Top& a,const Half&p,const Half&s){
 using joinhp::rev;
 int h=p.n+s.n, b=s.row[s.n-1];
 if(a.f)b=rev[b];
 int pad=min(a.w,a.f?s.shift:10-s.shift-s.width);
 if((a.sh&&(a.f?10-s.shift-s.width:s.shift)) || abs(h-11)>1+pad || a.m<pad || a.t>b || a.t>(rev[b]>>pad))return;
 int r[24];
 joinhp::joinrows(r,p,s);
 if((a.t==b||a.t==(a.r>>pad)||a.t==(rev[b]>>pad))&&!joinhp::tied(r,h,pad))return;
 canon++;
 if(h==10-pad){
  int l=0,k=0;
  for(int i=0;i<h;i++){l|=(r[i]&1)<<i;k|=(r[i]>>(h-1))<<i;}
  if(a.t>min(min(l,k),min(rev[l],rev[k])>>pad))return;
 }
 if(!bq::pass(r,h)||!bf::pass(r,h))return;
 filtered++;
 if(bp::pass(r,h)){cout<<"SOLUTION "<<bp::solution()<<endl;exit(1);}
}

int csum(V H){
  V Q=two(H)&~H,I=four(H)&H;
  return cnt(Q&E)+(cnt(Q&~E)<<5)+(cnt(I&E)<<10)+(cnt(I&~E)<<15);
}
V revrows(V a){
 return _mm512_permutexvar_epi16(_mm512_set_epi16(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31),a);
}
struct Summ{
 V H=Z,L=~Z,Q=Z,QL=~Z,I=Z,IL=~Z;int n=0;
 void add(V a){H|=a;L&=a;V b=two(a)&~a,c=four(a)&a;Q|=b;QL&=b;I|=c;IL&=c;n++;}
 void add(const Summ &other){H|=other.H;L&=other.L;Q|=other.Q;QL&=other.QL;I|=other.I;IL&=other.IL;n+=other.n;}
};
struct Pair{
 uint64_t sig;V H;int id;
 bool operator<(const Pair &b)const{return sig<b.sig;}
};
struct Group{
 Summ sum;
 V H;int begin,end,cl;uint64_t sig;
};
struct Side{
 vector<Pair> xy;vector<Group> groups;
 void init(Half *h,int n,bool rev){
  xy.clear();groups.clear();
  xy.reserve(n);
  for(int j=0;j<n;j++){
    auto &p=h[j]; assert(p.n>0 && p.n<=15); V H=_mm512_slli_epi16(_mm512_maskz_loadu_epi16((1u<<p.n)-1,p.row),2);
    if(rev)H=revrows(H);
    int x=p.row[0],a=p.n>1?p.row[1]:0,l=(x<<1)&1023,r=x>>1;
    int t=(x&a&l&r)|(~x&(a^l^r)&~(a&l&r));
    uint64_t sig=uint64_t(x)+(t<<10)+(uint64_t(csum(H))<<20);
    xy.push_back(Pair{sig,H,j});
  }
  sort(xy.begin(),xy.end());
  for(int a=0,b;a<n;a=b){
    for(b=a+1;b<n&&xy[b].sig==xy[a].sig;b++);
    groups.emplace_back(); Group&g=groups.back();g.sig=xy[a].sig;
    g.H=xy[a].H;g.begin=a;g.end=b;g.cl=-1;
    for(int i=a;i<b;i++)g.sum.add(xy[i].H);
  }
 }
};
struct Cond{
 int key;Summ other;
};
struct Stats{
 ll t[12]={};
 void show(){
  for(auto a:t)cout<<" "<<a;cout<<endl;
 }
};
Stats totals,passA,passB,joint;
Side P,S;
struct Child{int key;Summ sum;vector<int> idx;};
struct Cut{int key;Summ sum;vector<int> groups;};
vector<vector<Child>> boxes;vector<Cut> tops;
inline V seam=_mm512_maskz_set1_epi16(1u|(1u<<31),-1);
bool ok(V H,Summ const&w,int z){
 Board b;
 b.x[0]=(z&31)-4;b.x[1]=((z>>5)&31)-4;b.s[0]=13-((z>>10)&31);b.s[1]=13-((z>>15)&31);
 b.H=H|w.H;b.L=H|w.L;
 b.Q=((two(H)&~H)|w.Q)|(seam&two(b.H)&~b.L);
 b.QL=((two(H)&~H)|w.QL)|(seam&two(b.L)&~b.H);
 b.I=((four(H)&H)|w.I)|(seam&four(b.H)&b.H);
 b.IL=((four(H)&H)|w.IL)|(seam&four(b.L)&b.L);
 return b.check();
}
joinhp::Canon C; vector<unsigned> ma; ll pre1=0,pre2=0,pre3=0;
void cb(int v,Half *p,int pn,Half *s,int sn){
 auto &a=totals.t;a[0]++;a[1]+=pn;a[2]+=sn;a[3]+=ll(pn)*sn;
 if(a[0]%100000==0)cerr<<clock()/1e6<<" CPU s "<<a[0]<<" joins "<<a[3]<<" paths "<<canon<<" canonical "<<filtered<<" placements"<<endl;
 C.init(s,sn);
 ma.assign(C.bl,0u);
 int np=0,nq=0;
 for(int i=0;i<pn;i++){
  joinhp::Top t(p[i]);
  if(t.m<0)continue;
  unsigned u=0;
  for(int j=0;j<C.bl;j++){auto q=C.blocks[j].test(t); if(j==C.bl-1&&(sn&31))q&=(1u<<(sn&31))-1;ma[j]|=q;u|=q;}
  if(u)p[np++]=p[i];
 }
 if(!np)return;
 for(int i=0;i<sn;i++)if(ma[i>>5]&(1u<<(i&31)))s[nq++]=s[i];
 pn=np;sn=nq;pre1+=pn;pre2+=sn;pre3+=ll(pn)*sn;
 P.init(p,pn,0);S.init(s,sn,1);
 auto &x=S;auto &y=P;
 boxes.clear();boxes.resize(y.groups.size());
 auto &t=passB.t;t[0]+=x.xy.size();t[1]+=x.groups.size();t[2]+=x.groups.size()*y.groups.size();
 for(auto&g:x.groups){
   tops.clear();
   for(int b=0;b<y.groups.size();b++){
    auto &h=y.groups[b];
    int z=csum(g.H|h.H),cl=0;
    while(cl<tops.size()&&tops[cl].key!=z)cl++;
    if(cl==tops.size())tops.push_back({z});
    tops[cl].sum.add(h.sum);tops[cl].groups.push_back(b);
   }
   for(auto&c:tops){
    auto &w=c.sum;
    t[3]++;t[4]+=g.sum.n;t[5]+=ll(g.sum.n)*w.n;
    for(int k=g.begin;k<g.end;k++){
     auto &r=x.xy[k];
     if(!ok(r.H,w,c.key))continue;
     t[6]++;t[7]+=w.n;
     for(int b:c.groups){
      t[8]++;
      auto &h=boxes[b];int d=0;
      while(d<h.size()&&h[d].key!=c.key)d++;
      if(d==h.size())h.push_back({c.key});
      h[d].sum.add(r.H);h[d].idx.push_back(k);
     }
    }
   }
 }
 auto &u=passA.t;u[0]+=y.xy.size();u[1]+=y.groups.size();
 for(int b=0;b<y.groups.size();b++){
   auto &g=y.groups[b];
   for(auto&c:boxes[b]){
    auto &w=c.sum;
    u[3]++;u[4]+=g.sum.n;u[5]+=ll(g.sum.n)*w.n;
    for(int k=g.begin;k<g.end;k++){
     auto &r=y.xy[k];
     if(!ok(r.H,w,c.key))continue;
     u[6]++;u[7]+=w.n;
     auto &pt=p[r.id];joinhp::Top top(pt);
     for(auto d:c.idx)testpair(top,pt,s[x.xy[d].id]);
    }
   }
 }
}
int main(){
 joinhp::each(cb,1,0,"dag0-22-10");
 cerr<<clock()/1e6<<" CPU s "<<totals.t[0]<<" joins "<<totals.t[3]<<" paths "<<canon<<" canonical "<<filtered<<" placements"<<endl;
 cerr<<"Paired paths after successive reductions "<<pre3<<" "<<passB.t[7]<<" "<<passA.t[7]<<endl;
 assert(totals.t[0]==2003441 && totals.t[1]==328912512 && totals.t[2]==319673186 && totals.t[3]==179308362334LL);
 cout<<"S100b narrow exclusion completed."<<endl;
}
