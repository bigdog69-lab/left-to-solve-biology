// S100a positive controls for the general width-ten filters.
// Compile from the benchmark root with assertions enabled.
// Input: one unused score and one 99-step string per line.
#ifdef NDEBUG
#error Positive controls require assertions
#endif
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include "../followup/exactA.h"
#include "extend.h"
#include "../ref/extra/v6.h"

int main() {
  using namespace bp;
  int fast=0, score, walks=0, boards=0, degree34=0, touching=0, trials=0, e49=0, maxscore=0;
  std::string s;
  std::set<std::array<int,22>> distinct;
  while (std::cin>>score>>s) {
    assert(s.size()==99);
    ++walks;
    for (int phase=0;phase<8;phase++) {
      int x[101]={},y[101]={};
      int l=1000,r=-1000,t=l,b=r;
      std::set<std::pair<int,int>> seen;
      for(int i=1;i<=100;i++) {
        char d=i>1?s[i-2]:' ';
        int dx=(d=='R')-(d=='L'),dy=(d=='U')-(d=='D');
        assert(i==1||dx||dy);
        if(phase&1)std::swap(dx,dy);
        x[i]=x[i-1]+(phase&2?-dx:dx);
        y[i]=y[i-1]+(phase&4?-dy:dy);
        assert(seen.emplace(x[i],y[i]).second);
        if(seqA[i]=='H') {
          l=std::min(l,x[i]);r=std::max(r,x[i]);t=std::min(t,y[i]);b=std::max(b,y[i]);
        }
      }
      if(r-l>=10 || b-t>=21) continue;
      int n=b-t+1;
      for(int shift=0;shift<=1&&r-l+shift<10;shift++) {
        int X[101],Y[101],qs[22]={};
        std::array<int,22> a{};
        int* rows=a.data();
        int contacts=0;
        for(int i=1;i<=100;i++) {
          X[i]=x[i]+shift-l;Y[i]=y[i]-t;
          if(seqA[i]=='H') {
            rows[Y[i]]|=1<<X[i];
            for (int j=1;j<i-1;j++)
              if(seqA[j]=='H'&&std::abs(X[i]-X[j])+std::abs(Y[i]-Y[j])==1) ++contacts;
          }
          else if(i>1&&i<100&&seqA[i-1]=='H'&&seqA[i+1]=='H')
            qs[Y[i]]|=1<<X[i];
        }
        ++boards;
        if(contacts>=49) ++e49;
        maxscore=std::max(maxscore,contacts);
        distinct.insert(a);
        {
          using namespace exactA;
          V H=pack(rows,n),Xall,E,forced,Qtrue=pack(qs,n);
          assert(cnt(Qtrue)==9);
          {
            assert(sweep::pass(rows,n));
            if(n<=14) ++fast;
          }
          assert(initial(rows,n,H,Xall,E,forced,false));
          assert(!any(Qtrue&~Xall) && !any(forced&~Qtrue));
          assert(initial(rows,n,H,Qtrue,E,forced,true));
          assert(exactA::pass(rows,n));
          degree34+=any(Qtrue&three(left(H),right(H),above(H),below(H)));
          touching+=any(Qtrue&near(Qtrue));
          trials+=cnt(Xall)<=14;
        }
        Search<true> g;
        assert(m6::passA(rows,n,&g.dom));
        assert(g.init(rows,n));
        int ph=(X[1]+Y[1])&1;
        assert(g.odd==ph);
        assert(g.ns[0][ph]>=2&&g.ns[0][ph^1]>=1);
        for(int k=0;k<g.count;k++) {
          auto op=g.todo.op[k];int i=op.i;
          int c=ph^((i-1)&1),v=off+X[i]+stride*Y[i];
          assert(g.dom.masks[i][Y[i]&31] & (1<<(X[i]+2)));
          g.at[i]=v;int m=g.allowed[v];
          assert(m&op.mask);g.allowed[v]=0;
          if(op.prev) {assert(dist(v,g.at[op.prev])==1);}
          else {
            int g0=g.kind(op.mask);
            auto *lo=g.starts[g0][c];
            auto *hi=lo+g.ns[g0][c];
            assert(std::find(lo,hi,v)!=hi);
          }
          if(op.cross)assert(dist(v,g.at[op.cross])<=op.len);
          if((op.mask&(Plain|End))&&!(m&Inside))assert(--g.slip[c]>=0);
        }
        assert(!g.slip[0]&&!g.slip[1]);
        assert(g.complete());
      }
    }
  }
  std::cout<<walks<<" walks, "<<boards<<" orientations and shifts, "<<distinct.size()
           <<" distinct H masks, "<<degree34<<" degree >=3 Q, "<<touching<<" adjacent Q, "
           <<trials<<" exact Q branching, max contacts "<<maxscore<<", "<<e49<<" at least 49\n";
  assert(boards>0);
  std::cout<<fast<<" short sweep controls\n";
}
