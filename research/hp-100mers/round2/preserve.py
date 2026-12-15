# Instrument a disposable copy of the sweep. Read extend.h and controls.cpp in this directory.
h=open("extend.h").read()
h=h.replace('namespace sweep{', '''namespace sweep{
static V target[54], trueq;
static long long tests;
static void prepare(const int* X,const int* Y,const int* q,int n) {
 if(n>14)return;
 trueq=grid(q,n);
 assert(count(trueq)==9);
 for(int i=7;i<=53;i++)target[i]=_mm256_setzero_si256();
 V prev={},p2={};
 int xx=0,yy=0;
 for(int i=7;i<=100;i++){
   int x=X[i]+2,y=Y[i];
   if(x<2)x=x&1;
   if(x>=12)x=12+(x&1);
   if(y<0)y=14+(y&1);
   if(y>=n && Y[i]>=0)y=n+((y-n)&1);
   V point=_mm256_maskz_set1_epi16(1u<<y,1<<x);
   if(i>=8)assert(any(point&near(prev)));
   if(i>=9 && xx>=2 && xx<12 && yy>=0 && yy<n)assert(!any(point&p2));
   p2=prev;prev=point;xx=x;yy=y;
   target[i<54?i:i-47]|=point;
 }
 for(int i=7;i<=53;i++)assert(count(target[i])==2);
}
static void preservation(V *d,V req){
 ++tests;
 assert(!any(req&~trueq));
 for(int i=7;i<=53;i++)assert(!any(target[i]&~d[i]));
}''')
h=h.replace(' for(int it=0;it<4;it++){',' preservation(d,req);\n for(int it=0;it<4;it++){')
h=h.replace('   RULE(25+it,true);','   preservation(d,req);\n   RULE(25+it,true);')
h=h.replace(' if(co+ce>3)return true;\n return omit(dom,H,req,O,n,x,x&~req,co,ce);',' assert(!any(req&~trueq)&&!any(trueq&~x));\n return omit(dom,H,req,O,n,x,x&~trueq,co,ce);')
open("trace.h","w").write(h)
c=open("controls.cpp").read().replace('#include "extend.h"','#include "trace.h"')
c=c.split('        {\n          using namespace exactA;')[0]
c+='''        sweep::prepare(X,Y,qs,n);
        assert(sweep::pass(rows,n));
        if(n<=14)++fast;
      }
    }
  }
  assert(sweep::tests==10LL*fast);
  std::cout<<walks<<" walks, "<<boards<<" boards, "<<fast<<" active, "<<sweep::tests<<" preserved domains, "<<distinct.size()<<" distinct boards"<<std::endl;
}
'''
open("trace.cpp","w").write(c)
