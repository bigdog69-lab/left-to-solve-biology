// S100b role and projection controls. Compile with -O3 -march=native -std=gnu++17.
#ifdef NDEBUG
#error Controls require assertions
#endif
#include <bits/stdc++.h>
#ifndef HEADER
#define HEADER "v2.h"
#endif
#include HEADER
using namespace std;
static constexpr char seq[]=" PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH";
const string seed="URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU";
int best=0,walks=0,active=0,exterior=0;
set<vector<int>> distinct;
bool trywalk(string s){
 int X[101]={},Y[101]={},score=0;
 assert(s.size()==99&&strlen(seq)==101);
 bool occupied[201][201]={};
 occupied[100][100]=true;
 for(int i=2;i<=100;i++){
  auto c=s[i-2];assert(c=='U'||c=='D'||c=='L'||c=='R');
  X[i]=X[i-1]+(c=='R')-(c=='L');Y[i]=Y[i-1]+(c=='U')-(c=='D');
  auto &o=occupied[100+X[i]][100+Y[i]];if(o)return false;o=true;
 }
 for(int i=1;i<=100;i++)if(seq[i]=='H')for(int j=1;j<i-1;j++)if(seq[j]=='H'&&abs(X[i]-X[j])+abs(Y[i]-Y[j])==1)score++;
 if(s==seed)assert(score==50);
 best=max(best,score);walks++;
 for(int flip=0;flip<8;flip++){
   int l=1000,t=1000,r=-1000,b=-1000,x[101],y[101];
   for(int i=1;i<=100;i++){
     x[i]=(flip&1?Y[i]:X[i])*(flip&2?-1:1);
     y[i]=(flip&1?X[i]:Y[i])*(flip&4?-1:1);
     if(seq[i]=='H'){l=min(l,x[i]);r=max(r,x[i]);t=min(t,y[i]);b=max(b,y[i]);}
   }
   int w=r-l+1,n=b-t+1;
   if(w>11||n>14)continue;
   for(int shift=0;shift<=11-w;shift++){
    int rows[16]={}; bool far=false;
    for(int i=1;i<=100;i++){
      int a=x[i]-l+shift,e=y[i]-t;
      if(seq[i]=='H')rows[e]|=1<<a;
      if(i>=4&&(a < -2||a>12||e < -2||e>n+1))far=true;
#ifdef CHECK_DOM
      a+=2;if(a<2)a&=1;if(a>=13)a=13+((a-13)&1);
      if(e<0)e=14+((e+2)&1);else if(e>=n)e=n+((e-n)&1);
      bq::actual[i]=_mm256_maskz_set1_epi16(1u<<e,1u<<a);
#endif
    }
    active++;exterior+=far;
    distinct.emplace(rows,rows+n);
    assert(bq::pass(rows,n));
   }
 }
 return true;
}
int main(){
 mt19937 g(654321);
 string w=seed;
 assert(trywalk(w));
 for(int trial=0;trial<60000;trial++){
  if(trial%80==0)w=seed;
  string u=w;
  if(g()%4){
   int a=g()%97,b=a+1+g()%min(99-a,12);
   if(g()%2)reverse(u.begin()+a,u.begin()+b);
   else if(b-a>=3&&u[b-1]!=u[a]&&((u[a]=='D')+(u[a]=='U'))==((u[b-1]=='D')+(u[b-1]=='U')))swap(u[a],u[b-1]);
  }else u[g()%99]="DLRU"[g()%4];
  if(trywalk(u))w=u;
 }
 cout<<walks<<" walk visits, "<<active<<" active cases, "<<exterior<<" with remote P, "<<distinct.size()<<" distinct H boards, best "<<best<<endl;
}
