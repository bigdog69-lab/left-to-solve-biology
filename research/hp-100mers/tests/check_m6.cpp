#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include "../ref/a05/filterA.h"
#include "../ref/extra/m6new.h"
using namespace std;
const string seq="PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH";
int main(){
 string line;
 int walks=0; m6::Domains dm;
 set<vector<int>> boards;
 assert(seq.size()==100);
 while(getline(cin,line)){
  if(line.size()!=102||line[2]!=' ')continue;
  string walk=line.substr(3);
  vector<pair<int,int>> h,all;
  int x=0,y=0;
  for(int i=0;i<100;i++){
   if(i){
    char c=walk[i-1]; assert(string("RULD").find(c)!=string::npos);
    x+=(c=='R')-(c=='L'); y+=(c=='U')-(c=='D');
   }
   all.emplace_back(x,y);if(seq[i]=='H')h.emplace_back(x,y);
  }
  assert((set<pair<int,int>>(all.begin(),all.end()).size()==100));
  int contacts=0;
  for(int i=0;i<100;i++)for(int j=i+2;j<100;j++)
   contacts+=seq[i]=='H'&&seq[j]=='H'&&abs(all[i].first-all[j].first)+abs(all[i].second-all[j].second)==1;
  assert(contacts==stoi(line.substr(0,2)));
  for(int sym=0;sym<8;sym++){
   auto a=h;
   int x0=100,x1=-100,y0=100,y1=-100;
   for(auto&[u,v]:a){
    if(sym&1)swap(u,v);
    if(sym&2)u=-u;if(sym&4)v=-v;
    x0=min(x0,u);x1=max(x1,u);y0=min(y0,v);y1=max(y1,v);
   }
   int w=x1-x0+1,n=y1-y0+1;
   if(n>22||w>11)continue;
   for(int dx=0;dx+w<=11;dx++){
    vector<int> r(n);
    for(auto [u,v]:a)r[v-y0]|=1<<(u-x0+dx);
    if(!boards.insert(r).second)continue;
    if(!af::pass(r.data(),n)||!m6::passA(r.data(),n,&dm)){
     cerr<<"ERROR "<<line<<" symmetry "<<sym<<" translation "<<dx<<" af "<<af::pass(r.data(),n)<<" m6 "<<m6::passA(r.data(),n,&dm)<<endl;
     return 1;
    }
    for(int i=1;i<=100;++i){
     if(!((7<=i&&i<=10)||(16<=i&&i<=27)||(32<=i&&i<=65)||(77<=i&&i<=90)||(97<=i&&i<=100)))continue;
     auto [u,v]=all[i-1];
     if(sym&1)swap(u,v);
     if(sym&2)u=-u;if(sym&4)v=-v;
     int row=(v-y0)&31, bit=u-x0+dx+2;
     assert(bit>=1&&bit<=13&& (dm.masks[i][row]&(1<<bit)));
    }
   }
  }
  ++walks;
 }
 cout<<walks<<" valid walks; "<<boards.size()<<" distinct translated/oriented boards passed both filters.\n";
}
