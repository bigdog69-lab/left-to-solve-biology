#include<bits/stdc++.h>
#include "../ref/a05/filter.h"
#include "../ref/a06/place.h"
using namespace std;
using XY=pair<int,int>;
const string walk[]={
"UUUUURURDDLDRRUUUURDDRRULUURRDRRURDDRDLLULLDRDRRDLLDDLULLURRULLLDDLDRRDDRRURRUURDDDRURULURRURULLDLU",
"URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU"};
vector<XY> shape(int b,string s){
 assert(s.size()==99);
 const char* seq=b?bp::seqB:bp::seqA;
 vector<XY> ret;set<XY> all;int x=0,y=0;
 for(int i=0;i<100;i++){
  assert(all.insert({x,y}).second);
  if(seq[i+1]=='H')ret.emplace_back(x,y);
  if(i<99){
   assert(string("DLRU").find(s[i])!=string::npos);
   x+=(s[i]=='R')-(s[i]=='L');y+=(s[i]=='U')-(s[i]=='D');
  }
 }
 return ret;
}
vector<int> board(vector<XY> H,int w,int h){
 int x=1000,y=1000;
 for(auto [i,j]:H)x=min(x,i),y=min(y,j);
 vector<int> r;
 for(auto [i,j]:H){
  if(i-x+w>=31)return {};
  while(r.size()<=j-y+h)r.push_back(0);
  r[j-y+h]|=1<<(i-x+w);
 }
 return r;
}

int main(){
 mt19937 g(654321);int checked=0,invalid=0;
 set<vector<int>> tested;
 for(int step=0;step<120000;step++){
  static string w=walk[1];
  if(step%180==0)w=walk[1];
  string u=w;
  if(g()%4){
   int a=g()%97,b=a+1+g()%min(99-a,12);
   if(g()%2)reverse(u.begin()+a,u.begin()+b);
   else if(b-a>=3 && u[b-1]!=u[a] &&
           ((u[a]=='D')+(u[a]=='U'))==((u[b-1]=='D')+(u[b-1]=='U')))swap(u[b-1],u[a]);
  }else u[g()%99]="DLRU"[g()%4];
  int x=0,y=0;set<XY> sites={{0,0}};bool same=false;
  for(auto d:u){
   x+=(d=='R')-(d=='L');y+=(d=='U')-(d=='D');
   if(!sites.insert({x,y}).second){same=true;break;}
  }
  if(same){invalid++;continue;}
  auto H=shape(1,u);
  auto r=board(H,0,0);
  if(r.empty()||*max_element(r.begin(),r.end())>=2048||r.size()>22)continue;
  w=u;
  if(!tested.insert(r).second)continue;
  assert(bf::pass(r.data(),r.size()));
  checked++;
 }
 assert(tested.count(board(shape(1,walk[1]),0,0)));
 cout<<checked<<" distinct altered S100b boards accepted"<<endl;
}
