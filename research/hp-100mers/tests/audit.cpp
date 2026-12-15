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
 for(int b=0;b<2;b++){
  set<vector<int>> boards;
  for(int t=0;t<8;t++){
   auto H=shape(b,walk[b]);
   for(auto& [x,y]:H){if(t&1)swap(x,y);if(t&2)x=-x;if(t&4)y=-y;}
   for(int w=0;w<11;w++){
    auto base=board(H,w,0); if(*max_element(base.begin(),base.end())>=1<<(10+b))continue;
    for(int h=0;h+base.size()<=22;h++){
     auto v=board(H,w,h);
     while(v.size()<=22){boards.insert(v);v.push_back(0);}
    }
   }
  }
  int n=0;
  for(auto& r:boards){
   if(b)assert(bf::pass(r.data(),r.size()));
   assert((b?bp::pass(r.data(),r.size()):bp::passA(r.data(),r.size())));
   auto H=shape(b,bp::solution());
   int w=__builtin_ctz(accumulate(r.begin(),r.end(),0,bit_or<int>()));
   int h=find_if(r.begin(),r.end(),[](int x){return x;})-r.begin();
   auto rec=board(H,w,h);rec.resize(r.size());assert(rec==r);
   n++;
  }
  cout<<(b?"B":"A")<<" "<<n<<" passed"<<endl;
 }
}
