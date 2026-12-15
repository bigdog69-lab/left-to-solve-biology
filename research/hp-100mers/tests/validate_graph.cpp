#include <bits/stdc++.h>
using namespace std;
template<class T> vector<T> read_vec(ifstream &f){
 size_t n=0;f.read((char*)&n,sizeof(n));assert(f);
 vector<T> v(n);
 f.read((char*)v.data(),n*sizeof(T));assert(f);return v;
}
struct Node { unsigned char area,h0,minrows,maxrows,initial_flags,final_flags; };
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int A=atoi(argv[1]),P=atoi(argv[2]),W=atoi(argv[3]),M=1<<W;
 string name=getenv("PHASE2")?"../dagp":"../dag"; name=name+to_string(A)+"-"+to_string(P)+"-"+to_string(W);
 ifstream f(name, ios::binary);
 auto to=read_vec<unsigned>(f);
 auto step=read_vec<uint16_t>(f);
 auto off=read_vec<unsigned>(f);
 auto paths=read_vec<long long>(f);
 assert(f.peek()==ifstream::traits_type::eof());
 assert(off.size()==paths.size()+1&&off.back()==step.size()&&to.size()==step.size());
 assert(off[0]==0&&off[1]==1&&off[2]==1&&paths[0]==0&&paths[1]==1);
 vector<Node> v(paths.size());vector<int> appeared(M);
 int maxout=0;
 for(unsigned j=2;j<paths.size();j++){
  int lo=INT_MAX,hi=0,area=-1,h0=-1;
  __int128 cnt=0;
  int init=0,last=0;
  assert(off[j]<off[j+1]);
  maxout=max(maxout,int(off[j+1]-off[j]));
  for(unsigned k=off[j];k<off[j+1];k++){
   int y=step[k]%(1<<W),r=step[k]/(1<<W);unsigned dest=to[k];
   assert(dest>0&&dest<j&&r<=1);
   assert(appeared[y]!=int(j));appeared[y]=j;
   auto ch=v[dest];
   int a=ch.area+__builtin_popcount(y);
   int b=__builtin_popcount(y&0x555) + ((r&&!(W%2))?ch.h0:ch.area-ch.h0);
   if(area<0){area=a;h0=b;}
   assert(a==area&&b==h0);
   lo=min(lo,1+ch.minrows);hi=max(hi,1+ch.maxrows);
   cnt+=paths[dest];
   assert(y||!(ch.initial_flags&1));
   init|=y?2:1;
   last|=dest==1?(y?2:1):ch.final_flags;
  }
  assert(0<cnt&&cnt==paths[j]&&0<area&&area<=56-A&&h0<=28&&area-h0<=28&&lo>0&&hi<=P-1);
  assert(last==2);
  v[j]={(unsigned char)area,(unsigned char)h0,(unsigned char)lo,(unsigned char)hi,(unsigned char)init,(unsigned char)last};
 }
 auto root=v.back();
 assert(root.area==56-A&&root.h0==(getenv("PHASE2")?27:28)&&root.initial_flags==2);
 cout<<name<<" paths "<<paths.back()<<" #states "<<paths.size()<<" #arcs "<<to.size()-1<<" max outdegree "<<maxout<<" row range "<<int(root.minrows)<<".."<<int(root.maxrows)<<endl;
}
