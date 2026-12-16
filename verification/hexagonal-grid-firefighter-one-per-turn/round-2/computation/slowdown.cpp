// First slowdown on the hexagonal grid, using the projection inequalities.
// Compile with g++ -O3 -std=c++17 slowdown.cpp -o slowdown
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <stdexcept>
#include <utility>
using namespace std;

#ifndef TARGET
#define TARGET 72
#endif
constexpr int K=TARGET;
static_assert(5<=K && K<=90);
using H=array<int8_t,6>;
using B=array<int8_t,64>;
using Upper=array<int16_t,64>;
using Map=unordered_map<uint64_t,vector<B>>;
using Edges=unordered_map<uint64_t,uint64_t>;
int inv[6][64],cv[64],edge[64],tot[64],pm[6][64],qr[6][6],first[64];
void init(){
  for(int S=0;S<64;S++){
    int mask=0;
    for(int i=0;i<6;i++)if(S>>i&1){
      mask|=(1<<(i%3))^(i%2?7:0);
      edge[S]+=(S>>((i+1)%6))&1;
      tot[S]++;
      first[S]=i;
    }
    cv[S]=__builtin_popcount(mask);
    edge[S]=min(5,edge[S]);
    for(int r=0;r<6;r++){
      for(int i=0;i<6;i++){
        int j=qr[r][i]=(6+2*(r/2)+(r%2?-i:i))%6;
        pm[r][S]|=((S>>i)&1)<<j;
      }
    }
  }
  for(int r=0;r<6;r++){
    for(int I=0;I<64;I++)inv[r][pm[r][I]]=I;
    for(int I=0;I<64;I++){
      int J=pm[r][I];
      if(inv[r][J]!=I || edge[I]!=edge[J] || cv[I]!=cv[J])throw logic_error("invalid symmetry");
    }
  }
}

// A coordinate permutation puts the heights in lexicographic order.
// pm[r] sends subsets in the new frame to subsets in the old frame.
uint64_t encode(const H& h,int& r){
  uint64_t best=~uint64_t(0);
  for(int k=0;k<6;k++){
    uint64_t v=0;
    for(int i=0;i<6;i++)v=(v<<7)|h[qr[k][i]];
    if(v<best){best=v;r=k;}
  }
  return best;
}
H decode(uint64_t id){
  H h{};
  for(int i=5;i>=0;i--){h[i]=id&127;id>>=7;}
  return h;
}
template<class T,class U> bool le(const T& b,const U& c){
  for(int j=0;j<64;j++)if(b[j]>c[j])return false;
  return true;
}
void add(vector<B>& v,const B& b){
  for(const auto& u:v)if(le(u,b))return;
  v.erase(remove_if(v.begin(),v.end(),[&](const auto& u){return le(b,u);}),v.end());
  v.push_back(b);
}
// base[S] is a lower bound on sum b_i(previous height) minus the union size.
struct Step{
  H w{};
  Upper base{};
  uint64_t key;
  int r=0;
  bool init(int t,const H& h,int m){
    int surplus=-3*t;
    for(int i=0;i<6;i++){
      w[i]=h[i]+(m>>i&1);
      surplus+=w[i];
    }
    if(surplus>=K) return false;
    int q[6]{};
    for(int i=0;i<6;i++){
      int l=w[(i+5)%6],r=w[(i+1)%6],p=t%2;
      int a=(h[i]+1-(i%2))/2;
      if(m>>i&1){
        q[i]=(2*w[i]-l-r-2-2*(i%2)+(l%2!=p)+(r%2!=p))/2;
        if(q[i]>=a)return false;
      }else q[i]=a;
    }
    int sum[64]{};
    for(int S=1;S<64;S++){
      int i=first[S];
      sum[S]=sum[S^(1<<i)]+q[i];
      int v=sum[S]+edge[S&m];
      if(v+cv[S]>t)return false;
      if(v< -1024 || v>1024)throw logic_error("base out of range");
      base[S]=v;
    }
    key=encode(w,r);
    return true;
  }
  // The lower estimate can keep J moving and stop any disjoint S.
  bool propagate(const B& a,int t,B& b)const{
    for(int S=0;S<64;S++)if(base[S]+a[S]>t)return false;
    for(int I=0;I<64;I++){
      int J=pm[r][I],v=a[J];
      for(int S=63^J;S;S=(S-1)&(63^J))v=max(v,base[S]+a[J|S]);
      if(v>125 || v<0)throw logic_error("score out of range");
      b[I]=v;
    }
    return true;
  }
};
Edges arc[K+1];
// Retain the forward table in flat arrays until its reverse pass.
struct Record{uint64_t key,mask; size_t count;};
vector<Record> records[K+1];
vector<B> lower[K+1];
unordered_map<uint64_t,vector<Upper>> rev[K+1];
void build(Map& prev,int t){
  Map next;
  long weak=0,count=0;
  size_t capacity=0;
  for(auto &kv:prev)capacity+=kv.second.size();
  lower[t].reserve(capacity);
  records[t].reserve(prev.size());
  for(auto &[id,v]:prev){
    H h=decode(id);
    int can=0;
    for(int i=0;i<6;i++)if(h[i]%2!=t%2)can|=1<<i;
    uint64_t mask=0;
    for(int m=can;;m=(m-1)&can){
      Step step;
      if(step.init(t,h,m)){
        vector<B>* out=nullptr;
        for(auto &b:v){
          B child;
          if(!step.propagate(b,t,child))continue;
          mask|=uint64_t(1)<<m;
          if(tot[m]<4){weak++;break;}
          if(!out)out=&next[step.key];
          add(*out,child);
        }
      }
      if(!m)break;
    }
    if(mask){
      records[t].push_back({id,mask,v.size()});
      lower[t].insert(lower[t].end(),v.begin(),v.end());
    }
  }
  for(auto& [id,v]:next)count+=v.size();
  cout<<"turn "<<t<<" states "<<count<<" groups "<<next.size()<<" terminals "<<weak<<endl;
  prev.swap(next);

}

void add_upper(vector<Upper>& v,const Upper& b){
  for(const auto& u:v)if(le(b,u))return;
  v.erase(remove_if(v.begin(),v.end(),[&](const auto& u){return le(u,b);}),v.end());
  v.push_back(b);
}
// Pull the budget and every viable successor ceiling back to the preceding turn.
void back(){
  for(int t=K-1;t>=1;t--){
    long nq=0,nv=0;
    size_t offset=0;
    for(const auto &rec:records[t]){
      auto id=rec.key;
      H h=decode(id);
      vector<Upper> keep;
      uint64_t mask=0;
      for(uint64_t z=rec.mask;z;z&=z-1){
        int m=__builtin_ctzll(z);
        Step step;
        if(!step.init(t,h,m))throw logic_error("lost edge");
        auto emit=[&](const Upper* child){
          Upper u;
          for(int R=0;R<64;R++){
            int v=t-step.base[R];
            if(child){
              for(int S=R;;S=(S-1)&R){
                v=min(v,(*child)[inv[step.r][R^S]]-step.base[S]);
                if(!S)break;
              }
            }
            if(v<cv[R])return;
            if(v>2048)throw logic_error("reverse score out of range");
            u[R]=v;
          }
          for(size_t j=offset;j<offset+rec.count;j++)if(le(lower[t].at(j),u)){
            mask|=uint64_t(1)<<m;
            add_upper(keep,u);
            return;
          }
        };
        if(tot[m]<4)emit(nullptr);
        else{
          auto k=rev[t+1].find(step.key);
          if(k!=rev[t+1].end())for(auto &c:k->second)emit(&c);
        }
      }
      offset+=rec.count;
      if(mask){
        arc[t].emplace(id,mask);nq+=__builtin_popcountll(mask);
        nv+=keep.size();rev[t].emplace(id,move(keep));
      }
    }
    cout<<"back "<<t<<" groups "<<arc[t].size()<<" transitions "<<nq<<" vectors "<<nv<<endl;
    if(offset!=lower[t].size())throw logic_error("lost lower bounds");
    vector<B>().swap(lower[t]);
    vector<Record>().swap(records[t]);
  }
}
// The remaining histories are checked by traversing the actual honeycomb.
constexpr int R=K+5,W=2*R+1,N=2*W*W;
using Frame=array<int,6>;
Frame pos[N];
int nbr[N][3];
int vertex(int x,int y,int p){
  if(x< -R || x>R || y< -R || y>R || (p!=0 && p!=1))throw logic_error("grid overrun");
  return 2*((x+R)*W+y+R)+p;
}
enum Color { freeSite,fire,guard,pending,visited };
Color state[N];
uint64_t counts[K+1],tested[K+1],spent=0;
// hist[M] after the subset transform counts burning sites with incidence contained in M.
bool feasible(const H& prev,const Frame& old,const Frame& row,
              const vector<int>& burning,int guards,const vector<Upper>& options){
  int hist[64]{},sum[64]{};
  for(int v:burning){
    int s=0;
    for(int i=0;i<6;i++)if(pos[v][row[i]]>prev[old[i]])s|=1<<i;
    hist[s]++;
  }
  int all=burning.size();
  for(int i=0;i<6;i++)for(int S=0;S<64;S++)if(S>>i&1)hist[S]+=hist[S^(1<<i)];
  for(int S=1;S<64;S++){
    int i=first[S];
    sum[S]=sum[S^(1<<i)]+(prev[old[i]]+1-(i%2))/2;
  }
  for(auto &a:options){
    bool ok=true;
    for(int S=0;S<64;S++){
      if(guards+all-hist[63^S]-sum[S]>a[S]){ok=false;break;}
    }
    if(ok)return true;
  }
  return false;
}
void visit(int t,const H& h,const Frame& frame,int slack,const vector<int>& wave,uint64_t id){
  if(t>=K)throw logic_error("horizon overrun");
  ++counts[t];
  if(++spent%1000000==0)cout<<"nodes "<<spent<<" depth "<<t<<endl;
  auto found=arc[t].find(id);
  if(found==arc[t].end())return;
  uint64_t allowed=found->second;
  vector<int> near;
  for(int v:wave)for(int w:nbr[v])if(state[w]==freeSite){state[w]=pending;near.push_back(w);}
  vector<vector<int>> choices;
  vector<int> burning;
  int mandatory=0;
  auto rises=[&](int v){
    int mask=0;
    for(int i=0;i<6;i++)if(pos[v][frame[i]]>h[i])mask|=1<<i;
    return mask;
  };
  for(int v:near)if(state[v]==pending){
    vector<int> part{v};
    state[v]=visited;
    bool eligible=true;
    // All newly exposed sites sharing an exterior neighbor have the same status.
    for(size_t i=0;i<part.size();i++){
      int contacts=0;
      for(int x:nbr[part[i]]){
        if(state[x]==fire){contacts++;continue;}
        if(state[x]==guard){eligible=false;continue;}
        for(int y:nbr[x])if(state[y]==pending){state[y]=visited;part.push_back(y);}
      }
      if(contacts!=1)eligible=false;
    }
    if(eligible && int(part.size())<=slack+1)choices.push_back(move(part));
    else for(int w:part){burning.push_back(w);mandatory|=rises(w);}
  }
  for(int w:burning)state[w]=fire;
  vector<int> moves;
  for(auto &part:choices){
    int m=0;
    for(int w:part)m|=rises(w);
    moves.push_back(m);
  }
  auto branch=[&](auto&& self,size_t i,int left,int m)->void{
    if(i==choices.size()){
      if(!(allowed>>m&1))return;
      ++tested[t];
      Step a;
      if(!a.init(t,h,m))throw logic_error("invalid transition");
      if(tot[m]<4)throw runtime_error("surviving first slowdown");
      Frame next{},perm{};
      for(int j=0;j<6;j++){
        perm[j]=qr[a.r][j];
        next[j]=frame[perm[j]];
      }
      auto canonical=decode(a.key);
      for(int j=0;j<6;j++)if(canonical[j]!=a.w[perm[j]])throw logic_error("invalid frame");
      if(!feasible(h,perm,next,burning,t-left,rev[t+1].at(a.key)))return;
      visit(t+1,canonical,next,left,burning,a.key);
      return;
    }
    const auto& b=choices[i];
    if(int(b.size())<=left){
      for(int w:b)state[w]=guard;
      self(self,i+1,left-int(b.size()),m);
    }
    for(int w:b){state[w]=fire;burning.push_back(w);}
    self(self,i+1,left,m|moves[i]);
    burning.resize(burning.size()-b.size());
  };
  branch(branch,0,slack+1,mandatory);
  for(int w:near)state[w]=freeSite;
}
void verify(){
  for(int x=1-R;x<R;x++)for(int y=1-R;y<R;y++)for(int p:{0,1}){
    int v=vertex(x,y,p),d=1-2*p;
    nbr[v][0]=vertex(x+d,y,1-p);nbr[v][1]=vertex(x,y+d,1-p);nbr[v][2]=vertex(x,y,1-p);
    pos[v]={2*x-p,p-2*y,p-2*x-2*y,p-2*x,2*y-p,2*x+2*y-p};
  }
  int o=vertex(0,0,0);
  state[o]=fire;
  visit(1,{},Frame{0,1,2,3,4,5},0,{o},0);
  cout<<"nodes "<<spent<<endl;
  for(int i=1;i<=K;i++)if(counts[i])cout<<"exact "<<i<<" prefixes "<<counts[i]<<" tested "<<tested[i]<<endl;
  cout<<"verified surplus "<<K<<endl;
}

int main(){
  init();
  Map prev;
  B initb{};
  for(int i=0;i<64;i++)initb[i]=cv[i];
  prev[0].push_back(initb);
  for(int t=1;t<K;t++)build(prev,t);
  if(!prev.empty())throw logic_error("insufficient initial growth");
  back();
  verify();
}
