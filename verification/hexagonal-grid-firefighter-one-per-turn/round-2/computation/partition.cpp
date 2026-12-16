// Direct test for surplus 30. Track all partitions of each subset.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Row=array<int,6>;
using Cost=array<int,64>;
using States=map<Row,vector<Cost>>;
bool dominates(const Cost& x, const Cost& y) {
  for (int i=0;i<64;++i) if(x[i]>y[i])return false;
  return true;
}
int main(){
  int price[64]={}, corners[64]={};
  for(int j=0;j<64;++j){
    for(int i=0;i<6;++i)
      if(j>>i&1) corners[j]+=j>>((i+1)%6)&1;
    corners[j]=min(corners[j],5);
    for(int k=0;k<3;++k){
      bool hit=false;
      for(int i=0;i<6;++i) if(j>>i&1)
        hit|=i%2 ? i%3!=k : i%3==k;
      price[j]+=hit;
    }
  }
  States old;
  old[Row{}].push_back(Cost{});
  for(int t=1;t<=29;++t){
    States next;
    for(auto &[h,logs]:old)for(int m=0;m<64;++m){
      Row z{},q{};
      int surplus=-3*t;
      bool ok=true;
      for(int i=0;i<6;++i){
        z[i]=h[i]+(m>>i&1);
        surplus+=z[i];
        if((m>>i&1) && z[i]%2!=t%2)ok=false;
      }
      if(surplus>=30||!ok)continue;
      for(int i=0;i<6;++i){
        q[i]=(h[i]+(i%2==0))/2;
        if(!(m>>i&1))continue;
        int l=z[(i+5)%6],r=z[(i+1)%6];
        int width=2+l+r-z[i]+(i%2?1:-1)*(t%2)-(l%2!=t%2)-(r%2!=t%2);
        if(width<2)ok=false;
        q[i]-=width/2;
      }
      if(!ok)continue;
      Cost part{};
      for(int mask=1;mask<64;++mask) {
        part[mask]=corners[mask&m];
        for(int i=0;i<6;++i)if(mask>>i&1)part[mask]+=q[i];
        if(price[mask]+part[mask]>t){ok=false;break;}
      }
      if(!ok)continue;
      for(const auto& hist:logs){
        Cost best=part;
        bool pass=true;
        if(t>1)for(int mask=63;mask>=1;--mask) {
          for(int prev=mask;prev;prev=(prev-1)&mask)
            best[mask]=max(best[mask],hist[prev]+part[mask^prev]);
          if(price[mask]+best[mask]>t){pass=false;break;}
        }
        if(!pass)continue;
        if(__builtin_popcount(m)<=3){cout<<"unresolved turn "<<t<<"\n";return 1;}
        auto& v=next[z];
        if(any_of(v.begin(),v.end(),[&](const Cost& b){return dominates(b,best);}))continue;
        v.erase(remove_if(v.begin(),v.end(),[&](const Cost& b){return dominates(best,b);}),v.end());
        v.push_back(best);
      }
    }
    size_t count=0;for(auto &[k,v]:next)count+=v.size();
    cout<<"turn "<<t<<" states "<<count<<"\n";
    old.swap(next);
  }
  return !old.empty();
}
