// Compile: c++ -std=c++17 -O3 triple.cpp -o triple
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;

#ifndef CUTOFF
#define CUTOFF 14
#endif
constexpr int M = CUTOFF;
constexpr int T = 2*M+2, R = T+4, W = 2*R+1, N = 2*W*W;
int vertex(int x, int y, int p) { return 2*((x+R)*W + y+R)+p; }
array<int,3> nbr[N], pos[N];
enum Tag { emptySite, fire, guard, pending, visited };
Tag state[N];
long long counts[T+1];
int low[T+1];
struct Span {
    int a=0, b=0, c=0;
    void add(int v) {
        a=max(a,pos[v][0]); b=max(b,pos[v][1]); c=max(c,pos[v][2]);
    }
    int sum() const { return a+b+c; }
};

void visit(int t, int slack, const vector<int>& wave, Span h) {
    ++counts[t];
    low[t]=min(low[t],h.sum());
    if (t==T || wave.empty()) throw runtime_error("surviving prefix");
    vector<int> next;
    for(int v:wave) for(int w:nbr[v]) if(state[w]==emptySite) {
        state[w]=pending;
        next.push_back(w);
    }

    vector<vector<int>> choices;
    vector<int> burning;
    for(int v:next) if(state[v]==pending) {
        vector<int> block{v};
        state[v]=visited;
        bool eligible=true;
        for(size_t k=0;k<block.size();++k) {
            int contacts=0;
            for(int x:nbr[block[k]]) {
                if(state[x]==fire) { ++contacts; continue; }
                if(state[x]==guard) { eligible=false; continue; }
                for(int y:nbr[x]) if(state[y]==pending) {
                    state[y]=visited;
                    block.push_back(y);
                }
            }
            if(contacts!=1) eligible=false;
        }
        if(eligible && int(block.size())<=slack+1) choices.push_back(move(block));
        else for(int w:block) { burning.push_back(w); h.add(w); }
    }

    for(int v:burning) state[v]=fire;
    auto assign=[&](auto&& self, size_t i, int left, Span H)->void {
        if(H.sum()>M) return;
        if(i==choices.size()) {
            visit(t+1,left,burning,H);
            return;
        }
        const auto& b=choices[i];
        if(int(b.size())<=left) {
            for(int v:b) state[v]=guard;
            self(self,i+1,left-int(b.size()),H);
        }
        for(int v:b) { state[v]=fire; burning.push_back(v); H.add(v); }
        self(self,i+1,left,H);
        burning.resize(burning.size()-b.size());
    };
    assign(assign,0,slack+1,h);
    for(int v:next) state[v]=emptySite;
}
int main() {
    for(int s:{1,-1}) {
        fill(begin(counts),end(counts),0);
        fill(begin(low),end(low),M+1);
        for(int x=1-R;x<R;++x) for(int y=1-R;y<R;++y) for(int p:{0,1}) {
            int v=vertex(x,y,p), d=1-2*p;
            pos[v]={-s*x,-s*y,s*(p-x-y)};
            nbr[v]={vertex(x+d,y,1-p),vertex(x,y+d,1-p),vertex(x,y,1-p)};
        }
        int root=vertex(0,0,0);
        state[root]=fire;
        visit(0,0,{root},{});
        long long total=0;
        cout<<"M="<<M<<" s="<<s<<" counts";
        for(auto n:counts){cout<<" "<<n; total+=n;}
        cout<<" total="<<total<<endl;
        cout<<"minima (M+1 for absent levels)";
        for(auto n:low) cout<<" "<<n;
        cout<<endl;
    }
}
