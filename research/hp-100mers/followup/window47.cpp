// Exact feasibility test for a higher-contact replacement of one contiguous window.
// Compile using g++ -march=native -O3 -std=c++17 perimeter.cpp -o perimeter
// ./perimeter <window length> [first zero-based start] [last zero-based start] [goal]
#include <bits/stdc++.h>
using namespace std;
constexpr int N=100,D[]={1,-1,256,-256};
string dir="RLUD";
string seq="PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH";
string start="URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU";
int h[N+1],pos[N],baseline[N],grid[65536],goal=51;
long long nodes;
// In a row or column, erase all unassigned cells and count the runs of H.
// Adding a letter between two consecutive retained letters can never decrease
// the number of runs. Its increment is 1 for H with no H neighbors, or P
// between two H neighbors. Sum over all rows and columns to bound p(H).
struct Line{
 uint64_t occ,hyd;
 int insert(int a,int v){
  uint64_t bit=1ULL<<a, low=occ&(bit-1), high=occ&~(bit-1);
  bool l=low&&((1ULL<<(63-__builtin_clzll(low)))&hyd);
  bool r=((high&-high)&hyd);
  occ|=bit;
  if(v)hyd|=bit;
  return v?(!l&&!r):(l&&r);
 }
 void erase(int a){uint64_t mask=~(1ULL<<a);occ&=mask;hyd&=mask;}
};
Line column[64],row[64];int perim;
void insertCell(int p,int i){
 int x=p%256-96, y=p/256-96;
 if(unsigned(x)>=64||unsigned(y)>=64)return;
 perim+=row[y].insert(x,h[i])+column[x].insert(y,h[i]);
}
void eraseCell(int p,int saved){
 int x=p%256-96,y=p/256-96;
 if(unsigned(x)>=64||unsigned(y)>=64)return;
 row[y].erase(x);column[x].erase(y);perim=saved;
}
int rem[N+1],miss[2],total[2],HH[N],succ[N+1][2];
int dist(int p,int q){
 int d=p-q, x=int8_t(d); return abs(x)+abs((d-x)/256);
}
void check(int f){
 string s; int score=0;
 for(int i=0;i<N;i++){
  assert(grid[pos[i]]==i);
  if(i){
   int d=pos[i]-pos[i-1];
   assert(dist(pos[i],pos[i-1])==1);
   s+=dir[find(D,D+4,d)-D];
  }
  if(h[i])for(int j=0;j<i-1;j++)if(h[j]&&dist(pos[i],pos[j])==1)score++;
 }
 assert(score==f); if(f>=goal) {cout<<"FOUND "<<score<<" "<<s<<endl;exit(0);}
}
// Settled H residues have 2 nonconsecutive directions (3 at index 99).
// At most the remaining H sites of the other color can fill their reachable openings.
bool feasible(int l,int r){
 int slack[]={total[0]-goal-miss[0],total[1]-goal-miss[1]};
 int a=l==0?-100:pos[l-1],b=r==99?-100:pos[r+1];
 int begin=l,end=r;
 for(int i=0;i<N;i++){
  if(i==l){i=r;continue;}
  if(!h[i]||!HH[i])continue; // HH[i] openings, each not yet blocked or scored
  int n=0;
  for(int d:D){
   int p=pos[i]+d;
   if(grid[p]!=N)continue;
   // Any possible contact must fit the residual distance from both endpoints,
   // have the right parity and be nonconsecutive with i.
   int low=(a<0?begin:begin-1+dist(a,p)), high=(b<0?end:end+1-dist(b,p));
   if(i==begin-1) low=max(low,begin+2);
   if(i==end+1) high=min(high,end-2);
   if(low<=high&&succ[low][1-(i&1)]<=high)n++;
   if(n>=HH[i])break;
  }
  if((slack[i&1]-=HH[i]-n)<0)return false;
 }
 return true;
}
bool leftside[N][N];
void dfs(int l,int r,int f){
 nodes++;
 if(l>r){if(f>=goal)check(f);return;}
 if(f+rem[r+1]-rem[l]<goal)return;
 if(((r-l)%4==0||r-l<5)&&!feasible(l,r))return;
 bool left=leftside[l][r];
 int i=left?l:r;
 int q=pos[left?i-1:i+1];
 for(int d:D){
  int p=q+d;
  if(grid[p]!=N)continue;
  if(l&&r!=N-1&&dist(p,pos[left?r+1:l-1])>r-l+1)continue;
  int saved=perim;
  // Outside the 64x64 box we omit the update. Deleting any assigned
  // H or P from the row and column strings can only lower the bound.
  insertCell(p,i);
  if(perim>73-goal){eraseCell(p,saved);continue;}
  int score=f;
  int count=0,adj[4];
  HH[i]=h[i]*(2+(i==99));
  for(int e:D){
   int j=grid[p+e];if(j==N||abs(i-j)==1)continue;
   if(h[j]){HH[j]--;adj[count++]=j;}
   if(h[i])HH[i]--;
   if(h[i]&&h[j])score++;
   else if(h[i])miss[i&1]++;
   else if(h[j])miss[j&1]++;
  }
  if(miss[0]<=total[0]-goal&&miss[1]<=total[1]-goal){
   grid[p]=i;pos[i]=p;
   dfs(l+left,r-!left,score);
   grid[p]=N;
  }
  eraseCell(p,saved);
  for(int k=0;k<count;k++)HH[adj[k]]++;
  if(h[i])miss[i&1]-=2+(i==99)-HH[i]-(score-f);
  else miss[1-(i&1)]-=count;
 }
}
int main(int argc,char**argv){
 int width=argc>1?atoi(argv[1]):20;
 int first=argc>2?atoi(argv[2]):0;
 int last=argc>3?atoi(argv[3]):N-width;
 if(argc>4)goal=atoi(argv[4]);
 assert(width>=1&&width<N&&first>=0&&first<=last&&last<=N-width);
 assert(width<=96&&(goal==50||goal==51));
 baseline[0]=0x8080-7-2*256;
 for(int i=0;i<N;i++){
  h[i]=seq[i]=='H';int cap=h[i]*(2+(i==99)); total[i&1]+=cap;
  rem[i+1]=rem[i]+cap;
  if(i)baseline[i]=baseline[i-1]+D[dir.find(start[i-1])];
 }
 for(int p=0;p<2;p++){succ[N][p]=N;for(int i=N-1;i>=0;i--)succ[i][p]=h[i]&&(i&1)==p?i:succ[i+1][p];}
 for(int i=0;i<N;i++)for(int j=i;j<N;j++){
  int cost=0;for(int k=0;k<min(8,j-i+1);k++)cost+=((h[i+k]-h[j-k])*(8-k));
  leftside[i][j]=i>0&&(j==N-1||cost>=0);
 }
 for(int l=first;l<=last;l++){
  int r=l+width-1,f=0;miss[0]=miss[1]=0;
  fill(grid,grid+65536,N);
  fill(column,column+64,Line{});fill(row,row+64,Line{});perim=0;
  for(int i=0;i<N;i++)if(i<l||i>r){
   grid[pos[i]=baseline[i]]=i;
   insertCell(pos[i],i);
  }
  for(int i=0;i<N;i++)if((i<l||i>r)&&h[i]){
   HH[i]=2+(i==99);
   for(int d:D){
    int j=grid[pos[i]+d];if(j==N||abs(i-j)==1)continue;
    HH[i]--;if(!h[j])miss[i&1]++;else if(j<i)f++;
   }
  }
  long long n=nodes;dfs(l,r,f);
  cout<<l<<".."<<r<<" excluded "<<nodes-n<<" nodes CPU "<<clock()/1e6<<endl;
 }
 cout<<"TOTAL "<<nodes<<" nodes CPU "<<clock()/1e6<<endl;
}
