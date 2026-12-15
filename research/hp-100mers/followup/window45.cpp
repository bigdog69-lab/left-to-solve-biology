#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cmath>
#include <ctime>
#include <cstdlib>
#include <cassert>
using namespace std;
const char seq[]="PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH";
const char warm[]="UUUUURURDDLDRRUUUURDDRRULUURRDRRURDDRDLLULLDRDRRDLLDDLULLURRULLLDDLDRRDDRRURRUURDDDRURULURRURULLDLU";
const int N=100,B=256,D[]={1,B,-1,-B};
const char *symbols="RULD";
int h[N];
bool adj(int d){return abs(d)==1 || abs(d)==B;}
int ix(int d){return d==1?0:d==B?1:d==-1?2:3;}
using Bits=unsigned __int128;
int p[N],fixedp[N];
bool filled[B*B];
int H[N+1];
struct Line{
 Bits all,hs;
 int add(int i,bool isH){
   Bits v=Bits(1)<<i,a=all&(v-1),b=all&~(v-1);
   bool r=(b&-b)&hs;
   bool l=(a&hs) && (a&hs)>(a&~hs);
   all|=v;
   if(isH) hs|=v;
   return isH?(!l&&!r):(l&&r);
 }
 void clear(int i){
   Bits v=Bits(1)<<i;all^=v;hs&=~v;
 }
} row[B],col[B];
int ins(int x,int i){
 int y=x/B;x%=B;
 filled[y*B+x]=true;
 return row[y].add(x,h[i])+col[x].add(y,h[i]);
}
void rm(int a){
 int x=a%B,y=a/B;
 row[y].clear(x);col[x].clear(y);
 filled[a]=false;
}
long long nodes,limit;
int lo,hi;
int dist(int a,int b){return abs(a%B-b%B)+abs(a/B-b/B);}
void finish(){
 int contacts=0;
 for(int i=0;i<N;i++){
   if(i)assert(adj(p[i]-p[i-1]));
   for(int j=0;j<i;j++){
    assert(p[i]!=p[j]);
    contacts+=(j+1<i&&h[i]&&h[j]&&adj(p[i]-p[j]));
   }
 }
 if(contacts<49)return;
 printf("FOUND %d ",contacts);for(int i=1;i<N;i++)putchar(symbols[ix(p[i]-p[i-1])]);puts("");fflush(stdout);
 exit(0);
}
bool dfs(int l,int r,int per) {
 if(per>22)return true;
 if(++nodes>limit)return false;
 if(l>r){finish();return true;}
 if(H[r+1]==H[l]){
   // Remaining P may reveal gaps. Full H perimeter is already fixed.
   int c=0;
   for(int i=0;i<N;i++)if(h[i]){
    int x=p[i];for(int d:D) if(row[(x+d)/B].hs&(Bits(1)<<((x+d)%B)))c++;
   }
   if(c<176)return true;
 }
 int a=l==0?-1:p[l-1],b=r==N-1?-1:p[r+1];
 bool left=b==-1;
 if(a!=-1&&b!=-1){
  auto freedom=[&](int x,int y){
    int z=0;for(int d:D)z+=(!filled[x+d]&&dist(x+d,y)<=r-l+1);return z;
  };
  int f=freedom(a,b),g=freedom(b,a);
  if(!f||!g)return true;
  left=(f-h[l]<g-h[r] || (f-h[l]==g-h[r] && (H[min(l+6,r+1)]-H[l]>=H[r+1]-H[max(l,r-5)])));
 }
 int i=left?l:r,x=left?a:b,y=left?b:a;
 for(int d:D){
  int z=x+d;
  if(filled[z] || (y!=-1&&dist(z,y)>r-l+1))continue;
  p[i]=z;
  int cost=ins(z,i);
  bool finished=dfs(l+left,r-!left,per+cost);
  rm(z);
  if(!finished)return false;
 }
 return true;
}
int main(int argc,char**argv){
 int width=argc>1?atoi(argv[1]):25;
 limit=argc>2?atoll(argv[2]):100000000;
 assert(width>=1&&width<=50);
 for(int i=0;i<N;i++){h[i]=seq[i]=='H'; H[i+1]=H[i]+h[i];}
 fixedp[0]=B*59+57;for(int i=1;i<N;i++)fixedp[i]=fixedp[i-1]+D[strchr(symbols,warm[i-1])-symbols];
 int missed=0;
 for(lo=0;lo+width<=N;lo++){
  hi=lo+width-1;
  nodes=0;int perimeter=0;
  memcpy(p,fixedp,sizeof p);
  for(int i=0;i<N;i++)if(i<lo||i>hi) perimeter+=ins(p[i],i);
  bool complete=dfs(lo,hi,perimeter);
  for(int i=0;i<N;i++)if(i<lo||i>hi) rm(p[i]);
  missed+=!complete;
  printf("%d-%d p%d %lld %s %.2f\n",lo+1,hi+1,perimeter,nodes,complete?"exhausted":"interrupted",double(clock())/CLOCKS_PER_SEC);fflush(stdout);
 }
 printf("missed: %d\n",missed);
}
