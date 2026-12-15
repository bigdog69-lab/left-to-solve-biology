// Exhaustive small-square controls for the equalities in square.md.
// Standalone scalar implementation. No code shared with the main search.
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

constexpr int n=5;
struct Grid{
   int g[n][n]{};
   int at(int x,int y) const {
      if(x<0||x>=n||y<0||y>=n)return 0;
      return g[y][x];
   }
   int degree(int x,int y)const{
      return at(x-1,y)+at(x+1,y)+at(x,y-1)+at(x,y+1);
   }
   bool straight(int x,int y)const{
      return (at(x-1,y)&&at(x+1,y))||(at(x,y-1)&&at(x,y+1));
   }
   Grid transform(int z)const{
      Grid a{};
      for(int y=0;y<n;y++)for(int x=0;x<n;x++){
         int i=z&1?n-1-x:x, j=z&2?n-1-y:y;
         a.g[y][x]=z&4?g[i][j]:g[j][i];
      }
      return a;
   }
};

Grid K{},H{};
long long cores=0,cases=0,admissible[3]{};

int row(const Grid&g,int y){
   int t=0;
   for(int x=0;x<n;x++)t|=g.at(x,y)<<x;
   return t;
}

bool profile(const Grid&g,int mode,int mintop){
   int start=mode;
   int first=row(g,0),x0=0;
   if(!first)return false;
   while(!(first>>x0&1))x0++;
   if(!mode&&first!=mintop)return false;
   if(mode==1&&(first!=1||row(g,1)%4!=2))return false;
   if(mode==2&&(first!=(1<<x0)||x0>(n-1)/2||row(g,1)||!g.at(x0,2)))return false;
   int l=0,r=n-1;
   bool left=mode==1,right=false;
   int turns=mode==1?2:mode==2;
   int xcount=0;
   for(int y=0;y<n;y++)for(int x=0;x<n;x++)
      xcount+=!g.at(x,y)&&g.degree(x,y)>=2;
   for(int y=start;y<n;y++){
      int L=n,R=-1;
      for(int x=0;x<n;x++)if(g.at(x,y)){L=min(L,x);R=max(R,x);}
      if(L>R)return false;
      for(int x=L;x<=R;x++)if(!g.at(x,y))return false;
      if(y>start){
         if(L>r||R<l)return false;
         if(left ? L<l:L>l)return false;
         if(right ? R>r:R<r)return false;
         turns+=(l!=L)+(r!=R);
      }
      left|=L==0;right|=R==n-1;
      l=L;r=R;
   }
   return left&&right&&xcount==turns;
}

void check(int q){
   cases++;
   int S=0,D=0,X=0,c1=0,c3=0,f=0,J=0,T=0,I=0,m=0,e=0;
   for(int y=0;y<n;y++)for(int x=0;x<n;x++){
      int k=H.degree(x,y);
      if(!H.at(x,y)){
         assert(k<=2);
         X+=k==2;
         if(H.straight(x,y)){assert(K.at(x,y));S++;}
      }else{
         m++;e+=k;
         I+=k==4;J+=k==0;T+=k==2&&H.straight(x,y);
      }
   }
   for(int y=-1;y<n;y++)for(int x=-1;x<n;x++){
      int a=H.at(x,y),b=H.at(x+1,y),c=H.at(x,y+1),d=H.at(x+1,y+1);
      int t=a+b+c+d;
      c1+=t==1;c3+=t==3;f+=t==4;
      if(t==2&&(a*d+b*c)){
         assert(K.at(x,y)+K.at(x+1,y)+K.at(x,y+1)+K.at(x+1,y+1)==3);
         D++;
      }
   }
   assert(2*m-e/2==2*n);
   assert(c3==X-S-2*D);
   assert(f==m-2*n+1+S+D);
   assert(X>=q+D&&J<=D+S);
   int E=4*n-(m-I);
   assert(E==c1+2*D+T-J);
   assert(E==4+X+2*D+3*S+T-J);
   assert(E>=4+q+2*(S+D));
   if(E>6+q)return;
   assert(S+D<=1&&J==S+D);
   int mode=D?1:S?2:0;
   int mintop=1<<n;
   for(int z=0;z<8;z++)mintop=min(mintop,row(H.transform(z),0));
   for(int z=0;z<8;z++)if(profile(H.transform(z),mode,mintop)){
      admissible[mode]++;
      return;
   }
   assert(false);
}

// Remove any subset of degree-two K sites at mutual grid distance at least
// three. This enforces no neighboring Q and no two Q with a common H.
void subsets(int from,int q){
   check(q);
   for(int k=from;k<n*n;k++){
      int x=k%n,y=k/n;
      if(!H.at(x,y)||K.degree(x,y)!=2||H.degree(x,y)!=2)continue;
      bool ok=true;
      for(int j=0;j<k;j++){
         int u=j%n,v=j/n;
         if(K.at(u,v)&&!H.at(u,v)&&abs(u-x)+abs(v-y)<=2)ok=false;
      }
      if(!ok)continue;
      H.g[y][x]=0;subsets(k+1,q+1);H.g[y][x]=1;
   }
}

void rows(int y,int l,int r){
   if(y==n){
      for(int x=0;x<n;x++){
         int runs=0;
         for(int j=0;j<n;j++)runs+=K.at(x,j)&&!K.at(x,j-1);
         if(runs!=1)return;
      }
      cores++;
      H=K;
      subsets(0,0);
      return;
   }
   for(int a=0;a<n;a++)for(int b=a;b<n;b++){
      if(a>r||b<l)continue;
      for(int x=0;x<n;x++)K.g[y][x]=a<=x&&x<=b;
      rows(y+1,a,b);
   }
}
int main(){
   rows(0,0,n-1);
   cout<<cores<<" cores, "<<cases<<" marked sets, modes";
   for(long long z:admissible)cout<<" "<<z;
   cout<<endl;
   assert(cores==19010&&cases==349477);
   assert(admissible[0]==92696&&admissible[1]==704&&admissible[2]==1252);
}
