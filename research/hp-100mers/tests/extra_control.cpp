#include <bits/stdc++.h>
#include "../ref/extra/v6.h"
using namespace std;
int main(){
 const string moves="UUUUURURDDLDRRUUUURDDRRULUURRDRRURDDRDLLULLDRDRRDLLDDLULLURRULLLDDLDRRDDRRURRUURDDDRURULURRURULLDLU";
 int boards=0,holds=0;
 for(int dx:{-1,1})for(int dy:{-1,1})for(int sw:{0,1}){
   int x=0,y=0,x0=999,y0=999,x1=-999,y1=-999;int X[101],Y[101]; 
   for(int i=1;i<=100;i++){
     X[i]=sw?y:x;Y[i]=sw?x:y;
     if(bp::seqA[i]=='H'){x0=min(x0,X[i]);x1=max(x1,X[i]);y0=min(y0,Y[i]);y1=max(y1,Y[i]);}
     if(i==100)break;
     char d=moves[i-1];
     x+=dx*((d=='R')-(d=='L')); y+=dy*((d=='U')-(d=='D'));
   }
   for(int add=0;x1-x0+add<11;add++){
     int rows[24]={};
     for(int i=1;i<=100;i++)if(bp::seqA[i]=='H')rows[Y[i]-y0]|=1<<(X[i]-x0+add);
     int n=y1-y0+1;
     m6::Domains dom;
     assert(m6::passA(rows,n,&dom));
     for(int i:bp::orderA) {
       int j=(Y[i]-y0)&31,k=X[i]-x0+add+2;
       assert(k>=0&&k<16);assert(dom.masks[i][j]&(1<<k));
       holds++;
     }
     assert(bp::passA(rows,n)); boards++;
   }
 }
 cout<<"boards "<<boards<<" mask checks "<<holds<<endl;
}
