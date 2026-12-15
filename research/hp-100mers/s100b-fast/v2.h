#pragma once
#include <immintrin.h>
#include <stdint.h>
namespace bq{
using V=__m256i;
inline V up(V a){return _mm256_permutexvar_epi16(_mm256_set_epi16(14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,15),a);}
inline V down(V a){return _mm256_permutexvar_epi16(_mm256_set_epi16(0,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1),a);}
inline V left(V a){return _mm256_slli_epi16(a,1);}
inline V right(V a){return _mm256_srli_epi16(a,1);}
inline V near(V a){return left(a)|right(a)|up(a)|down(a);}
inline V two(V a,V b,V c,V d){return (a&b)|(c&d)|((a|b)&(c|d));}
inline V th(V a,V b,V c,V d){return (a&b&(c|d))|(c&d&(a|b));}
inline V two(V a){return two(left(a),right(a),up(a),down(a));}
inline V pair(V a,V b){return near(a)&near(b)&two(a|b);}
inline bool any(V a){return _mm256_test_epi64_mask(a,a);}
inline int count(V a){
 __m256i z=_mm256_popcnt_epi64(a);
 __m128i y=_mm_add_epi64(_mm256_castsi256_si128(z),_mm256_extracti128_si256(z,1));
 return (int)_mm_cvtsi128_si64(_mm_add_epi64(y,_mm_bsrli_si128(y,8)));
}
inline V grid(const int*r,int n){return _mm256_slli_epi16(_mm512_cvtepi32_epi16(_mm512_maskz_loadu_epi32((1u<<n)-1,r)),2);}
template<int k>inline V step(V a,V s){if constexpr(!k)return near(a);else return step<k-1>(s&near(a),s);}
#ifdef TRACE
inline uint64_t counts[80];
#define RULE(i,x) do{if(!(x))return false;++counts[i];}while(0)
#else
#define RULE(i,x) do{if(!(x))return false;}while(0)
#endif
inline bool pass(const int*r,int n){
 if(n>14)return true;
 V H=grid(r,n);
 V a=left(H), b=right(H), c=up(H), d=down(H);
 V X=two(a,b,c,d)&~H,N=H&near(X),D=N&near(N);
 V A=X&near(D);
 RULE(1,count(A)>=7);
 V Y=th(a,b,c,d), I=a&b&c&d&H;
 V E=_mm256_set1_epi32(0xaaaa5555u),Z=_mm256_setzero_si256();

 V B=H&~I;
 V W=B&~(D|(N&~Y)|near(I));
 int se=13-count(I&E),so=13-count(I&~E);
 int we=count(W&E),wo=count(W&~E);
 RULE(3,we<=1+se+2*so&&wo<=1+so+2*se);
 int ae=count(X&E),ao=count(X&~E);
 V req=X&((ae==4?E:Z)|(ao==4?~E:Z));
 V must=H&near(req&~Y);
 V U,G,bridge;
 V R=Y&B;
 V triple=~H&th(left(R),right(R),up(R),down(R));
 V quad=~H&left(R)&right(R)&up(R)&down(R);
 int de=se-count(triple&~E)-count(quad&~E),doo=so-count(triple&E)-count(quad&E);
 RULE(4,de>=0&&doo>=0);
 V sat=(de==0?~E:Z)|(doo==0?E:Z);
 V qs=two(R)&~H&sat;
 req|=qs;
 V free=~(req|H);
 V prep=free&near(free);
 V lo=prep&~(sat&near(R));
 V Q=X&~qs;
 N=H&((Y&near(X))|near(Q));
 D=N&near(N);
 A=X&near(D);
 U=N&~Y&near(lo);
 G=U&near(A&Q);
 V M=X&two(D);
 RULE(5,any(M)&&count(A)>=7);
 V es=E&(count(A&~E)>=4?E:Z),odd=~E&(count(A&E)>=4?~E:Z);
 bridge=G&step<2>(U,lo)&(es|odd);
 RULE(6,any(bridge));
 V w0=B&~(D|U|near(I)|(R&near(triple)));
 RULE(26,count(w0&E)<=1+de+2*so&&count(w0&~E)<=1+doo+2*se);
 V W1=B&~(D|U|near(I));
 V twin=B&two(W1);
 RULE(27,count(W1&E)<=1+se+so+count(twin&~E)&&count(W1&~E)<=1+so+se+count(twin&E));
 
 V Plain=(I|(H&((de?E:Z)|(doo?~E:Z)))|(R&near(triple)))&~must;
 V P=B&~must&near(prep)&(Y|near(lo));
 V mid=Plain&pair(P,N);
 RULE(7,count(mid)>=3);
 V PP=P&near(P), PU=P&near(Plain),PM=P&near(mid);
 V L=N&near(Plain), J=N&near(mid);
 V sides=H&(Plain|near(Plain)|D|U|PP);
 RULE(8,!any(H&~sides));
 RULE(9,count(PU&E)>=6&&count(PU&~E)>=6);
 V nn0=D|U|L;
 RULE(28,count(nn0&E)>=8&&count(nn0&~E)>=8);
 
 RULE(10,count(L)>=5&&count(J)>=3);
 RULE(11,any(PP));
 V q17=X&pair(D,J), q23=X&pair(D,L), q60=X&pair(G,D), q83=X&pair(bridge,D), q88=X&pair(U,J);
 RULE(12,count(q17)>=2&&count(q23)>=4&&count(q60)>=2&&any(q83)&&any(q88));
 V qe=q17|q23|q60|M|q88;
 RULE(13,count(qe&E)>=4&&count(qe&~E)>=4);
 V cf=H&two(qe&~Y);
 RULE(14,count(cf&E)<=2*(count(qe&~E)-4)&&count(cf&~E)<=2*(count(qe&E)-4));
 V bi=near(q83)&bridge, ui=near(q88)&U;
 bi&=step<2>(ui,lo);
 RULE(15,any(bi));
 V df=D&near(q17|q23|q60);
 V uw=M&two(D&near(df));
 RULE(16,any(uw));
 V midR=PM;
 V RU=PU&near(Plain&near(Plain));

 V dom[101];


 for(int i:{4,5})dom[i]=PP;
 for(int i:{8,11,27,36,41,44,49,74,98})dom[i]=RU;
 for(int i:{14,77,91})dom[i]=midR;
 for(int i:{16,79,89})dom[i]=J;
 for(int i:{24,64})dom[i]=L;
 for(int i:{18,19,21,22,61,62,81,82})dom[i]=D;
 dom[59]=G;dom[84]=bi;dom[87]=ui;
 dom[17]=q17;dom[20]=uw;dom[23]=q23;dom[60]=q60;dom[63]=q23;dom[80]=q17;dom[83]=q83;dom[88]=q88;
 dom[15]=dom[78]=dom[90]=mid;
 for(int i:{9,10,25,26,37,38,39,40,45,46,47,48,65,66,67,68,69,70,71,72,73,99,100})dom[i]=Plain;
 for(int i:{6,7,12,13,42,43,75,76,85,86})dom[i]=prep;
 for(int i:{28,29,30,31,32,33,34,35,50,51,52,53,54,55,56,57,58,92,93,94,95,96,97})dom[i]=free;
 V ext=_mm256_set1_epi16((short)0xf003) | _mm256_maskz_set1_epi16(~((1u<<n)-1u),-1);
 auto fwd=[&](int i,int stop,int inc)->V{
   V l=dom[i],r=l,u=l,d=l;
   while(i!=stop){
     i+=inc;
     V x=dom[i];
     V a=left(l|u|d)&x,b=right(r|u|d)&x,c=up(u|l|r)&x,e=down(d|l|r)&x;
     x=a|b|c|e;dom[i]=x;
     V m=ext&x;
     l=a|m;r=b|m;u=c|m;d=e|m;
   }
   return dom[stop];
 };
 RULE(17,any(fwd(91,74,-1)));
 RULE(18,any(fwd(27,4,-1)));
 V block=dom[17]|dom[20]|dom[23]|dom[80]|dom[83]|dom[88];
 RULE(29,count(block&E)>=3&&count(block&~E)>=3);
 
 RULE(19,any(fwd(4,100,1)));
 RULE(30,count(dom[17]|dom[20]|dom[23]|dom[60]|dom[63]|dom[80]|dom[83]|dom[88])>=8);
 RULE(20,any(fwd(100,4,-1)));
 V hx=dom[17]|dom[20]|dom[23]|dom[60]|dom[63]|dom[80]|dom[83]|dom[88];
 RULE(21,count(hx&E)>=4&&count(hx&~E)>=4);
 V dd=dom[18]|dom[19]|dom[21]|dom[22]|dom[61]|dom[62]|dom[81]|dom[82];
 RULE(22,count(dd&E)>=4&&count(dd&~E)>=4);
 V nn=dd|dom[16]|dom[24]|dom[59]|dom[64]|dom[79]|dom[84]|dom[87]|dom[89];
 RULE(23,count(nn&E)>=8&&count(nn&~E)>=8);
 V pp=dom[4]|dom[5]|dom[8]|dom[11]|dom[14]|dom[27]|dom[36]|dom[41]|dom[44]|dom[49]|dom[74]|dom[77]|dom[91]|dom[98];
 RULE(24,count(pp&E)>=7&&count(pp&~E)>=7);
 RULE(25,count((pp|nn)&E)>=15&&count((pp|nn)&~E)>=15);
 // Separate parity phases after the inexpensive necessary tests.
 for(int flip=0;flip<2;flip++){
   V e=flip?E:~E,o=~e;
   V used=Z,fixed=Z;
   bool ok=true;
   for(int i:{4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,36,37,38,39,40,41,42,43,44,45,46,47,48,49,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,98,99,100}){
     V s=dom[i]&((i&1)?o:e);
     int k=count(s);
     if(!k){ok=false;break;}
     if(k==1){if(any(fixed&s)){ok=false;break;}fixed|=s;}
     used|=s;
   }
   if(ok&&!any((req|H)&~used))return true;
 }
 return false;
 return true;
}
#undef RULE
}
