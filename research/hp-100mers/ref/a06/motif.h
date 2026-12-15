#pragma once
#include <immintrin.h>
#include <initializer_list>
namespace m6 {
using V=__m512i;
// Sites stored in x=2..12. Rows use wrap arithmetic with 10+ padding rows.
inline V up(V v){
  return _mm512_permutexvar_epi16(_mm512_set_epi16(
      30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,
      14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,31),v);
}
inline V down(V v){
  return _mm512_permutexvar_epi16(_mm512_set_epi16(
      0,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,
      16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1),v);
}
inline V plus(V v){return _mm512_slli_epi16(v,1);}
inline V minus(V v){return _mm512_srli_epi16(v,1);}
inline V adj(V v){return plus(v)|minus(v)|up(v)|down(v);}
inline V two(V u){V a=up(u),b=down(u),c=plus(u),d=minus(u);return (a&b)|(c&d)|((a|b)&(c|d));}
inline V both(V x,V u,V v){return x&adj(u)&adj(v)&two(u|v);}
inline int count(V v){return _mm512_reduce_add_epi64(_mm512_popcnt_epi64(v));}
inline bool empty(V v){return !_mm512_test_epi64_mask(v,v);}
inline V grid(const int* r,int n){
   __m512i v=_mm512_maskz_loadu_epi32((1u<<n)-1,r);
   __m512i w=n>16?_mm512_maskz_loadu_epi32((1u<<(n-16))-1,r+16):_mm512_setzero_si512();
   return _mm512_slli_epi16(_mm512_inserti64x4(_mm512_castsi256_si512(_mm512_cvtepi32_epi16(v)),_mm512_cvtepi32_epi16(w),1),2);
}
inline bool passA(const int *rows,int n){
  V H=grid(rows,n), O=_mm512_set1_epi32(0xaaaa5555);
  if(count(H&O)==27)O=~O;
  V E=~O, Z=_mm512_setzero_si512();
  V a=plus(H),b=minus(H),c=up(H),d=down(H);
  V h2=two(H), h3=(a&b&(c|d))|(c&d&(a|b)), h1=a|b|c|d;
  V I=H&a&b&c&d, X=h2&~H;
  V sl=(count(I&O)<13?O:Z)|(count(I&E)<14?E:Z);
  for(int rep=0;rep<3;rep++){
    int xo=count(X&O),xe=count(X&E);
    if(xo<4||xe<5)return false;
    V required=X&((xo==4?O:Z)|(xe==5?E:Z));
    V forced=required&~h3;
    V omit=H&~adj(forced);
    V P=~(required|H);
    V ext=adj(P&adj(P));
    V S=H&adj(X)&~h3&ext;
    V F=H&h1&adj(X);
    V R=omit&h1&ext;
    V U=omit&h2&(I|sl);
    V T=omit&h1&(I|sl)&E;
    V FU=F&adj(U),FR=F&adj(R),RF=R&adj(F),RR=R&adj(R);
    V RU=R&adj(U),FUR=F&adj(U&adj(R)), FF=F&adj(F);
    V bridgeS=S&adj(P&adj(P&adj(RU)));
    V bridgeR=R&adj(P&adj(P&adj(RR)));
    V q87=both(X&O,bridgeS,FUR), q25=both(X&O,FU,FR);
    V q19=both(X&O,FU,FUR), q55=both(X&O,FU,FF);
    V qo=q87|q25|q19|q55;
    if(empty(q87)||empty(q19)||empty(q25)||empty(q55)||count(qo)<4)return false;
    V q8=both(X&E,S,FR),q98=both(X&E,S,F&adj(T));
    V q38=both(X&E,FU,F&adj(bridgeR)),q44=X&E&two(FU),q58=both(X&E,FU,FF);
    V qe=q8|q98|q38|q44|q58;
    if(empty(q8)||empty(q98)||empty(q38)||empty(q44)||empty(q58)||count(q8|q98)<2||count(qe)<5)return false;
    if(count(q19|q25|q55)<3||count(q38|q44|q58)<3)return false;
    V usable=qo|qe;
    if(!empty(X&~usable)&&rep<2){X=usable;continue;}
    V only=usable&~h3;
    if(count(two(only)&H&O)>2*(count(qe)-5)||count(two(only)&H&E)>2*(count(qo)-4))return false;
    V f9=FR&adj(q8), f26=FR&adj(q25), f37=F&adj(bridgeR)&adj(q38);
    V ff=FF&adj(q55|q58);
    V fu=FU&adj(q19|q25|q38|q44|q55|q58|q87);
    V f99=F&adj(q98)&adj(T);
    V solo=bridgeS&adj(q87);
    V solos=solo|(S&adj(q8|q98));
    V flank=f9|f26|f37|ff|fu|f99;
    V regular=(R&adj(f9|f26|f37))|RR|RU;
    if(!empty(H&~(U|T|solos|flank|regular)))return false;
    if(count((flank|solos)&O)<10||count((flank|solos)&E)<8)return false;
    if(count((regular|solos)&O)<7||count((regular|solos)&E)<6)return false;
    if(count((regular|solos|flank)&O)<15||count((regular|solos|flank)&E)<13)return false;
    if(count((f9|f37))<2||count(solos&O)<2||empty(RR))return false;
    // Enforce support for every indexed H or Q, with P sites of length-two gaps.
    // Unrepresented long P runs can only reduce these domains.
    V dom[101];
    for(int i:{7,86,97})dom[i]=solos;
    for(int i:{9,18,20,24,26,37,39,43,45,54,56,57,59,88,99})dom[i]=flank;
    for(int i:{10,16,27,32,33,36,65,77,83,90})dom[i]=regular;
    for(int i:{17,21,22,23,40,41,42,46,47,48,49,50,51,52,53,60,61,62,63,64,78,79,80,81,82,89})dom[i]=U;
    for(int i:{34,35,84,85})dom[i]=P;
    dom[100]=T;
    dom[8]=q8;dom[19]=q19;dom[25]=q25;dom[38]=q38;
    dom[44]=q44;dom[55]=q55;dom[58]=q58;dom[87]=q87;dom[98]=q98;
    constexpr int lo[]={7,16,32,77,97},hi[]={10,27,65,90,100};
    for(int j=0;j<5;j++)
      for(int i=lo[j];i<=hi[j];i++)dom[i]&=(i&1?O:E);
    for(int it=0;it<4;it++){
      V once=Z,twice=Z,single=Z,swap=Z;
      for(int j:{2,1,3,4,0}){
        int l=lo[j],r=hi[j];
        for(int i=l+1;i<=r;i++){
           dom[i]&=adj(dom[i-1]);
           if(i<r) dom[i]&=two(dom[i-1]|dom[i+1]);
        }
        if(empty(dom[r]))return false;
        for(int i=r;i>=l;i--){
           if(i<r) dom[i]&=adj(dom[i+1]);
           V y=dom[i];
           int n=count(y);
           if(!n)return false;
           if(n==1){
             if(!empty(single&y))return false;
             single|=y;
           }
           twice|=once&y;
           once|=y;
        }
      }
      if(!empty(H&~once))return false;
      V only=H&~twice;
      for(int j=0;j<5;j++)
        for(int i=lo[j];i<=hi[j];i++){
          V a=dom[i];
          if(!empty(a&only)){
             if(count(a&only)>1)return false;
             dom[i]&=only;
          }else if(count(a)>1)dom[i]&=~single;
          swap|=a&~dom[i];
        }
      if(empty(swap))break;
    }
    return true;
  }
  return true;
}
} // m6
