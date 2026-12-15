#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;
using ll=long long;
using u16=uint16_t;
using V=__m512i;
constexpr int W=10,M=1<<W,C0=0x155,C1=0x2aa,L=18;
int pc(unsigned x){return __builtin_popcount(x);}
inline V up(V a){return _mm512_permutexvar_epi16(_mm512_set_epi16(30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,31),a);}
inline V dn(V a){return _mm512_permutexvar_epi16(_mm512_set_epi16(0,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1),a);}
inline V lt(V a){return _mm512_slli_epi16(a,1);}
inline V rt(V a){return _mm512_srli_epi16(a,1);}
inline V near(V a){return lt(a)|rt(a)|up(a)|dn(a);}
inline V two(V a,V b,V c,V d){return (a&b)|(c&d)|((a|b)&(c|d));}
inline V th(V a,V b,V c,V d){return (a&b&(c|d))|(c&d&(a|b));}
inline V two(V a){return two(lt(a),rt(a),up(a),dn(a));}
inline V three(V a){return th(lt(a),rt(a),up(a),dn(a));}
inline V four(V a){return lt(a)&rt(a)&up(a)&dn(a);}
inline V pairm(V a,V b){return near(a)&near(b)&two(a|b);}
inline bool nz(V a){return _mm512_test_epi64_mask(a,a);}
inline int cnt(V a){return _mm512_reduce_add_epi64(_mm512_popcnt_epi64(a));}
template<int k>inline V step(V a,V s){if constexpr(!k)return near(a);else return step<k-1>(s&near(a),s);}
V load(const u16 *r){return _mm512_slli_epi16(_mm512_loadu_si512(r),2);}
static V E=_mm512_set1_epi32(0xaaaa5555),Z=_mm512_setzero_si512();
struct Board{
 V H,L,Q,QL,I,IL;int x[2],s[2];
 bool check();
};
inline V flag(int a,int b){return (a?E:Z)|(b?~E:Z);}
bool Board::check(){
 V F=QL&~three(H);
 V conf=L&two(F);
 int a=2*x[0]-cnt(conf&~E),b=2*x[1]-cnt(conf&E);
 if(a<0||b<0||s[0]<0||s[1]<0)return false;
 V req=QL&~(flag(a>=2,b>=2)|(F&flag(a>=1,b>=1)&near(conf))|(F&two(conf)));
 V locked=L&near(req&F);
 if(nz(L&two(req&F)))return false;
 V R=L&three(L)&~I;
 V tr=~H&three(R), quad=~H&four(R);
 int u=s[0]-cnt(tr&~E)-cnt(quad&~E),v=s[1]-cnt(tr&E)-cnt(quad&E);
 if(u<0||v<0)return false;
 V sat=flag(!v,!u);
 V plain=(I|(H&flag(u,v))|(R&near(tr)))&~locked;
 V canQ=Q&~(two(R)&sat);
 V p=~(L|req);V p1=p&near(p);
 V low=p1&~(sat&near(R));
 V N=H&((three(H)&near(Q))|near(canQ));
 V S=N&~three(L)&near(low);
 V U=H&~locked&near(p1)&(three(H)|near(low));
 V M=plain&pairm(N,U);
 V A=plain&near(plain);
 V D=N&near(N),J=N&near(M),K=N&near(A);
 V r1=U&near(U);
 V q20=Q&two(D);
 V q17=Q&pairm(D,J);
 V q23=Q&pairm(D,K);
 V q60=Q&pairm(S,D);
 V q88=Q&pairm(S,J);
 if(!nz(q20)||!nz(q17)||!nz(q23)||!nz(q60)||!nz(q88))return false;
 V qPossible=q20|q17|q23|q60|q88;
 V lost=QL&~qPossible;
 if(cnt(lost&E)>x[0]||cnt(lost&~E)>x[1])return false;
 if(nz(L&~(plain|near(plain)|S|D|r1)))return false;
 V nearN=near(N);
 V U1=plain&two(plain);
 V U2=A&near(N|U);
 if(nz(IL&~(U1|U2|M|near(plain))))return false;
 V W=L&~(I|near(I)|S|D);
 int ne=cnt(W&E)-s[0]-2*s[1],no=cnt(W&~E)-s[1]-2*s[0];
 if(ne>1||no>1)return false;
 V DD=D&near(q20|q17|q23|q60);
 DD&=near(DD);
 V J0=J&near(q17|q88),K0=K&near(q23),S0=S&near(q60|q88);
 V NP=DD|J0|K0|S0;
 V RP=(U&near(plain))|r1;
 if(nz(locked&~NP)||nz(L&~(plain|NP|RP)))return false;
 V F0=L&~(NP|RP|I);
 if(cnt(F0&E)>s[0]||cnt(F0&~E)>s[1])return false;
 V bridge=S0&step<2>(S0,low);
 if(!nz(bridge&near(q60))||!nz(bridge&near(q88)))return false;
 V d20=DD&near(DD&near(q17|q23));
 q20&=two(d20);
 if(!nz(q20))return false;
 V outer=DD&near(d20&near(q20));
 V t17=q17&near(outer), t23=q23&near(outer);
 if(!nz(t17)||!nz(t23))return false;
 V t83=q60&near(bridge), t88=q88&near(bridge);
 V odd=t17|t23|q23|t83,even=q20|q60|q17|t88;
 for(int f=0;f<2;f++){
   V o=f?E:~E,e=~o;
   if(!nz(t17&o)||!nz(t23&o)||!nz(t83&o)||!nz(t88&e)||!nz(q20&e)||!nz(q60&e)||!nz(q17&e))continue;
   V poss=(odd&o)|(even&e);
   V bad=QL&~poss;
   if(nz(req&bad)||cnt(bad&E)>x[0]||cnt(bad&~E)>x[1])continue;
   V node=NP&near(poss);
   if(nz(locked&~node)||nz(L&~(plain|node|RP)))continue;
   return true;
 }
 return false;
}
