#ifndef HP_05_FILTER_A_H
#define HP_05_FILTER_A_H

#include <immintrin.h>
#include <cstdint>
namespace af {
using V = __m512i;
static inline V above(V x) {
    return _mm512_permutexvar_epi16(_mm512_set_epi16(
         30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,
         14,13,12,11,10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,31),x);
}
static inline V below(V x) {
    return _mm512_permutexvar_epi16(_mm512_set_epi16(
          0,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,
         16,15,14,13,12,11,10, 9, 8, 7, 6, 5, 4, 3, 2, 1),x);
}
static inline V left (V x){return _mm512_slli_epi16(x,1);}
static inline V right(V x){return _mm512_srli_epi16(x,1);}
static inline V near(V x){return left(x)|right(x)|above(x)|below(x);}
static inline V two(V a,V b,V c,V d){return (a&b)|(c&d)|((a|b)&(c|d));}
static inline V three(V a,V b,V c,V d){return (a&b&(c|d))|(c&d&(a|b));}
static inline V two(V a){return two(left(a),right(a),above(a),below(a));}
static inline int cnt(V x){return (int)_mm512_reduce_add_epi64(_mm512_popcnt_epi64(x));}
static inline bool any(V x){return _mm512_test_epi64_mask(x,x)!=0;}
static inline V pack(const int *r,int n){
    const auto lo=_mm512_maskz_loadu_epi32((1u<<n)-1,r);
    const auto hi=n<=16?_mm512_setzero_si512():_mm512_maskz_loadu_epi32((1u<<(n-16))-1,r+16);
    return _mm512_slli_epi16(_mm512_inserti64x4(_mm512_castsi256_si512(_mm512_cvtepi32_epi16(lo)),
                                                _mm512_cvtepi32_epi16(hi),1),2);
}
#ifdef BF_RECORD
static long long votes[64];
#define BF_NEED(cond,num) do { if(!(cond))return false; ++votes[num]; } while(0)
#else
#define BF_NEED(cond,num) do { if(!(cond))return false; } while(0)
#endif
static inline bool pass(const int* rows, int nrows){
    // 32 rows, x in [2,12], 10 empty rows allow a free one-cell fringe above & below.
    V H=pack(rows,nrows);
    V a=left(H), b=right(H), c=above(H), d=below(H);
    V X=two(a,b,c,d)&~H;
    V E=_mm512_set1_epi32(0xaaaa5555u);
    V Y=three(a,b,c,d);
    V I=H&a&b&c&d;
    V B=H&~I;
    V R=B&Y;  // H degree 3, one potential P each
    V ra=left(R),rb=right(R),rc=above(R),rd=below(R);
    V triple=three(ra,rb,rc,rd)&~H;
    V quad=ra&rb&rc&rd&~H;
    // The odd residues contain 28 H and the even residues 27.
    if(cnt(H&E)==27) E=~E;
    int sa=13-cnt(I&E), sb=14-cnt(I&~E);
    int da=sa-cnt(triple&~E)-cnt(quad&~E);
    int db=sb-cnt(triple&E)-cnt(quad&E);
    BF_NEED(da>=0 && db>=0,0);
    // R sites sharing a non-H neighbor can make at most two chain bonds to it.
    // With the entire slack accounted for, a slot next to R cannot be the
    // ordinary P of a lower-degree H, and a slot next to >=2 R cannot be its Q.
    V saturated=(da==0?~E:_mm512_setzero_si512())|(db==0?E:_mm512_setzero_si512());
    V qlow=X&~(saturated&two(ra,rb,rc,rd));
    V N=(R&near(X))|(B&near(qlow));
    BF_NEED(cnt(N&E)>=10 && cnt(N&~E)>=8,1);
    int xa=cnt(X&E),xb=cnt(X&~E);
    BF_NEED(xa>=4 && xb>=5,2);
    V F=X&~Y;
    V conflict=two(F)&H;
    BF_NEED(cnt(conflict&E)<=2*(xb-5) && cnt(conflict&~E)<=2*(xa-4),3);
    V forced=(xa==4?(X&E):_mm512_setzero_si512())|(xb==5?(X&~E):_mm512_setzero_si512());
    V free=~(H|forced);
    V plow=free&~(saturated&(ra|rb|rc|rd));
    V ordinary=near(free);
    V U=N&~Y&near(plow&ordinary); // H7,86,97 need Q and ordinary P
    BF_NEED(cnt(U&E)>=2 && any(U&~E),4);
    V must=H&near(forced&F);
    V P=B&~must&near(free&ordinary)&(Y|near(plow&ordinary));
    BF_NEED(cnt(P&E)>=5 && cnt(P&~E)>=5,5);
    V plain=I|(B&~must&((sa?E:_mm512_setzero_si512())|(sb?~E:_mm512_setzero_si512())));
    V D=N&near(N);  // H56,57
    BF_NEED(any(D),6);
    V W=B&~(U|near(I)); // H9,10,26,27,32,33,36,37,56,57 + boundary plain(s)
    BF_NEED(cnt(W&E)<=5+sa+2*sb && cnt(W&~E)<=5+sb+2*sa,7);
    V Z=W&~D;
    BF_NEED(cnt(Z&E)<=4+sa+2*sb && cnt(Z&~E)<=4+sb+2*sa,8);
    V NP=N&near(P); // H9,26,37
    V PN=P&near(N); // H10,27,36
    V PP=P&near(P); // H32,33
    BF_NEED(cnt(NP&E)>=2 && any(NP&~E) && any(PP),9);
    V low=N&near(plain);
    V valid=plain|U|D|NP|PN|PP|low|(P&near(plain));
    BF_NEED(!any(H&~valid),10);
    BF_NEED(cnt((U|D|NP|low)&E)>=10 && cnt((U|D|NP|low)&~E)>=8,11);
    V gap=free&ordinary&near(P|U);
    V end=near(gap&near(gap));
    BF_NEED(any(end&U&~E) && any(end&P&E),12); // 83..86
    BF_NEED(any(end&PP&E) && any(end&PN&~E),13); // 33..36
    auto pairQ = [&](V p,V q) { return X & near(p) & near(q) & two(p|q); };
    V Q8 = pairQ(U,NP) & ~E;
    V Q19 = X & two(low);
    V Q25 = pairQ(low,NP);
    V Q55 = pairQ(low,D);
    V Q87 = pairQ(low,U);
    V allQ = Q8|Q19|Q25|Q55|Q87;
    BF_NEED(cnt(allQ&E)>=4 && cnt(allQ&~E)>=5,14);
    BF_NEED(any(Q8)&&any(Q19&E)&&any(Q19&~E)&&any(Q25&E)&&any(Q25&~E)&&any(Q55&E)&&any(Q55&~E)&&any(Q87&E)&&any(Q87&~E),15);
    V solo=U&near(Q8|Q87);
    V LQ=low&near(Q19|Q25|Q55|Q87);
    V OQ=NP&near(Q8|Q25);
    V DQ=D&near(Q55);
    DQ&=near(DQ);
    BF_NEED(any(DQ)&&cnt(solo&E)>=2&&any(solo&~E),16);
    V via=solo|LQ|OQ|DQ;
    BF_NEED(cnt(via&E)>=10&&cnt(via&~E)>=8,17);
    BF_NEED(cnt(LQ&E)>=5&&cnt(LQ&~E)>=5&&cnt(OQ&E)>=2&&any(OQ&~E),18);
    V force=H&near((allQ&~Y)&((cnt(allQ&E)==4?E:_mm512_setzero_si512())|(cnt(allQ&~E)==5?~E:_mm512_setzero_si512())));
    BF_NEED(!any(force&~via),19);
    V O=P&~force;
    V o1=O&near(OQ);
    V o2=O&near(O);
    V o3=O&near(plain);
    V Oo=o1|o2|o3;
    BF_NEED(cnt(Oo&E)>=5 && cnt(Oo&~E)>=5,20);
    BF_NEED(any(o2)&&cnt(o1&~E)>=2 &&any(o1&E) &&cnt(o3&E)>=3&&cnt(o3&~E)>=2,21);
    BF_NEED(!any(H&~(via|Oo|plain)),22);
    V f1=free&ordinary;
    auto hp2=[&](V x,V y) { return x&near(f1&near(f1&near(y))); };
    V x87=Q87&E;
    V h88=LQ&near(x87);
    V h89=plain&near(h88)&near(o3)&two(h88|o3);
    V h86=hp2(solo&~E,o3&E)&near(x87&near(h88&near(h89)));
    BF_NEED(any(h86),23);
    V h37=OQ&E&near(Q25&~E);
    V h36=o1&~E&near(h37);
    V h33=o2&E;
    h36=hp2(h36,h33);
    h33=hp2(h33,h36);
    BF_NEED(any(h33),24);
    V x19=Q19&E;
    V h18=LQ&~E&near(x19);
    V h17=plain&near(h18)&near(o3)&two(h18|o3);
    V h20=LQ&~E&near(x19&near(h18&near(h17)));
    V h24=LQ&~E&near(Q25&E&near(OQ&~E&near(o1)));
    auto mid = [&](V l,V r) {return plain&near(l)&near(r)&two(l|r);};
    V h21=plain&near(h20),h23=plain&near(h24);
    BF_NEED(any(mid(h21,h23)),25);
    V h39=LQ&E&near(Q25&~E&near(h37&near(h36)));
    V h43=LQ&E&near(Q19&~E);
    V h40=plain&near(h39),h42=plain&near(h43);
    BF_NEED(any(mid(h40,h42)),26);
    V h9=OQ&E&near(Q8);
    V h26=OQ&~E&near(Q25&E);
    V h27=o1&E&near(h26);
    V h10=o1&~E&near(h9);
    BF_NEED(cnt(h9|(h37&near(h36)))>=2&&cnt(h36|h10)>=2
      &&cnt(h27|h33)>=2,27);
    return true;
}
#undef BF_NEED
}
#endif
