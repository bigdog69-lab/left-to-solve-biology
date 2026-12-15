#ifndef HP_05_FILTER_H
#define HP_05_FILTER_H

#include <immintrin.h>
#include <cstdint>
namespace bf {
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
    int sa=13-cnt(I&E), sb=13-cnt(I&~E);
    int da=sa-cnt(triple&~E)-cnt(quad&~E);
    int db=sb-cnt(triple&E)-cnt(quad&E);
    BF_NEED(da>=0 && db>=0,0);
    // R sites sharing a non-H neighbor can make at most two chain bonds to it.
    // With the entire slack accounted for, a slot next to R cannot be the
    // ordinary P of a lower-degree H, and a slot next to >=2 R cannot be its Q.
    V saturated=(da==0?~E:_mm512_setzero_si512())|(db==0?E:_mm512_setzero_si512());
    V qlow=X&~(saturated&two(ra,rb,rc,rd));
    V N=(R&near(X))|(B&near(qlow));
    V D=near(N)&N; // H18,19,21,22,61,62,81,82
    V M=X&two(D);
    BF_NEED(any(M),1); // Q20
    V A=X&near(D);
    int ta=cnt(A&E),tb=cnt(A&~E);
    BF_NEED(ta>=3 && tb>=3 && ta+tb>=7,2); // Q17,20,23,60,63,80,83
    V even=(tb>=4 ? (M&E) : _mm512_setzero_si512()) |
           (ta>=4 ? (M&~E) : _mm512_setzero_si512());
    BF_NEED(any(even),3);
    int xa=cnt(X&E), xb=cnt(X&~E);
    BF_NEED(xa>=4 && xb>=4,4);
    V free=~(H|(xa==4?(X&E):_mm512_setzero_si512())|(xb==4?(X&~E):_mm512_setzero_si512()));
    V plow=free&~(saturated&(ra|rb|rc|rd));
    V U=N&~Y&near(plow&near(free)); // H59,84,87 need Q and ordinary P
    // All boundary H except U and D must be H4/H5, plain, or chain-adjacent
    // to a plain H. Away from interior I each such plain H expends one slack.
    V W=B&~(D|U|near(I));
    int wa=cnt(W&E)-1-sa,wb=cnt(W&~E)-1-sb;
    BF_NEED(wa<=2*sb && wb<=2*sa,5);
    V G=U&near(A&qlow); // H59 and H84 are followed/preceded by QHHQ
    BF_NEED(any(G&E)&&any(G&~E)&&cnt(U)>=3,6);
    V bridge=G&near(plow&near(plow&near(U)));
    even&=(any(bridge&E)?E:_mm512_setzero_si512())|
          (any(bridge&~E)?~E:_mm512_setzero_si512());
    BF_NEED(any(even),7);
    BF_NEED(cnt(N&E)>=8 && cnt(N&~E)>=8,8);
    BF_NEED(cnt(D&E)>=4 && cnt(D&~E)>=4,9);
    // Only R next to a triple can pay one of the reserved slacks.
    V w0=W&~(R&near(triple));
    BF_NEED(cnt(w0&E)<=1+da+2*sb && cnt(w0&~E)<=1+db+2*sa,10);
    // Each slack used to serve two W sites needs a boundary H touching both.
    V twin=B&two(W);
    BF_NEED(wa<=sb+cnt(twin&~E) && wb<=sa+cnt(twin&E),11);
    V F=X&~Y;
    BF_NEED(cnt(two(F)&H)+16<=2*(xa+xb),12);
    return true;
}
#undef BF_NEED
}
#endif
