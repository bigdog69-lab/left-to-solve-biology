#pragma once
#include <immintrin.h>
#include <stdint.h>
namespace sweep {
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
#ifdef DIAG
inline uint64_t counts[80];
#define RULE(i,x) do{if(!(x))return false;++counts[i];}while(0)
#else
#define RULE(i,x) do{if(!(x))return false;}while(0)
#endif
}
