#ifndef HP_05_FILTER_W11_EXACT
#define HP_05_FILTER_W11_EXACT

#include <immintrin.h>
#include <cstdint>
namespace wexact {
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
// A common neighbor adjacent to distinct sites from masks a and b.
static inline V pair(V a,V b) { return near(a)&near(b)&two(a|b); }
// A walk with k internal sites in the supplied mask. Repeats are allowed.
template<int k> static inline V step(V start, V mask){
    if constexpr(!k)return near(start);
    else return step<k-1>(near(start)&mask,mask);
}
static __attribute__((noinline)) bool initial(const int* rows, int nrows,V& Hb,V& Xb,V& Eb,V& S,bool fix){
    // 32 rows, x in [2,12], 10 empty rows allow a free one-cell fringe above & below.
    V H=pack(rows,nrows);
    V a=left(H), b=right(H), c=above(H), d=below(H);
    V X=two(a,b,c,d)&~H;
    V E=_mm512_set1_epi32(0xaaaa5555u);
    V Y=three(a,b,c,d);
    if(fix)X=Xb;
    // K orthoconvex. Outside K there are at most two neighboring K sites,
    // at most one along each axis. Q sites have degree two and none touch.
    if(any(X&Y))return false;
    V straights=X&((a&b)|(c&d)); // opposite H neighbors force Q
    X&=~near(X); // no Q can border even an omitted X
    if(any(straights&~X))return false;
    if(any(H&two(straights)))return false;
    X&=~near(H&near(straights))|straights;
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
    V qlow=X;
    V obligH=H&near(straights);
    // At zero remaining slack, an R site's only non-H neighbor must
    // actually carry P. Any X touching two such R must therefore be Q.
    V extraQ=X&saturated&two(ra,rb,rc,rd);
    straights|=extraQ;
    if(any(H&two(straights)))return false;
    X&=~near(H&near(straights))|straights;
    V N=(R&near(X))|(B&near(qlow));
    int na=cnt(N&E),nb=cnt(N&~E);
    BF_NEED(na>=10 && nb>=8,1);
    int xa=cnt(X&E),xb=cnt(X&~E);
    BF_NEED(xa>=4 && xb>=5,2);
    V F=X&~Y;
    V conflict=two(F)&H;
    BF_NEED(cnt(conflict&E)<=2*(xb-5) && cnt(conflict&~E)<=2*(xa-4),3);
    V forced=(xa==4?(X&E):_mm512_setzero_si512())|(xb==5?(X&~E):_mm512_setzero_si512());
    forced|=straights;
    if(any(H&two(forced)))return false;
    V free=~(H|forced);
    V plow=free&~(saturated&(ra|rb|rc|rd));
    V ordinary=near(free);
    V U=N&~Y&near(plow&ordinary); // H7,86,97 need Q and ordinary P
    BF_NEED(cnt(U&E)>=2 && any(U&~E),4);
    // Exactly 10 odd and 8 even H touch Q in the string.
    V must=(H&near(forced&F))|(na==10?(N&E):_mm512_setzero_si512())|(nb==8?(N&~E):_mm512_setzero_si512());
    V P=B&~must&near(free&ordinary)&(Y|near(plow&ordinary));
    V plain=I|(B&~must&((sa?E:_mm512_setzero_si512())|(sb?~E:_mm512_setzero_si512())));
    V mid=plain&E&pair(P,N); // H17 and H89
    BF_NEED(cnt(mid)>=2 && cnt(mid&I)>=2-sa,5);
    V E0=P&near(mid); // H16 and H90
    BF_NEED(cnt(E0)>=2,6);
    V D=N&near(N);
    V L=N&near(plain);
    V Q=X&near(L); // All Q except Q8 need an H that links to a plain H.
    BF_NEED(cnt(Q&E)>=4 && cnt(Q&~E)>=4,7);
    V H87=X&pair(N&near(mid),U);
    V H19=X&pair(N&near(mid),L);
    BF_NEED(any(H87) && any(H19) && cnt(H87|H19)>=2,8);
    V LP=P&near(plain);
    BF_NEED(cnt(LP&E)>=3 && cnt(LP&~E)>=2,9); // H16,65,77,83,90
    V H86=U&near(H87);
    V H83=LP&near(free&near(plow&near(H86)));
    BF_NEED(any(H83),10);
    V H98=X&~E&pair(U,L);
    V H97=U&near(H98);
    V H90=E0&step<6>(H97,free);
    V H89=near(H90)&mid;
    V H88=near(H89)&N;
    H87&=near(H88);
    H86&=near(H87);
    H83&=near(free&near(plow&near(H86)));
    BF_NEED(any(H83),11);
    V NP=N&near(P);
    V H8=X&~E&pair(U,NP);
    V H9=N&near(H8);
    V H16=near(mid&near(N&near(H19)))&E0;
    V H10=P&near(H9)&step<5>(H16,free);
    BF_NEED(any(H10),12);
    V AP=X&pair(NP,L);
    V H38=AP&~E;
    V H37=NP&near(H38);
    V H36=P&near(H37);
    V PP=P&near(P);
    V H33=PP&step<2>(H36,free);
    V H32=PP&near(H33);
    V H25=AP&E;
    V H26=NP&near(H25);
    V H27=P&near(H26)&step<4>(H32,free);
    BF_NEED(any(H27),13);
    V DL=X&pair(D,L);
    V DT=D&near(DL);
    V DZ=DT&near(DT);
    BF_NEED(any(DZ),14);
    V H55=DL&E&near(DZ);
    V H58=DL&~E&near(DZ);
    V H44=X&~E&two(L);
    BF_NEED(cnt(H19|H25|H55|H87)>=4 && cnt(H58|H44|H8|H38|H98)>=5,15);
    BF_NEED(cnt(H10|H16|H32|H36|H90)>=5 && cnt(H27|H33|H83)>=3,16);
    H97&=step<6>(H90,free);
    H98&=near(H97);
    H90&=step<6>(H97,free);
    H86&=near(plow&near(free&near(H83)));
    H87&=near(H86);
    H88&=near(H87);
    H89&=pair(H88,H90);
    H90&=near(H89);
    H88&=near(H89);
    H8&=near(H9&near(H10));
    H9&=near(H10)&near(H8);
    V H7=U&near(H8);
    H16&=step<5>(H10,free);
    V H17=mid&pair(H16,N&near(H19));
    H16&=near(H17);
    V H18=N&near(H17)&near(H19);
    H19&=near(H18);
    BF_NEED(any(H17) && any(H89) && cnt(H17|H89)>=2 && cnt((H17|H89)&I)>=2-sa,17);
    BF_NEED(cnt(H88|H90|H16|H18)>=4,18);
    H32&=step<4>(H27,free);
    H33&=near(H32);
    H36&=step<2>(H33,free);
    H37&=near(H36);
    H38&=near(H37);
    H26&=near(H27);
    H25&=near(H26);
    BF_NEED(any(H38)&&any(H25)&&any(H7)&&any(H87)&&any(H98),19);
    BF_NEED(cnt(H19|H25|H55|H87)>=4 && cnt(H58|H44|H8|H38|H98)>=5,20);
    V pE=H10|H16|H32|H36|H90;
    BF_NEED(cnt(pE)>=5 && cnt(H27|H33|H83)>=3,21);
    BF_NEED(cnt(H7|H97|H9|H37|H83|H33|H27)>=7,22);
    V H20=L&near(H19);
    V H24=L&near(H25);
    V H39=L&near(H38);
    V H43=L&near(H44);
    V H54=L&near(H55);
    V H56=DZ&near(H55);
    V H57=DZ&near(H58);
    V H59=L&near(H58);
    V H99=L&near(H98);
    V lnE=H20|H24|H54|H18|H88;
    V lnO=H39|H43|H59|H99; // H43 and H45 share a mask
    BF_NEED(cnt(lnE)>=5 && cnt(lnO)>=5,23);
    BF_NEED(cnt(H7|H9|H37|lnO|H57|H97)>=10 && cnt(lnE|H26|H56|H86)>=8,24);
    BF_NEED(cnt(lnE|H26|H56|H86|pE)>=13,25);
    H20&=step<3>(H24,plain);
    H39&=step<3>(H43,plain);
    BF_NEED(any(H20)&&any(H39),26);
    // Arc consistency on walks with repeated ordinary P sites allowed.
    // A one-cell fringe is exact for every neighbor of an H or Q.
    // Restrict distinct-neighbor and occupancy tests to H and Q.
    V dom[101];
    constexpr int kind[101]={-1,-1,-1,-1,-1,-1,-1,4,1,2,3,-1,-1,-1,-1,-1,3,0,2,1,2,0,0,0,2,1,2,3,-1,-1,-1,-1,3,3,-1,-1,3,2,1,2,0,0,0,2,1,2,0,0,0,0,0,0,0,0,2,1,2,2,1,2,0,0,0,0,0,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,0,0,0,0,0,3,-1,-1,4,1,2,0,3,-1,-1,-1,-1,-1,-1,4,1,2,0};
    const V uq[5]={plain,X,N,P,U};
    for(int i=7;i<=100;++i){
        dom[i]=(kind[i]<0?free:uq[kind[i]])&((i&1)?E:~E);
    }
    dom[7]&=H7;
    dom[8]&=H8;
    dom[9]&=H9;
    dom[10]&=H10;
    dom[16]&=H16;
    dom[17]&=H17;
    dom[18]&=H18;
    dom[19]&=H19;
    dom[20]&=H20;
    dom[24]&=H24;
    dom[25]&=H25;
    dom[26]&=H26;
    dom[27]&=H27;
    dom[32]&=H32;
    dom[33]&=H33;
    dom[36]&=H36;
    dom[37]&=H37;
    dom[38]&=H38;
    dom[39]&=H39;
    dom[43]&=H43;
    dom[44]&=H44;
    dom[54]&=H54;
    dom[55]&=H55;
    dom[56]&=H56;
    dom[57]&=H57;
    dom[58]&=H58;
    dom[59]&=H59;
    dom[83]&=H83;
    dom[86]&=H86;
    dom[87]&=H87;
    dom[88]&=H88;
    dom[89]&=H89;
    dom[90]&=H90;
    dom[97]&=H97;
    dom[98]&=H98;
    dom[99]&=H99;
    dom[45]&=H43;
    for(int it=0;it<3;++it) {
        for(int i=8;i<100;++i) {
            dom[i] &= kind[i]<0 ? near(dom[i-1]) : pair(dom[i-1],dom[i+1]);
            if(!any(dom[i]))return false;
        }
        dom[100]&=near(dom[99]);
        for(int i=99;i>7;--i) {
            dom[i] &= kind[i]<0 ? near(dom[i+1]) : pair(dom[i-1],dom[i+1]);
            if(!any(dom[i]))return false;
        }
        dom[7]&=near(dom[8]);
        V used={},multi={},fixed={};
        for(int i=7;i<=100;++i)if(kind[i]>=0) {
            V a=dom[i];
            int n=cnt(a);
            if(!n)return false;
            if(n==1) {
                if(any(a&fixed))return false;
                fixed|=a;
            }
            multi|=a&used;
            used|=a;
        }
        if(any((H|forced)&~used))return false;
        V single=(H|forced)&~multi;
        for(int i=7;i<=100;++i)if(kind[i]>=0){
            V a=dom[i];
            if(any(single&a)) {
                dom[i]&=single;
                if(cnt(dom[i])>1)return false;
            }
            else if(cnt(a)>1)dom[i]&=~fixed;
        }
    }
    BF_NEED(true,27);
    if(!fix){
        Hb=H;
        Xb=dom[8]|dom[19]|dom[25]|dom[38]|dom[44]|dom[55]|dom[58]|dom[87]|dom[98];
        Eb=E;
        S=forced;
    }
    return true;
}
static inline V lsb(V v){
    unsigned nz=_mm512_test_epi64_mask(v,v);
    return _mm512_maskz_mov_epi64(nz&-nz,v&_mm512_sub_epi64(_mm512_setzero_si512(),v));
}
static __attribute__((noinline)) bool allq(const int* r,int n,V H,V X,V E,V mandatory,V options,int a,int b) {
    if(!a&&!b){
        if(any(H&two(X)))return false;
        return initial(r,n,H,X,E,mandatory,true);
    }
    if(a<0||b<0)return false;
    V rest=options&(a?E:~E);
    while(any(rest)){
        V u=lsb(rest);
        rest^=u;
        options^=u;
        if(allq(r,n,H,X^u,E,mandatory,options,a-(a>0),b-(!a)))return true;
    }
    return false;
}
static inline bool pass(const int* r,int n){
    V H,X,E,mandatory;
    if(!initial(r,n,H,X,E,mandatory,false))return false;
    if(any(mandatory&~X))return false;
    int a=cnt(X&E)-4,b=cnt(X&~E)-5;
    if(a+b>5)return true;
    return allq(r,n,H,X,E,mandatory,X&~mandatory,a,b);
}

#undef BF_NEED
}
#endif
