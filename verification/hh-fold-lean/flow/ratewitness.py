"""Prepare dyadic witness inputs for HHRate.Witness from the reference integer data.

The Lean checker verifies every input, irrespective of its source.
"""
import math
from pathlib import Path

def ball(x): return '⟨%d,%d⟩' % tuple(x)
def series(P,row):
    bits=P+64
    mask=2**(bits-1)
    code=0
    for k,(c,r) in enumerate(row):
        if not (-mask <= c < mask and 0 <= r < 2*mask):
            raise ValueError((k,c,r))
        code += (c+mask+(r<<bits))<<(k*2*bits)
    return f'HHRate.unpackSeries {P} {hex(code)}'
def target(P,g):
    return '!['+',\n    '.join(series(P,row) for row in g)+']'
fac=math.factorial
def red(c,r,d,offset=0):
    return ((c+offset)//d,r//d+2) if c or r else (0,0)
def lo(x):return x[0]-x[1]
def hi(x):return x[0]+x[1]
def lh(l,h):return ((l+h)//2,h-(l+h)//2)
def neg(q):return (-q[0],q[1])
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return add(a,neg(b))
def scale(q,n,d):return red(q[0]*n,q[1]*abs(n),d)
def hull(a,b):return lh(min(lo(a),lo(b)),max(hi(a),hi(b)))
def enclose(l,h):return lh(lo(l)//(1<<64),-((-hi(h))//(1<<64)))
def mul(x,y,X):
    c,r=x;a,b=y
    return red(c*a,abs(c)*b+r*(abs(a)+b),X,X//2)

def build(P,U,V,K):
    X,A=2**P,2**(P+64)
    N=1+(V-U)//(X//2)
    pts=[U+(V-U)*j//N for j in range(N+1)]
    S=max(1,max((abs(a*X-y)*8-1)//(d*X) for y in (U,V)
             for a,d in ((10,10),(25,10),(30,10),(0,18))).bit_length())
    expN=44 if P==128 else 56
    ecoN=(90 if P==128 else 110)+max(abs(U),abs(V))*11//(10*X)
    def piece(u,v):return (u,v,S,expN,ecoN)
    from fastend import natural
    ex,em=natural(X,A,S,expN,ecoN,K)
    def exp(u,v,a,d):return enclose(ex(v,a,d),ex(u,a,d))
    def recip(D):
        q=[lh(X**2//hi(D[0]),-((-X**2)//lo(D[0])))]
        for j in range(1,len(D)):
            C=R=0
            for (a,s),(b,t) in zip(D[1:],reversed(q)):
                C+=a*b;R+=abs(a)*t+s*(abs(b)+t)
            q.append(mul(neg(q[0]),red(C,R,X,X>>1),X))
        return q
    def seg(u,v):
        n=[enclose(a,b) for a,b in zip(em(v,10),em(u,10))]
        m=[enclose(a,b) for a,b in zip(em(v,25),em(u,25))]
        xh=exp(u,v,30,10)
        d=[scale(xh,(-8)**i,5**i*fac(i)) for i in range(K)];d[0]=add(d[0],(X,0))
        return piece(u,v),xh,n,m,d,[recip(n),recip(m),recip(d)]
    parts=[seg(u,v) for u,v in zip(pts,pts[1:])]
    out=parts[0][-1]
    for s in parts[1:]:
        out=[[hull(a,b) for a,b in zip(r,t)] for r,t in zip(out,s[-1])]
    bn,bm,ah=[exp(U,V,0,d) for d in (80,18,20)]
    result=[[] for _ in range(6)]
    for k in range(K):
        an=scale(out[0][k],(-8)**k,10*5**k)
        am=scale(out[1][k],(-8)**k,5**k)
        b=scale(bn,(-16)**k,8*80**k*fac(k))
        c=scale(bm,4*(-16)**k,18**k*fac(k))
        h=scale(ah,7*(-16)**k,100*20**k*fac(k))
        for i,y in enumerate((an,add(an,b),am,add(am,c),h,add(h,out[2][k]))):
            result[i].append(y)
    return piece(U,V),parts,out,bn,bm,ah,result

def validate(w,g):
    return [(a,k,lo(x)-lo(y),hi(y)-hi(x))
            for a,(row,expected) in enumerate(zip(w[-1],g,strict=True))
            for k,(y,x) in enumerate(zip(row,expected,strict=True))
            if lo(x)>lo(y) or hi(x)<hi(y)]

def display(P,w,prefix):
    def pair(*v):return '⟨'+','.join(v)+'⟩'
    def pc(b):return pair(*map(str,b))
    def ser(y):return series(P,y)
    def bounds(y):return pair(*map(ser,y))
    v,parts,q,bn,bm,ah,_=w
    lines=[]
    names=[]
    for i,(b,xh,en,em,dh,j) in enumerate(parts):
        name=f'{prefix}Seg{i}'
        lines.append(f'def {name} : HHRate.Segment := '+
                    pair(pc(b),ball(xh),ser(en),ser(em),ser(dh),bounds(j)))
        names.append(name)
    union=names[0]+'.q' if len(names)==1 else bounds(q)
    lines.append(f'def {prefix}Witness : HHRate.Witness := '+
                 pair(pc(v),'['+','.join(names)+']',union,ball(bn),ball(bm),ball(ah)))
    return lines
