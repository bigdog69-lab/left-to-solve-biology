"""Exact signed closure for all truth table rows in parallel."""
from functools import lru_cache

@lru_cache(None)
def columns(n):
    return tuple(sum((s>>j&1)<<s for s in range(1<<n)) for j in range(n))

@lru_cache(5000)
def active(n,P,B):
    U=(1<<(1<<n))-1
    X=columns(n)
    Y=U
    for j in range(n):
        if P>>j&1:Y&=X[j]
        if B>>j&1:Y&=U^X[j]
    row=[]
    for j in range(n):
        width=1<<j
        flip=((Y&X[j])>>width)|((Y&~X[j])<<width)
        if Y!=flip:
            row.append((2*j+((B>>j)&1),Y^flip))
    return row

def negative(P,B):
    n=len(P)
    r=[[0]*(2*n) for i in range(2*n)]
    for i in range(n):
        for j,states in active(n,P[i],B[i]):
            r[j][2*i]=states
            r[j^1][2*i+1]=states
    for v,row in enumerate(r):
        cols=[(i,m) for i,m in enumerate(row) if m]
        for j,src in enumerate(r):
            if a:=src[v]:
                for i,b in cols:src[i]|=a&b
                if src[j^1]:return True
    return False
