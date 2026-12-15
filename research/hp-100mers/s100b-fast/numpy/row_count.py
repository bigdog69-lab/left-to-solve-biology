"""NumPy-only reconstruction of relaxed S100b graph counts.

Run with Python 3.12 via python -I row_count.py 10 or python -I row_count.py 11.
This checks the row-count subproblem only. It does not establish optimality.
The initial quotas come from the 56 H (28 per color), 8 Q (4 per color)
and 26 H with no chain P neighbor (13 per color) of S100b. The budget is
half-perimeter 22. No precomputed data or native helper is read.
"""
import resource
import sys
import time
from collections import defaultdict

import numpy as np

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
W=int(sys.argv[1]) if len(sys.argv)>1 else 10
assert W in (10,11)
N=56;P=22;M=1<<W;Q=8
st=time.process_time()

def log(*a): print("%.3fs %dM"%(time.process_time()-st,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024),*a,flush=True)
a=np.arange(M,dtype=np.int32)
rev=np.asarray([int(format(int(i),f'0{W}b')[::-1],2)for i in a],dtype=np.int32)
pc=np.asarray([int(i).bit_count()for i in a],np.uint8)

# x is the preceding row, y the new row. Read rows with the low bit on the left.
# t tracks uncertain sites in y. For H, these have three known H neighbors.
# For non-H, these have one known H neighbor. Exactly known candidates are ready.
# A pair (y,t) and its reflection share a state. The low bit of Z records the flip.

def setup():
    x=a[:,None];y=a[None,:]
    l=(y<<1)&(M-1);r=y>>1
    ready=~y&((l&r)|(x&(l|r)))
    t=(x&y&l&r)|(~y&(l|r|x)&~ready)
    k=y*M+t;r=rev[y]*M+rev[t]
    both=np.minimum(k,r)
    cost=pc[y&~x]+pc[y&~(y<<1)]
    if W==11:
        # In the genuine 11 by 11 case every row and column of H+Q is an interval.
        # Any horizontal H gap contains one solitary Q. It cannot have vertical H
        # or Q neighbors, or share a flanking H with another Q two cells away.
        gap=np.array([((1<<int(i).bit_length())-(i&-i))^i if i else 0 for i in range(M)],np.int32)
        ban=gap&((gap<<1)|(gap<<2))
        bad=(ban[x]|ban[y]|(gap[x]&y)|(gap[y]&x)|(gap[x]&gap[y]))!=0
        both[bad]=0;cost[bad]=77
    states,where=np.unique(both,return_inverse=True)
    z=where.reshape((M,M)).astype(np.int32)*2+(r<k)
    cost[0,0]=77
    area=np.zeros((W+1,P+1),np.uint8)
    for k in range(W+1):
        for d in range(P+1):area[k,d]=max(j*min(W,k+d-j)for j in range(d+1))
    md=np.asarray([[np.searchsorted(area[k],n)for n in range(N+1)]for k in range(W+1)],np.uint8)
    return states//M,states%M,z.ravel(),ready.astype(np.int32).ravel(),cost,md
X,T,Z,R,C,D=setup();S=len(X);F=int(np.argmax(X>0))
log('setup',S,F)

# Pre-sort new rows by feasibility threshold, for each x. If j more nonempty
# rows follow y, the remaining budget d permits at most d-j new vertical runs.
# D[k,m] is a lower bound on d when k sites in y must accommodate m future H.

def order(n):
    art=np.where(pc<=n,D[pc,n-pc.astype(np.int32)],77).astype(np.uint8)
    cost=C+art
    idx=np.argsort(cost,kind='stable').astype(np.int32)
    count=np.bincount((a[:,None]*256+cost).ravel(),minlength=M*256).reshape(M,256)[:,:P+1]
    return (idx+a[:,None]*M).ravel(),np.cumsum(count.T,axis=0,dtype=np.int32)

def arcs(v,idx,L):
    L=L[X[v]]
    v=v[L>0];L=L[L>0]
    if len(v)==0:return
    for k in range(0,len(v),4096):
        b=v[k:k+4096];l=L[k:k+4096]
        offset=l.cumsum(dtype=np.int32)-l
        row=np.repeat(np.arange(len(b),dtype=np.int32),l)
        j=idx[np.arange(len(row),dtype=np.int32)+(X[b]*M-offset)[row]]
        d=C.ravel()[j]
        y=j&(M-1)
        yield b,row,j,d,y,offset

# Reachability is acyclic. A nonempty y decreases the residual population n.
# An empty y preserves n but forces the next y to be nonempty. Within each
# (n,d) bucket, x!=0 is therefore processed first in forward order.

def reach():
    V=np.zeros((N+1,P+1,S),np.bool_)
    V[N,P,0]=True
    work=0
    for n in range(N,0,-1):
        ds=np.nonzero(V[n].any(axis=1))[0]
        if len(ds)==0:continue
        oi,ns=order(n)
        for d in ds:
            u=V[n,d]
            for f,t in ((F,S),(0,F)):
                v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                    V[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]=True
                    work+=len(row)
        if n%56==0:log('n',n,work)
    log('reach',V.sum(),work)
    return V

# Uncolored lower bound. Column j gives the minimum number of future H
# interiors subject to j additional possible Q sites. Values >=63 mean
# impossible, and 63 + 56 < 256 leaves an exact uint8 bound at every step.

def costs(V):
    idx=np.zeros(V.shape,np.int32)
    idx[V]=np.arange(V.sum(),dtype=np.int32)+1
    U=np.full((int(V.sum())+1,Q+1),63,np.uint8);U[idx[0][V[0]],0]=0
    qrange=np.arange(Q+1,dtype=np.int32)[None,:]
    for n in range(1,N+1):
        ds=np.nonzero(V[n].any(axis=1))[0]
        if len(ds)==0:continue
        oi,ns=order(n)
        for d in ds:
            u=V[n,d]
            for f,t in ((0,F),(F,S)):
                v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                    assert o[-1]<len(row)
                    ch=idx[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]
                    x=j>>W;t0=T[b][row]&y
                    dc=pc[R[j]]+pc[t0&~x];di=pc[t0&x]
                    ru=U[ch[:,None],np.maximum(0,qrange-dc[:,None])]+di[:,None]
                    U[idx[n,d,b]]=np.minimum.reduceat(ru,o,axis=0)
        if n%56==0:log('cost',n)
    log('root',U[idx[N,P,0]])
    return idx,U

# For a state z, h counts H remaining on the checker color matching the
# next row's even bit positions. q,r are the two candidate deficits and i,j
# are the two interior allowances. Fields occupy 16,5,3,3,4,4 bits.

def pack(z,h,q,r,i,j):
    return z.astype(np.int64)+(h.astype(np.int64)<<16)+(q.astype(np.int64)<<21)+(r.astype(np.int64)<<24)+(i.astype(np.int64)<<27)+(j.astype(np.int64)<<31)

def unpack(t):
    return tuple(((t>>s)&m).astype(np.int32) for s,m in ((0,65535),(16,31),(21,7),(24,7),(27,15),(31,15)))

# For exact addition, reject an aggregation if its largest group size times
# its largest operand could overflow unsigned 64-bit arithmetic.

def agg(records):
    if not records:return np.empty(0,np.int64),np.empty(0,np.uint64)
    key=np.concatenate([r[0] for r in records])
    cnt=np.concatenate([r[1]for r in records])
    o=np.argsort(key)
    key=key[o];cnt=cnt[o]
    a=np.r_[0,np.flatnonzero(key[1:]!=key[:-1])+1]
    assert int(cnt.max())*int(np.diff(np.r_[a,len(key)]).max()) < 1<<64
    return key[a],np.add.reduceat(cnt,a)

def follow(n,d,key,cnt,oi,ns,idx,U):
    v,h0,q0,r0,i0,j0=unpack(key)
    L=ns[d,X[v]]
    good=np.flatnonzero(L)
    for k in range(0,len(good),1024):
        b=good[k:k+1024];l=L[b]
        offset=l.cumsum(dtype=np.int32)-l
        row=np.repeat(np.arange(len(b),dtype=np.int32),l)
        j=oi[np.arange(len(row),dtype=np.int32)+(X[v[b]]*M-offset)[row]]
        row=b[row].astype(np.int32)
        x=j>>W; y=j&(M-1)
        p0=(T[v[row]]&y)
        B=p0&~x; F=p0&x
        h=h0[row]-pc[y&0x555]
        i=i0[row]-pc[F&0xaaa];e=j0[row]-pc[F&0x555]
        q=np.maximum(0,q0[row]-pc[R[j]&0x555]-pc[B&0xaaa])
        r=np.maximum(0,r0[row]-pc[R[j]&0xaaa]-pc[B&0x555])
        rn=n-pc[y].astype(np.int32);rd=d-C.ravel()[j].astype(np.int32)
        z=Z[j]//2
        assert np.all(idx[rn,rd,z]!=0)
        valid=(h>=0)&(h<=rn)&(i>=0)&(e>=0)&(U[idx[rn,rd,z],q+r]<=i+e)
        # Advancing one row swaps checker colors. Reflection in an even strip
        # also swaps colors and cancels the first effect.
        flip=((Z[j]&1)==0) | bool(W%2)
        t=np.flatnonzero(valid)
        destkey=pack(z[t],np.where(flip,rn-h,h)[t],np.where(flip,r,q)[t],np.where(flip,q,r)[t],np.where(flip,e,i)[t],np.where(flip,i,e)[t])
        yield rn[t],rd[t],destkey,cnt[row[t]],len(j)

def solve(idx,U):
    record=defaultdict(list);sz=defaultdict(int)
    key=pack(*map(np.int32,(0,28,4,4,13,13)))
    record[N,P,True]=[(np.atleast_1d(key),np.array([1],np.uint64))]
    final=nodes=edges=allc=0
    for n in range(N,0,-1):
        oi,ns=order(n)
        for d in range(P,-1,-1):
            for empty in (False,True):
                source=(n,d,empty)
                key,cnt=agg(record.pop(source,[]));sz.pop(source,None)
                nodes+=len(key)
                pending=[]
                for rn,rd,t,u,lc in follow(n,d,key,cnt,oi,ns,idx,U):
                    edges+=len(t);allc+=lc
                    if len(t):
                        pending.append((rn*64+rd*2+((t&65535)<F),t,u))
                if not pending:continue
                sel,t,u=map(np.concatenate,zip(*pending))
                sort=np.argsort(sel,kind='stable')
                sel=sel[sort];t=t[sort];u=u[sort]
                split=np.r_[0,np.flatnonzero(sel[1:]!=sel[:-1])+1,len(sel)]
                for a,b in zip(split,split[1:]):
                    s=int(sel[a]);nn=s>>6
                    if not nn:
                        assert int(u[a:b].max())*int(b-a) < 1<<64
                        final+=int(np.sum(u[a:b]));continue
                    k=nn,(s>>1)&31,bool(s&1)
                    record[k].append((t[a:b].copy(),u[a:b].copy()));sz[k]+=int(b-a)
                    if sz[k]>100000:
                        out=agg(record[k]);record[k]=[out];sz[k]=len(out[0])

        if n%8==0:log(n,nodes,edges,allc,sum(sz.values()),final)
    assert not record
    log('FINAL',final,nodes,edges,allc)
    return final
assert S<65536 and X[0]==T[0]==0
if __name__=='__main__':
    V=reach()
    idx,U=costs(V)
    del V
    answer=solve(idx,U)
    assert answer=={10:179308362334,11:98939939182}[W]
    print('Relaxed S100b path count for width',W,'is',answer)
