"""NumPy meet-in-the-middle generator for the width-ten S100b H-board bound."""
import numpy as np

def _build_seams(store):
    W=10
    M=1<<W
    N=56
    MAXA=55
    P=22
    Q=8
    options=lens=even=odd=ix=None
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
        states,where=np.unique(both,return_inverse=True)
        z=where.reshape((M,M)).astype(np.int32)*2+(r<k)
        cost[0,0]=77
        area=np.zeros((W+1,P+1),np.uint8)
        for k in range(W+1):
            for d in range(P+1):area[k,d]=max(j*min(W,k+d-j)for j in range(d+1))
        md=np.asarray([[np.searchsorted(area[k],n)for n in range(N+1)]for k in range(W+1)],np.uint8)
        return states//M,states%M,z.ravel(),ready.astype(np.int32).ravel(),cost,md
    X,T,Z,R,C,D=setup();S=len(X);F=int(np.argmax(X>0))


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


        return idx,U

    def buildtables():
        nonlocal options,lens,even,odd,ix
        area=np.zeros((W+1,23),np.int16)
        for b in range(23):
            for j in range(b+1):area[:,b]=np.maximum(area[:,b],j*np.minimum(W,np.arange(W+1)+b-j))
        area=area[pc]
        c=pc[a]+pc[a&~(a<<1)]
        y=a[None,:]
        C16=C.astype(np.int16)
        options=np.empty((18,M,M),np.int32)
        lens=np.empty((18,M,57),np.uint16)
        for p in range(18):
            need=56-pc.astype(np.int16)-area[y,np.maximum(22-p-C16,0)]
            need[2*(p+C16)>22+c]=57
            need=np.maximum(need,0)
            options[p]=np.argsort(need,kind='stable').astype(np.int32)+a[:,None]*M
            lens[p]=np.bincount((need+a[:,None]*64).ravel(),minlength=M*64).reshape(M,64)[:,:57].cumsum(1)
        options=options.ravel();lens=lens.reshape(-1,57)
        even=pc[a&0x555];odd=pc[a&0xaaa]
        ix=np.arange(180_000,dtype=np.int32)


    def children(b,idx,U,start=False):
        # x is previous row at column 7, a and e counts. Orientation is physical.
        A,E,p,q,r,i,j,x=b[:8]
        k=p.astype(np.int32)*M+x
        L=lens[k,A]
        n=L.cumsum(dtype=np.int32)
        if not n[-1]:return
        h=0
        while h<len(n):
            base=0 if h==0 else n[h-1]
            z=np.searchsorted(n,base+len(ix),'right')
            assert z>h
            row=np.repeat(np.arange(h,z,dtype=np.int32),L[h:z])
            args=ix[:len(row)]+(k[row]*M-(n[row]-L[row]-base))
            h=z
            t=options[args]
            y=t&(M-1);x0=x[row]
            a0=A[row];aa=a0+pc[y];ee=a0-E[row]+even[y]
            pp=p[row]+C.ravel()[t]
            prev=b[8,row]
            l=(x0<<1)&(M-1); rr=x0>>1
            f=x0&l&rr&prev&y
            g=~x0&(l^rr^prev)&~(l&rr&prev)&y
            yq=R[t]
            qi=r[row]+even[yq]+odd[g]
            ri=q[row]+odd[yq]+even[g]
            ii=j[row]+odd[f];ji=i[row]+even[f]
            id0=idx[56-np.minimum(aa,56),22-pp,Z[t]>>1]
            qneed=(4-np.minimum(qi,4))+(4-np.minimum(ri,4))
            keep=(aa<=MAXA)&(ee<=28)&(aa-ee<=28)&(ii<=13)&(ji<=13)&(U[id0,qneed]+ii+ji<=26)
            if start:keep&=y<=rev[y]
            ids=np.flatnonzero(keep)
            if not len(ids):continue
            out=np.empty((len(b)+1,len(ids)),np.uint16)
            for u,v in enumerate((aa,ee,pp,qi,ri,ii,ji,y)):out[u]=v[ids]
            out[8:]=b[7:,row[ids]]
            yield out

    def add(n,b):
        assert 1<=n<=10 and len(b)==8+n
        key=(b[0]<<5)|b[1]
        order=np.argsort(key,kind="stable")
        key=key[order]
        rows=b[7:7+n]
        code=rows[min(n,6)-1].astype(np.uint64)
        for j in range(min(n,6)-2,-1,-1):
            code=(code<<10)|rows[j]
        code=code[order]
        tail=rows[6:,order] if n>6 else None
        # The leading outer row is at index n-1. If it is palindromic
        # both orientations remain in the traversal, so do not mirror again.
        extra=(rows[-1]!=rev[rows[-1]])[order]
        starts=np.r_[0,np.flatnonzero(key[1:]!=key[:-1])+1,len(key)]
        amounts=np.add.reduceat(extra,starts[:-1],dtype=np.int32)
        for lo,hi,ex in zip(starts,starts[1:],amounts):
            k=int(key[lo]);a,e=k>>5,k&31
            dst=store.part.setdefault((a,e,n),[])
            dst.append((code[lo:hi],tail[:,lo:hi] if tail is not None else None))
            store.num[a,e,0]+=hi-lo
            store.num[a,a-e,1]+=ex

    def visit(n,b):
        add(n,b)
        for child in children(b,idx,U):
            visit(n+1,child)

    assert __debug__ and S<65536 and X[0]==T[0]==0
    V=reach()
    idx,U=costs(V)
    del V
    buildtables()
    store.rev=rev.astype(np.uint16)
    # The extra zero row at the far end represents the empty exterior.
    for child in children(np.zeros((9,1),np.uint16),idx,U,True):
        visit(1,child[:-1])
    del visit  # release the recursive closure and its dynamic-programming tables


class SeamStore:
    """Store halves by (population, seam-local even count).

    load(A,E,top) returns fresh uint16 rows [A,E,p,X0,X1,I0,I1,
    h0,h1,...,h9]. The first board row h0 is adjacent to the join.
    All trailing board rows beyond the outermost occupied row are zero.
    E, X0 and I0 count sites where (row index + bit position) is even.
    With top=True, retain only halves eligible for the top orientation.
    """
    def __init__(self):
        self.part={}
        self.num=np.zeros((57,29,2),np.int64)
        _build_seams(self)
        assert int(self.num.sum())==136786219

    def keys(self):
        a,e=np.nonzero(self.num.sum(2))
        return [(int(x),int(y)) for x,y in zip(a,e)]

    @staticmethod
    def _unpack(rows,out,A,E):
        n=len(rows)
        # A reflected half gets its own parity labels here.
        p=np.zeros(rows.shape[1],np.uint16)
        counts=np.zeros((4,rows.shape[1]),np.uint16)
        for k,x in enumerate(rows):
            above=np.uint16(0) if not k else rows[k-1]
            below=np.uint16(0) if k+1==n else rows[k+1]
            l=x<<1
            r=x>>1
            p+=np.bitwise_count(x&~l)+np.bitwise_count(x&~above)
            q=~x&((l&r)|(above&below)|((l|r)&(above|below)))
            i=x&l&r&above&below
            counts[k&1]+=np.bitwise_count(q&0x155)
            counts[1-(k&1)]+=np.bitwise_count(q&0x2aa)
            counts[2+(k&1)]+=np.bitwise_count(i&0x155)
            counts[3-(k&1)]+=np.bitwise_count(i&0x2aa)
        out[:,0]=A
        out[:,1]=E
        out[:,2]=p
        out[:,3:7]=counts.T
        out[:,7:7+n]=rows.T
        out[:,7+n:]=0

    def load(self,A,E,top=False):
        if not (0<=A<=56 and 0<=E<=28 and 0<=A-E<=28):
            return np.empty((0,17),np.uint16)
        size=int(self.num[A,E,0])+(0 if top else int(self.num[A,E,1]))
        out=np.empty((size,17),np.uint16)
        pos=0
        for mirror in range(1 if top else 2):
            e=A-E if mirror else E
            for n in range(1,11):
                parts=self.part.get((A,e,n))
                if not parts:continue
                code=np.concatenate([p[0] for p in parts])
                tail=np.concatenate([p[1] for p in parts],axis=1) if n>6 else None
                for lo in range(0,len(code),131072):
                    hi=min(len(code),lo+131072)
                    rows=np.empty((n,hi-lo),np.uint16)
                    chunk=code[lo:hi]
                    for k in range(min(n,6)):
                        rows[k]=(chunk>>(10*k))&1023
                    if n>6:rows[6:]=tail[:,lo:hi]
                    if mirror:
                        select=rows[-1]!=self.rev[rows[-1]]
                        rows=self.rev[rows[:,select]].T.copy().T
                    end=pos+rows.shape[1]
                    self._unpack(rows,out[pos:end],A,E)
                    pos=end
        assert pos==size
        return out


"""Independent path count by splitting each layout near half of its perimeter."""
import time,resource
import numpy as np
start=time.process_time()
def out(*x):print(round(time.process_time()-start,2), resource.getrusage(0).ru_maxrss//1024,*x,flush=True)
pc=np.bitwise_count
def side(halves,A,E,top):
    b=halves.load(A,E,top)
    n=len(b)
    if not n:return None
    sigs=np.empty(n,np.uint64)
    for lo in range(0,n,131072):
        hi=min(n,lo+131072)
        p,q,r,i,j,x,a=np.ascontiguousarray(b[lo:hi,2:9].T)
        l=(x<<1)&1023; u=x>>1
        t=(a&l&u&x)|(~x&(a^l^u)&~(a&l&u))
        z=p.astype(np.uint64)
        for bits,v in ((10,x),(10,t),(5,q),(5,r),(5,i),(5,j)):
            z<<=bits;z|=v
        if top:
            last=b[lo:hi,7]
            for far in b[lo:hi,8:].T:
                last=np.where(far,far,last)
            assert np.all(last<=halves.rev[last])
            z|=(last!=halves.rev[last]).astype(np.uint64)<<45
        sigs[lo:hi]=z
    del b
    if top:
        # Reflect the entire board to include the missing cases with a
        # larger outer top mask. This changes the color key on both halves.
        # A palindromic outer row is already represented both ways.
        v,n=np.unique(sigs,return_counts=True);del sigs
        z=n*(1+(v>>45).astype(np.int64));v&=(1<<45)-1
        vote=np.argsort(v,kind='stable')
        sorted_v=v[vote]
        start=np.r_[0,np.flatnonzero(sorted_v[1:]!=sorted_v[:-1])+1]
        s=sorted_v[start]
        m=np.add.reduceat(z[vote],start)
    else:
        s,m=np.unique(sigs,return_counts=True)
    group,pos,k=np.unique(s>>30,return_index=True,return_counts=True)
    px=group.astype(np.int32)
    x=px&1023
    p=px>>10
    t=(s.astype(np.int32)>>20)&1023
    q=(s.astype(np.int32)>>15)&31
    r=(s.astype(np.int32)>>10)&31
    i=(s.astype(np.int32)>>5)&31
    j=s.astype(np.int32)&31
    if not top:q,r,i,j=r,q,j,i
    val=q+(r<<8)+((13-i)<<16)+((13-j)<<24)
    return x,p,pos.astype(np.int32),k.astype(np.int32),t,val,m
def expand(l):
    assert l.min(initial=0)>=0 and l.sum(dtype=np.int64)<2**31
    ends=l.cumsum(dtype=np.int32)
    rows=np.repeat(np.arange(len(l),dtype=np.int32),l)
    sub=np.arange(len(rows),dtype=np.int32)-(ends-l)[rows]
    return rows,sub
def scores(A,B,a,b,parity):
    x,p,o,k,t,v,m=A
    row,off=expand(k[a])
    index=o[a[row]]+off
    after=B[0][b[row]]&t[index]
    xx=x[a[row]]
    g=after&~xx;h=after&xx
    val=v[index]+pc(g&parity).astype(np.int32)+(pc(g&(1023-parity)).astype(np.int32)<<8)-(pc(h&parity).astype(np.int32)<<16)-(pc(h&(1023-parity)).astype(np.int32)<<24)
    # Fields in this 32-bit score are 8-bit lanes, with a 13-site offset.
    # An individual half may exceed 13 interiors when joined. Such rows
    # cannot be counted, so discard these before unsigned comparison.
    pos=(val.view(np.uint32)&np.uint32(0x80808080))==0
    order=np.argsort((row.astype(np.uint64)<<32)|val.astype(np.uint32),kind='stable').astype(np.int32)
    order=order[pos[order]]
    if not len(order):
        return np.zeros(len(a),np.int32),np.zeros(0,np.int32),np.zeros(0,np.int64)
    yy=val[order];g=row[order]
    z=np.r_[0,np.flatnonzero((yy[1:]!=yy[:-1])|(g[1:]!=g[:-1]))+1].astype(np.int32)
    wts=np.add.reduceat(m[index[order]],z)
    hz=np.bincount(g[z],minlength=len(a)).astype(np.int32)
    return hz,yy[z],wts

work=np.zeros(7,np.int64)
def tight(left,right):
    x,p,o,k,t,v,m=left
    y,h,u,z,w,j,n=right
    e=2*p-pc(x)-pc(x&~(x<<1))
    f=2*h-pc(y)-pc(y&~(y<<1))
    ans=0;pairs=0;sigs=0
    for offset in range(0,len(x),500):
        cost=p[offset:offset+500,None]+h[None,:]-pc(x[offset:offset+500,None]&y[None,:])
        a,b=np.where((cost<=22)&(e[offset:offset+500,None]<=cost)&(f[None,:]<cost))
        a=a.astype(np.int32)+offset;b=b.astype(np.int32)
        bound=(k[a].astype(np.int64)*z[b]).cumsum()
        stop=0
        while stop<len(a):
            lo=stop
            stop=max(lo+1,int(np.searchsorted(bound,(bound[lo-1] if lo else 0)+2300000,side='right')))
            ar=a[lo:stop];br=b[lo:stop]
            l1,b1,w1=scores(left,right,ar,br,0x155)
            l2,b2,w2=scores(right,left,br,ar,0x2aa)
            products=l1.astype(np.int64)*l2
            assert products.sum() < 2**31 and products.max(initial=0) < 2**31
            row,off=expand(products.astype(np.int32))
            if not len(row):continue
            ia=(l1.cumsum(dtype=np.int32)-l1)[row]+off//l2[row]
            ib=(l2.cumsum(dtype=np.int32)-l2)[row]+off%l2[row]
            total=b1[ia]+b2[ib]
            keep=((total.view(np.uint32)+np.uint32(0x73737c7c))&np.uint32(0x80808080))==np.uint32(0x80808080)
            ans+=int(w1[ia[keep]]@w2[ib[keep]])
            pairs+=int(keep.sum());sigs+=len(row)
            # Work estimates if each bucket of half-boards is reused.
            a1=ia[keep];b1=ib[keep]
            l=w1[a1];r=w2[b1]
            work[:]+=np.array((l.sum(),r.sum(),w1[np.bincount(a1,minlength=len(w1))>0].sum(),
                 w2[np.bincount(b1,minlength=len(w2))>0].sum(),(l*r)[(l+r)<128].sum(),(l*r)[(l+r)<512].sum(),(l*r)[(l+r)<2048].sum()))

    return ans,pairs,sigs
def verify():
    data=SeamStore();out('halves',int(data.num.sum()))
    tot=np.zeros(3,np.int64)
    for a,e in data.keys():
        if not data.num[a,e,0]:continue
        right=side(data,56-a,28+e-a,False)
        if right is None:continue
        left=side(data,a,e,True)
        ans=tight(left,right)
        tot+=ans
        if ans[0]:out(a,e,*ans,tot[0])
        del left,right
    out('total',*tot)
    out('weighted-work',*work)
    assert int(tot[0])==179308362334
if __name__=='__main__':verify()
