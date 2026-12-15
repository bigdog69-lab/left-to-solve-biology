"""Direct controls for the canonical perimeter join. Keep assertions enabled."""
from collections import Counter
import numpy as np
pc=np.bitwise_count

def control(upper,lower,lib,budget=22):
    """Check the compressed join against a dense pair test on a small subset."""
    def paint(b):
        h=b[:,7:].T.copy()
        p=np.zeros(h.shape[1],np.int32)
        q=np.zeros((2,h.shape[1]),np.int32)
        d=np.zeros_like(q)
        for r,x in enumerate(h):
            above=h[r+1] if r+1<len(h) else np.uint16(0)
            below=h[r-1] if r else np.uint16(0)
            p+=pc(x&~above)+pc(x&~(x>>1))
            if not r:continue
            X=~x&((above&below)|((x<<1)&(x>>1))|((above|below)&((x<<1)|(x>>1))))
            I=x&above&below&(x<<1)&(x>>1)
            for k,par in enumerate((0x155,0x2aa)):
                q[(r+k)%2]+=pc(X&par)
                d[(r+k)%2]+=pc(I&par)
        return h,p,q,d
    def mark(v,y,ia,ib):
        h,p,q,d=v
        x=h[0,ia]
        above=h[1,ia]
        below=y[0][0,ib]
        l,r=x<<1,x>>1
        X=~x&((above&below)|(l&r)|((above|below)&(l|r)))
        I=x&above&below&l&r
        qq=q[:,ia]+np.stack((pc(X&0x155),pc(X&0x2aa)))
        dd=d[:,ia]+np.stack((pc(I&0x155),pc(I&0x2aa)))
        return qq,dd,X,I
    a=upper[0,0]
    L=lib["prepare"](upper,True)
    R=lib["prepare"](lower,False)
    zero=int(upper[0,1])+int(lower[0,0])-int(lower[0,1])
    assert zero in (27,28)
    odd=zero==28
    g,h,w=lib["census"](L,R,int(a),[],odd)
    # This reference compares physical rows directly without grouping.
    u,v=paint(upper),paint(lower)
    x,y=u[0][0],v[0][0];p,q=u[1],v[1]
    c=p[:,None]+q[None,:]-pc(x[:,None]&y[None,:])
    d=(2*p-pc(x)-pc(x&~(x>>1)))[:,None]
    e=(2*q-pc(y)-pc(y&~(y>>1)))[None,:]
    fit=(d<=c)&(e<c)&(c<=budget)&((d!=c)|(2*int(a)>=55+pc(x[:,None])))
    cover=(np.bitwise_or.reduce(u[0],axis=0)[:,None]|np.bitwise_or.reduce(v[0],axis=0)[None,:])&1
    i,j=np.nonzero(fit&(cover>0))
    tx,td,tq,ti=mark(u,v,i,j)
    bx,bd,bq,bi=mark(v,u,j,i)
    Q=np.array([4,5] if odd else [5,4],np.int32)[:,None]
    powers=np.vstack([tx+bx[::-1]-Q,Q+9-td-bd[::-1]])
    valid=(powers>=0).all(axis=0)
    assert int(valid.sum())==w[2]
    nv=lib["SLOTS"]
    xi,xo,si,so=powers[:,valid]
    slots=(xi>0).astype(np.int32)+2*(xo>0)
    if nv==16:slots+=4*(si>0)+8*(so>0)
    else:assert nv==4
    def check(b,S,F,ia,ib,y,X,I,charges):
        a=ia[valid]*nv+slots
        m=len(b)*nv
        live=np.zeros(m,bool);live[a]=1
        flags=np.zeros((4,m),np.uint16)
        masks=np.zeros((4,m),np.uint16)
        for k,M in enumerate((y[ib],1023-y[ib],X,I)):
            np.bitwise_or.at(masks[k],a,M[valid])
            np.maximum.at(flags[k],a,charges[k,valid].astype(np.uint16))
        deg=np.repeat(np.arange(len(S[6]),dtype=np.int32),S[6])
        key=np.empty(len(b),np.int32);key[S[8]]=deg
        which=(nv*key[:,None]+np.arange(nv)).ravel()
        assert np.array_equal(F.masks[which]!=0,live)
        assert np.array_equal(F.slack[:,which],flags)
        for k in range(4):assert np.array_equal((F.masks[which]>>(10*k))&1023,masks[k])
    check(upper,L,g,i,j,y,bq,bi,powers)
    check(lower,R,h,j,i,x,tq,ti,powers[[1,0,3,2]])
    def score(h,lo,up,x0,i0,slack,pre,local_odd):
        assert local_odd==(odd if pre else not odd)
        return np.ones(h.shape[1],bool),slack
    joined=np.zeros((len(upper),len(lower)),np.int32)
    for t,s,sl in lib["families"](upper,lower,score):
        parents=np.repeat(np.arange(sl.shape[1]),t[1]*s[1])
        start=(t[1]*s[1]).cumsum()-t[1]*s[1]
        p,q=np.divmod(np.arange(len(parents))-start[parents],s[1][parents])
        top=t[0][parents]+p;bottom=s[0][parents]+q
        ti=t[2][top];bi=s[2][bottom]
        assert np.all(t[3][:,top]>=sl[:,parents])
        assert np.all(s[3][[1,0,3,2]][:,bottom]>=sl[:,parents])
        assert np.all((t[3][:2,top]>0)==(sl[:2,parents]>0))
        assert np.all((s[3][[1,0]][:,bottom]>0)==(sl[:2,parents]>0))
        np.add.at(joined,(ti,bi),1)
        assert np.all(joined[ti,bi]==1)
        joined[ti,bi]+=sl[:,parents].astype(np.int32).T@np.array([1,32,1024,32768])
    truth=np.zeros_like(joined)
    truth[i[valid],j[valid]]=1+powers[:,valid].T@np.array([1,32,1024,32768])
    assert np.array_equal(joined,truth)
    # Exercise the complete join with a neutral score and compare the
    # multiset against an independent calculation using the uncompressed rows.
    def neutral(h,*args):
        n=h.shape[1]
        cost=np.zeros((15,n),np.int8)
        cost[4:]=15
        return np.ones(n,bool),cost
    stats=np.zeros(12,np.int64)
    received=Counter()
    for data in lib['boards'](upper,lower,neutral,lib['families'],stats):
        received.update(map(tuple,data.T.tolist()))
    expected=Counter()
    tied=0
    for l,r in zip(i[valid],j[valid]):
        top=list(map(int,upper[l,7:]))
        bot=list(map(int,lower[r,7:]))
        while not top[-1]:top.pop()
        while not bot[-1]:bot.pop()
        rows=top[::-1]+bot
        height=len(rows)
        width=max(rows).bit_length()
        if height<width or height+width>22 or height>18 or height*width<64:continue
        flip=lambda t:int(f'{t:0{width}b}'[::-1],2)
        if (rows[-1],rows[0])>(flip(rows[-1]),flip(rows[0])):continue
        # Recompute the cut from the other end, including a central
        # row in the reversed upper part when an equality occurs.
        cost=prev=0
        hist=[]
        for z in reversed(rows):
            runs=(z&~(z<<1)).bit_count()
            cost+=runs+(z&~prev).bit_count()
            hist.append(2*cost-runs-z.bit_count())
            prev=z
        other=sum(z.bit_count() for d,z in zip(hist,reversed(rows)) if d<=cost)
        assert other<=a
        pts=[(x,y) for y,z in enumerate(rows) for x in range(width) if z>>x&1]
        assert len(pts)==55
        if other==a:
            tied+=1
            if 2*sum(y for x,y in pts)>55*(height-1):continue
        if height==width:
            def spread(axis):
                return 55*sum(p[axis]**2 for p in pts)-sum(p[axis] for p in pts)**2
            if spread(1)>spread(0):continue
        expected[tuple(rows+[0]*(18-height))]+=1
    assert expected==received
    return np.array((len(upper)*len(lower),len(i),int(valid.sum()),tied,sum(expected.values())),np.int64)

def run(lib, groups=None,budget=22):
    assert __debug__
    if groups is None:groups=lib['buckets']()
    total=np.zeros(5,np.int64)
    seen=set()
    for a,e,u,b in groups:
        if a>36:break
        if (a,e) not in ((28,14),(31,15),(31,16),(35,17),(36,18)):continue
        y=int(b[0,1])
        if a==35 and y!=10:continue
        upper=u[::max(1,len(u)//768)][:768]
        lower=b[::max(1,len(b)//768)][:768]
        chk=control(upper,lower,lib,budget)
        total+=chk
        seen.add((int(upper[0,1])+int(lower[0,0])-y)==28)
        print(a,e,y,*chk,flush=True)
        del u,b
    print('totals',*total,flush=True)
    assert min(total)>0 and seen=={False,True}
