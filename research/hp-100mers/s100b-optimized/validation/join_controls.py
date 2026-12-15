"""Small scalar references for the packed pair scan and window assembly."""
from collections import Counter
from random import Random
import numpy as np

def check_pairs(raw_pairs):
    rng = np.random.default_rng(330)
    pool = Random(270)
    n = 1000
    ix = rng.permutation(n).astype(np.int32)
    jx = rng.permutation(n).astype(np.int32)
    a = rng.integers(0,6,(10,n),dtype=np.int8)
    b = rng.integers(0,6,(10,n),dtype=np.int8)
    a[2:4] %= 2
    b[2:4] %= 2
    a[:,0] = b[:,0] = 0
    a[8:,0] = 7,1
    a[:,1] = b[:,1] = 56
    for i in range(2,12):
        a[:,i] = a[:,0]
        a[i-2,i] = 16
    desc = [(0,831,0,721,7,7,3,4),(0,20,0,3,0,0,0,0),(0,20,0,3,7,7,7,0)]
    for _ in range(160):
        aa,bb = pool.randrange(975),pool.randrange(975)
        h = pool.randrange(8)
        desc.append((aa,pool.randrange(1,26),bb,pool.randrange(1,26),
                     pool.randrange(8),pool.randrange(8),h,pool.randrange(8-h)))
    off,sz,start,lens,*extra = np.array(desc,dtype=np.int32).T
    slack = np.array(extra,dtype=np.int8)
    hits = Counter()
    # A second test includes nonzero charges in the high four bits.
    xtra = rng.integers(0,6,(2,n),dtype=np.uint16)
    extra_hits = Counter()
    for x,y in raw_pairs((off,sz,ix,a),(start,lens,jx,b),slack,None,xtra):
        extra_hits.update(zip(x.tolist(),y.tolist()))
    for x,y in raw_pairs((off,sz,ix,a),(start,lens,jx,b),slack,None):
        hits.update(zip(x.tolist(),y.tolist()))
    l = a.T.tolist()
    r = b[[1,0,3,2,5,4,7,6,8,9]].T.tolist()
    expected=Counter()
    total=0
    for lo,nl,other,nr,x,y,s,t in desc:
        budgets = x,y,s,t,1+s+2*t,1+t+2*s,1+s+t,1+s+t
        for i in range(lo,lo+nl):
            for j in range(other,other+nr):
                total+=1
                if all(l[i][k]+r[j][k]<=budgets[k] for k in range(8)) and l[i][8]+r[j][8]>=7 and l[i][9]+r[j][9]>=1:
                    expected[int(ix[i]),int(jx[j])]+=1
    assert hits==expected
    assert extra_hits==Counter({(i,j):v for (i,j),v in expected.items() if int(xtra[0,i])+int(xtra[1,j])<=5})
    print('Extra reflection field',total,'survivors',sum(extra_hits.values()))
    print('Packed comparisons',total,'survivors',sum(hits.values()))

def check_window(board_data,assemble):
    rng=Random(314)
    count=0
    for short in [True,False]:
        left=[];right=[];expected=[]
        for i in range(5000):
            w=rng.randrange(1,11)
            nl=rng.randrange(1 if short else 7,11)
            nr=rng.randrange(1,min(17-nl,10)+1)
            r=[rng.randrange(1<<w) for _ in range(nl+nr)]
            r[0]|=1<<(w-1)
            r[-1]|=1
            left.append([0]*7+r[:nl][::-1]+[0]*(10-nl))
            right.append([0]*7+r[nl:]+[0]*(10-nr))
            flip=lambda t: int(f'{t:0{w}b}'[::-1],2)
            if not (len(r)>=w and w+len(r)<=22):continue
            if (r[-1],r[0])>(flip(r[-1]),flip(r[0])):continue
            if len(r)==w:
                # These plumbing tests use arbitrary synthetic masks whose
                # population can differ from 56. Match the fixed coefficient.
                pts=[(x,y-nl) for y,t in enumerate(r) for x in range(w) if t>>x&1]
                def var(j):
                    return 56*sum(p[j]**2 for p in pts)-sum(p[j] for p in pts)**2
                if var(1)>var(0):continue
            expected.append(r+[0]*(17-len(r)))
        ids=np.arange(len(left),dtype=np.int32)
        result=assemble(board_data(np.array(left,np.uint16),False),board_data(np.array(right,np.uint16),True),ids,ids)
        assert np.array_equal(result.T,expected)
        count+=len(expected)
    print('Window cases',10000,'survivors',count)

def check_tables(mod):
    key1,key2,accept=(mod[n]for n in ('_threshold1','_threshold2','_accept'))
    # Compare reflected rows directly, without the reversal table.
    for r in range(1,1024):
        for w in range(r.bit_length(),11):
            flip=int(f'{r:0{w}b}'[::-1],2)
            assert (key1[r]<w)==(r<=flip)
            assert (key2[r]//2<w)==(r<=flip)
            assert (key2[r]==2*w-1)==(r==flip)
    # Check all dimension/threshold combinations by enumerating actual
    # dimensions 1..10 and threshold values 1..11, including unreachable ones.
    upper=np.arange(1100)
    hu,wu,q1=upper//110+1,(upper//11)%10+1,upper%11+1
    cnt=0
    for b in range(2200):
        hb,wb,q2,tie=b//220+1,(b//22)%10+1,(b//2)%11+1,b%2
        w=np.maximum(wu,wb)
        h=hu+hb
        allowed=(h>=w)&(w+h<=22)&((w>q2)|((w==q2)&((tie==0)|(w>=q1))))
        ref=allowed.astype(np.uint8)*(1+(h==w))
        assert np.array_equal(accept[upper*2200+b],ref)
        cnt+=len(ref)
    print('Orientation classes',cnt,flush=True)
