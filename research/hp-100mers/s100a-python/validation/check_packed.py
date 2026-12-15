"""Direct comparisons of all fifteen half fields, including ragged ranges."""
from collections import Counter
import numpy as np

def main(m):
    rng=np.random.default_rng(2745)
    want=np.array([10,8,1,2,2,3,2,2,1,1,1],np.int16)
    size=1500
    def make():
        ids=rng.permutation(size).astype(np.int32)
        v=rng.integers(0,20,(15,size),dtype=np.int8)
        v[:4,:size//2]%=4
        v[:,0]=0
        v[4:,0]=want
        v[:,1]=55
        v[:4,2:20]=0
        v[4:,2:20]=want[:,None]
        return ids,v
    ta,t=make()
    ba,b=make()
    mirror=(rng.integers(0,6,size,dtype=np.uint16),rng.integers(0,6,size,dtype=np.uint16))
    p=np.array([1,0,3,2,*range(4,15)])
    # Include a product large enough to force striping.
    top=rng.integers(1,151,170,dtype=np.int32)
    bot=rng.integers(1,151,170,dtype=np.int32)
    top[0]=503
    bot[0]=653
    left=rng.integers(0,size+1-top)
    right=rng.integers(0,size+1-bot)
    left[0]=right[0]=0
    left=left.astype(np.int32)
    right=right.astype(np.int32)
    slack=rng.integers(0,14,(4,len(top)),dtype=np.int8)
    slack[2:]%=7
    slack[:,0]=13,13,6,6
    A=left,top,ta,t
    B=right,bot,ba,b
    expected=Counter()
    for i,j,u,v,s in zip(left,right,top,bot,slack.T):
        accept=np.ones((u,v),bool)
        for k in range(15):
            x=t[k,i:i+u,None].astype(np.int16)
            y=b[p[k],None,j:j+v].astype(np.int16)
            accept &= (x+y<=s[k]) if k<4 else (x+y>=want[k-4])
        accept &= (mirror[0][ta[i:i+u],None]+mirror[1][ba[None,j:j+v]]<=5)
        x,y=np.where(accept)
        expected.update(zip(ta[i+x].tolist(),ba[j+y].tolist()))
    assert len(expected)>100
    for prepacked in (False,True):
        def pack(X,d):
            if not prepacked:return X
            return (*X[:3],m['setup_side'](X,d)|(mirror[d][X[2]].astype(np.uint64)<<60))
        seen=Counter()
        for x,y in m['raw_pairs'](pack(A,0),pack(B,1),slack,None,mirror):
            seen.update(zip(x.tolist(),y.tolist()))
        assert seen==expected
        print('Packed fields',len(want)+4,'prepacked',prepacked,'pairs',int(top@bot),'survivors',sum(seen.values()))
