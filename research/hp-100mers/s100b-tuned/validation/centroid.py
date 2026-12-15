"""Compare orientation, moments and row assembly with the previous Python replay."""
from pathlib import Path
import runpy
import numpy as np

def run(old,new):
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    rng=np.random.default_rng(4055)
    count=ties=retained=0
    # Synthetic halves of the given populations with arbitrary row costs.
    # Force ties on the subset satisfying the seam population identity.
    def make(n):
        a=np.zeros((10000,17),np.uint16)
        a[:,0]=n
        a[:,2]=rng.integers(9,17,len(a))
        w=rng.integers(6,10,len(a))
        y=rng.integers(6,9,len(a))
        pts=rng.uniform(size=(len(a),10,10))
        pts[np.broadcast_to(np.arange(10)[None,:,None]>=y[:,None,None],pts.shape)]=2
        pts[np.broadcast_to(np.arange(10)[None,None,:]>=w[:,None,None],pts.shape)]=2
        z=pts.reshape(len(a),-1)
        chosen=np.argsort(z,axis=1)[:,:n]
        z.fill(0)
        z[np.arange(len(a))[:,None],chosen]=1
        a[:,7:]=(z.reshape(len(a),10,10)@(1<<np.arange(10))).astype(np.uint16)
        return a
    for A in range(28,44):
        a,b=make(A),make(56-A)
        if A<=33:
            x=a[:,7]
            y=b[:,7]
            c=np.bitwise_count(x)+np.bitwise_count(x&~(x<<1))
            t=np.bitwise_count(x)==2*A-56
            b[t,2]=a[t,2]-c[t]+np.bitwise_count(x[t]&y[t])
            ties+=t.sum()
        ids=np.arange(len(a),dtype=np.int32)
        def test(m):
            return m['assemble'](m['board_data'](a,False),m['board_data'](b,True),ids,ids)
        left=test(old)
        right=test(new)
        assert np.array_equal(left,right),A
        count+=len(a)
        if left is not None:retained+=left.shape[1]
    print('Assembly comparisons',count,'forced centroid ties',ties,'survivors',retained)

if __name__=='__main__':
    import sys
    run(runpy.run_path(sys.argv[1]),runpy.run_path(sys.argv[2]))
