"""Rebuild the fixed samples and check disagreements of the two propagation methods."""
import time,sys,hashlib,runpy
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
root=v.parents[1]
original=runpy.run_path(str(root/'s100a-python/candidate/run.py'))
prior=runpy.run_path(str(root/'s100a-optimized/candidate/run.py'))
m=runpy.run_path(str(v.parent/'candidate/run.py'))
def square():
    arr=[b[:11].copy() for i,b in enumerate(original['square_boards'](8192)) if i%500==0]
    rows=np.concatenate(arr,axis=1)
    assert rows.shape==(11,1561835)
    ids=prior['square_preliminary'](rows)
    return np.pad(rows[:,ids],((0,7),(0,0)))
def narrow():
    g=original['SeamStore']()
    parts=[]
    for a,e,z in ((28,14,13),(28,14,14),(31,15,12),(31,15,11),(36,18,9),(36,18,10)):
        u=g.load(a,e,False)
        b=g.load(55-a,z,True)
        x=b[:,7]
        b=b[2*b[:,2]-np.bitwise_count(x)-np.bitwise_count(x&~(x<<1))<22]
        count=0
        for i,h in enumerate(original['boards'](u,b,original['score'],original['families'],np.zeros(12,np.int64))):
            if i%7:continue
            parts.append(h)
            count+=h.shape[1]
            if count>175000:break
    rows=np.concatenate(parts,axis=1)
    assert rows.shape==(18,1238607)
    return rows[:,prior['preliminary'](rows)]
def compare(h,expected):
    print('Rows',h.shape,hashlib.sha256(h.tobytes()).hexdigest(),flush=True)
    assert h.shape==(18,expected)
    for method in ('word_late','late'):
        t=time.process_time()
        ix=np.concatenate([j+m[method](h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
        print(method,len(ix),'CPU',round(time.process_time()-t,3),flush=True)
        ids=m['late'](h[:,ix],refine=True)
        print('After branching',len(ids),'CPU',round(time.process_time()-t,3),flush=True)
        assert all(m['place'](h[:,i].tolist()) is None for i in ix[ids])
        if method=='word_late':keep=ix
        else:
            rejected=np.setdiff1d(ix,keep)
            assert all(m['place'](h[:,i].tolist()) is None for i in rejected)
            print('Direct placement ruled out all',len(rejected),'additional exclusions',flush=True)
if __name__=='__main__':
    if len(sys.argv)==1 or 'square' in sys.argv:compare(square(),331122)
    if len(sys.argv)==1 or 'narrow' in sys.argv:compare(narrow(),450610)
