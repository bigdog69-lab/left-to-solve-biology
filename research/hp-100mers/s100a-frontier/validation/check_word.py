"""Check the packed filter on known layouts, plus optional direct sample comparisons."""
import numpy as np
import runpy
from pathlib import Path
from time import process_time
import sys

def check(m,base,samples=()):
    assert __debug__
    h=runpy.run_path(str(base/'s100a-python/validation/check_domains.py'))['positives'](base/'tests/walk.txt.gz')
    for n,d,filt in m['_word_filters']:
        sel=(h.max(0)<(1<<n))&~h[d:].any(0)
        x=h[:d,sel].copy()
        out=filt(x)
        print('positive',n,d,len(out),out.sum(),flush=True)
        assert out.all()
    assert len(m['word_late'](h))==h.shape[1]
    for f in samples:
        h=np.load(f)
        for fun in [m['late'],m['word_late']]:
            t=process_time()
            idx=np.concatenate([j+fun(h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
            print(Path(f).name,h.shape[1],fun.__name__,round(process_time()-t,3),len(idx),flush=True)
            if fun is m['late']:old=idx
            else:
                assert np.isin(idx,old).all()
                extra=np.setdiff1d(old,idx)
                for i in extra:assert m['place'](h[:,i].tolist()) is None
                print('direct negatives',len(extra),flush=True)
if __name__=='__main__':
    check(runpy.run_path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3:])
