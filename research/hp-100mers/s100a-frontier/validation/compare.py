"""Compare packed seam half multisets from two standalone search programs."""
from pathlib import Path
import hashlib
import numpy as np
import resource
import sys
import time

def evaluate(path):
    code=Path(path).read_text()
    code=code[code.index('def _build_seams'):].split('def n(mask)')[0]
    env={'np':np}
    exec(code,env)
    start=time.process_time()
    a=env['SeamStore']()
    print('CPU',round(time.process_time()-start,3),'peak KiB',resource.getrusage(0).ru_maxrss,'records',a.num.sum(),flush=True)
    digest=hashlib.sha256(a.num)
    for (x,y,h),parts in sorted(a.part.items()):
        digest.update(bytes([x,y,h]))
        c=np.concatenate([c for c,t in parts])
        if h<=6:
            c.sort()
            digest.update(c)
        else:
            v=np.concatenate([t for c,t in parts],axis=1)
            perm=np.lexsort((*v,c))
            digest.update(c[perm])
            digest.update(v[:,perm].tobytes())
    print('multiset',digest.hexdigest(),flush=True)
    return digest.hexdigest()

if __name__=='__main__':
    assert __debug__ and len(sys.argv)>=3
    result=evaluate(sys.argv[1])
    for path in sys.argv[2:]:
        assert result==evaluate(path)
    print('Identical counts and half multisets in every bucket.')
