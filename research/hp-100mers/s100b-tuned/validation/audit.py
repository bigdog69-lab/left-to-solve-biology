"""Compare board stream hashes for the square branch. Supply old and new program filenames."""
import sys,runpy,hashlib,time,resource
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError("Assertions required")
def check(path):
    m=runpy.run_path(str(path))
    c=n=0
    s=hashlib.sha256()
    start=time.process_time()
    for z in m['square_boards'](8192):
        assert z.dtype==np.uint16 and z.shape[0]==17 and z.shape[1]<=8192 and z.flags.c_contiguous
        c+=z.shape[1]
        n+=1
        s.update(z.shape[1].to_bytes(4,'little'))
        s.update(z)
    assert c==219022527
    print(path.name,n,c,s.hexdigest(),round(time.process_time()-start,3),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    return n,c,s.hexdigest()
if __name__=='__main__':
    args=sys.argv[1:]
    assert len(args)>=1
    outcomes=[check(Path(name)) for name in args]
    assert len(set(outcomes))==1
