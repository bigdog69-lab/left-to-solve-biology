"""Systematic sample of both streams. A successful sample is not an interval proof."""
import sys,runpy,resource,os,time,hashlib
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
f=Path(__file__).resolve().parents[1]/'candidate/run.py'
if '--program' in sys.argv:f=Path(sys.argv[sys.argv.index('--program')+1])
print('SHA256',hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
m=runpy.run_path(str(f))
def report(*s):print(*s,'cpu',round(time.process_time(),3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
def square():
    n=seen=sample=0
    for i,z in enumerate(m['square_boards'](8192)):
        n+=z.shape[1]
        if i%500==0:
            seen+=z.shape[1]
            sample+=1
            yield z
    assert n==752646079 and seen==1561835
    report('square complete enumeration',n,'sampled for filtering',seen,'batches',sample)
def narrow():
    # Use a deterministic stride of 64 in each half of every group.
    stats=np.zeros(12,np.int64);i=0
    for a,e,u,v in m['buckets']():
        t=u[::64].copy();s=v[::64].copy()
        yield from m['boards'](t,s,m['score'],m['families'],stats)
        i+=1
        if i%25==0:report('sampled groups',i,'raw pairs so far',stats[3])
        del t,s,u,v
    assert i==245 and stats[3]==stats[7] and stats[2]==stats[4]
    report('sampled groups',i,'raw pairs',stats[3],'packed passes',stats[2])
m['check_walk']()
if 'square' in sys.argv or len(sys.argv)==1:
    m['check_boards'](square(),'square',1561835)
if 'narrow' in sys.argv or len(sys.argv)==1:
    m['check_boards'](narrow(),'narrow',None)
report('Systematic sampling complete, no interval reported')
