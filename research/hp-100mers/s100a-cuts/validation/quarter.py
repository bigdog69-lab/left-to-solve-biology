"""Replay one disjoint residue class of the lower halves in group (38, 19, 9)."""
import hashlib,os,platform,resource,runpy,time,sys
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
sha=hashlib.sha256(src.read_bytes()).hexdigest()
j=int(sys.argv[1])
assert 0<=j<4 and len(os.sched_getaffinity(0))==1
print('Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
print('SHA256',sha,flush=True)
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
start=time.monotonic()
m=runpy.run_path(str(src))
stats=np.zeros(12,np.int64)
def selected():
    d=m['SeamStore']()
    for key in list(d.part):
        if key[:2] not in ((38,19),(17,9)):del d.part[key]
    u=d.load(38,19,False)
    b=d.load(17,9,True)
    x=b[:,7]
    b=b[2*b[:,2]-np.bitwise_count(x)-np.bitwise_count(x&~(x<<1))<22]
    assert (len(u),len(b))==(193701,1672366)
    sub=b[j::4].copy()
    print('Group 38 19 9 upper',len(u),'lower',len(b),'start',j,'step 4 count',len(sub),flush=True)
    del d,b,x
    yield from m['boards'](u,sub,m['score'],m['families'],stats)
    assert stats[2]==stats[4] and stats[3]==stats[7]
m['check_boards'](selected(),'narrow',None)
print('Complete quarter',j,'raw pairs',stats[3],'packed passes',stats[2])
print('Wall',round(time.monotonic()-start,3),'CPU',round(time.process_time(),3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
