"""Count Q19 alternatives before pairing. The comparison uses the dense sample."""
import sys, os, resource, hashlib
from pathlib import Path
import numpy as np

assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=(v.parent/'candidate/run.py').read_text()
print('SHA256',hashlib.sha256(src.encode()).hexdigest(),flush=True)
stats=np.zeros(9,np.int64)
def observe(valid,ss,at,miss,live):
    local=np.bincount(at[live & ~miss],minlength=len(ss))
    other=np.bincount(at[live & miss],minlength=len(ss))
    assert np.all(other<=1)
    stats[:]+=np.array([len(ss),len(at),live.sum(),((local+other)==0).sum(),
                        ((local>0)&(other==0)).sum(),((local==0)&(other==1)).sum(),
                        ((local>0)&(other==1)).sum(),(local==1).sum(),(local>1).sum()],np.int64)
def count_only(top,bot,slack,tally,*args):
    tally[0]+=slack.shape[1]
    tally[1]+=(top[1].astype(np.int64)*bot[1]).sum()
    yield from ()
marker='        valid[ss]&=o<100'
assert src.count(marker)==1
m=dict(__name__='observe',observe=observe)
exec(compile(src.replace(marker,'        observe(valid,ss,at,miss,live)\n'+marker),'<candidate>','exec'),m)
m['raw_pairs']=count_only
targets={(28,14,13),(31,15,12),(35,17,10),(38,19,9)}
total=np.zeros(12,np.int64)
for a,e,x,y in m['buckets']():
    key=(a,e,int(y[0,1]))
    if key not in targets:continue
    targets.remove(key)
    before=stats.copy()
    assert not list(m['boards'](x[::8].copy(),y[::8].copy(),m['score'],m['families'],total))
    print('Group',*key,'counters',*(stats-before),flush=True)
    if not targets:break
assert not targets and total[3]==239561311
assert stats[0]==stats[3:7].sum() and stats[7:].sum()==stats[4]+stats[6]
print('Nonempty families',total[0],'represented pairs',total[1])
print('Half entries',stats[0],'branches',stats[1],'live',stats[2])
print('Rejected',stats[3],'local only',stats[4],'opposite only',stats[5],'either',stats[6])
print('Single live local site',stats[7],'multiple',stats[8])
print('Repeated half entries are counted in each class. No member pairs generated.')
