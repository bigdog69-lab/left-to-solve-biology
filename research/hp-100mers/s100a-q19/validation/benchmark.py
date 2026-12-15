"""Compare the prior, early-Q19 disabled and new searches in the same process on the same sampled combinations."""
import sys,runpy,resource,os,time,hashlib
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
source=[v.parents[1]/'s100a-families/candidate/run.py',v.parent/'candidate/run.py']
for p in source:
    print(p.parents[1].name,'SHA256',hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
old,new=map(lambda f:runpy.run_path(str(f)),source)
# Disable only the early Q19 split, retaining the identical later code.
target=source[1].read_text()
gate='heavy=(F.masks[keys[begin:begin+len(rows)]]>>40)>=128'
assert target.count(gate)==1
control=target.replace(gate,'heavy=np.zeros(len(rows),bool)')
skip=dict(__name__='no_early_split')
exec(compile(control,'no_early_split','exec'),skip)
print('No early split SHA256',hashlib.sha256(control.encode()).hexdigest(),flush=True)
def gen(m):
    # The standalone programs use precisely the same generator.
    t=m.read_text()
    return t[t.index('def _build_seams'):t.index('def n(mask)')],t[t.index('def buckets('):t.index('def _upper_odd')]
assert gen(source[0])==gen(source[1])
start=time.process_time()
samples=[]
for a,e,x,y in old['buckets']():
    samples.append((x[::64].copy(),y[::64].copy()))
assert len(samples)==245
del x,y
print('Shared generation CPU',round(time.process_time()-start,3),flush=True)
def measure(m):
    stats=np.zeros(12,np.int64)
    def stream():
        for i,(u,w) in enumerate(samples,1):
            yield from m['boards'](u,w,m['score'],m['families'],stats)
    t=time.process_time()
    c=m['check_boards'](stream(),'narrow',None)
    elapsed=time.process_time()-t
    assert stats[3]==stats[7]==35332053 and stats[2]==stats[4]
    print('Nonempty families',stats[0],'represented pairs',stats[1],flush=True)
    print('Raw pairs',stats[3],'packed passes',stats[2],'CPU',round(elapsed,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    return np.array([stats[2],*c,elapsed])
print('Prior version',flush=True)
prev=measure(old)
print('New version',flush=True)
current=measure(new)
print('New version with early split disabled',flush=True)
counter=measure(skip)
assert np.array_equal(prev[:-1],counter[:-1])
print('Percent reductions vs no early split',*(round(float(x),2) for x in 100*(1-current/counter)))
print('Percent reductions for packed passes, assembled, preliminary, late, CPU',*(round(float(x),2) for x in 100*(1-current/prev)))
print('Comparison of samples only. No global interval.')
