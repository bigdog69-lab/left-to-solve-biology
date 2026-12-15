"""Compare the distance table with the two original sweeps on identical half-board inputs."""
from pathlib import Path
import hashlib, os, resource, statistics, time
import numpy as np

assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
code=src.read_text()
print('SHA256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
i=code.index('        # The 20 target positions')
j=code.index('        sweep(100,7,-1)',i)
alt=code[:i]+'        sweep(19,7,-1)\n        sweep(19,100,1)\n'+code[j:]
old=dict(__name__='sweeps')
exec(compile(alt,'<sweeps>','exec'),old)
m=dict(__name__='table_observer')
exec(compile(code,str(src),'exec'),m)
new=m['score']
inputs=[]
def capture(*args):
    if args[-1].any():
        inputs.append(tuple(x.copy() if isinstance(x,np.ndarray) else x for x in args))
    return new(*args)
def no_pairs(*args):
    yield from ()
m['_standard_score']=m['score']=capture
m['raw_pairs']=no_pairs
for a,e,u,b in m['buckets'](31,15):
    if b[0,1]==12:
        tally=np.zeros(12,np.int64)
        assert not list(m['boards'](u[::8].copy(),b[::8].copy(),capture,m['families'],tally))
        break
del u,b
assert inputs
print('Group 31 15 12 stride 8 batches with at least one scheduled entry',len(inputs),
      'entries',sum(len(x[-1]) for x in inputs),'scheduled before preliminary tests',sum(x[-1].sum() for x in inputs),flush=True)
def trial(fn):
    before=time.process_time()
    survivors=sum(int(fn(*args)[0].sum()) for args in inputs)
    return time.process_time()-before,survivors
variants={'sweeps':old['score'],'table':new}
timings={k:[] for k in variants}
ref={}
for key in variants:
    ref[key]=trial(variants[key])[1]
for k in range(4):
    for label in (reversed(variants) if k%2 else variants):
        t,n=trial(variants[label])
        timings[label].append(t)
        assert n==ref[label]
        print('Trial',k,label,'accepted',n,'CPU',round(t,4),flush=True)
for label,x in timings.items():
    print('Median',label,'CPU',round(statistics.median(x),4))
print('Timed the entire half scorer on these batches only. No pair generation or placement.')
