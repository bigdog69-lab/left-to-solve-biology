"""Compare one complete population group through assembly, before testing complete boards."""
import gc,hashlib,os,resource,runpy,time
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
code=src.read_text()
print('SHA256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
gate='heavy=(F.masks[keys[begin:begin+len(rows)]]>>40)>=128'
assert code.count(gate)==1
new=runpy.run_path(str(src))
alt=dict(__name__='no_early_split')
exec(compile(code.replace(gate,'heavy=np.zeros(len(rows),bool)'),'<control>','exec'),alt)
def get():
    d=new['SeamStore']()
    for k in list(d.part):
        if k[:2] not in ((38,19),(17,9)):del d.part[k]
    u=d.load(38,19,False)
    b=d.load(17,9,True)
    x=b[:,7]
    b=b[2*b[:,2]-np.bitwise_count(x)-np.bitwise_count(x&~(x<<1))<22]
    assert (len(u),len(b))==(193701,1672366)
    print('Group 38 19 9 upper',len(u),'lower',len(b),flush=True)
    return u,b
u,b=get()
u.flags.writeable=b.flags.writeable=False
for label,m in [('disabled',alt),('enabled',new)]:
    gc.collect()
    tally=np.zeros(12,np.int64)
    start=time.process_time()
    assembled=sum(h.shape[1] for h in m['boards'](u,b,m['score'],m['families'],tally))
    seconds=time.process_time()-start
    assert tally[3]==tally[7]==1763851224 and tally[4]==tally[2]
    print(label,'families',tally[0],'represented',tally[1],'packed',tally[2],'assembled',assembled,'CPU',round(seconds,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
print('Stopped before complete-board screening and placement. No global interval.')
