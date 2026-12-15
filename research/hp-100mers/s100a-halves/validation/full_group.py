"""Compare one complete population group from pairing through exact placement."""
import sys,gc,hashlib,os,resource,runpy,time
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
prior=v.parents[1]/'s100a-classes/candidate/run.py'
for f in (prior,src):
    print(f.parents[1].name,'SHA256',hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
a,b=prior.read_text(),src.read_text()
assert a[a.index('def _build_seams'):a.index('def n(mask)')]==b[b.index('def _build_seams'):b.index('def n(mask)')]
new=runpy.run_path(str(src))
old=runpy.run_path(str(prior))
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
assert len(sys.argv) in (2,3) and sys.argv[1] in ('revised','prior')
for label,m in [('revised',new),('prior',old)]:
    if label!=sys.argv[1]:continue
    # Record every layout reaching the final placement check, including
    # multiplicities, independently of ordering or batch boundaries.
    final=[]
    fn=m['place']
    def record(board):
        final.append(np.asarray(board,dtype='<u2').tobytes())
        return fn(board)
    m['check_boards'].__globals__['place']=record
    print('Starting',label,flush=True)
    gc.collect()
    tally=np.zeros(12,np.int64)
    start=time.process_time()
    def stream():
        global before
        it=m['boards'](u,b,m['score'],m['families'],tally)
        before=0.0
        while True:
            t=time.process_time()
            batch=next(it,None)
            before+=time.process_time()-t
            if batch is None:break
            yield batch
    assembled,prelim,packed=m['check_boards'](stream(),'narrow',None)
    seconds=time.process_time()-start
    assert tally[3]==tally[7]==1763851224 and tally[4]==tally[2]
    print(label,'families',tally[0],'represented',tally[1],'packed',tally[2],'assembled',assembled,'CPU',round(seconds,3),'assembly CPU',round(before,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    print('Direct checks',len(final),'sorted SHA256',hashlib.sha256(b''.join(sorted(final))).hexdigest())
    if len(sys.argv)==3:(Path(sys.argv[2])/(label+'.bin')).write_bytes(b''.join(sorted(final)))
print('Group complete. No global interval.')
