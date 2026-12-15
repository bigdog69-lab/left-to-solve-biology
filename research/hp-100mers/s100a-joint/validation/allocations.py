"""Diagnostic only. Compare all 16 allocations with the earlier and chosen programs."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import subprocess,os,resource,runpy,sys,time,gc
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
old=v.parents[1]/'s100a-halves/candidate/run.py'
new=v.parent/'candidate/run.py'
def info(label,path):
    print(label,'SHA256',sha256(path.read_bytes()).hexdigest(),flush=True)
    return runpy.run_path(str(path))
def check(path):
    # Check the true subset in addition to the usual witness assertions.
    t=(v/'check_witness.py').read_text()
    point="    ok,c=lib['score'](h,lo,up,across,interior,caps,upper,odd,True,hot)"
    replacement="""    joint=np.zeros(len(args),np.uint16)
    ok,c=lib['score'](h,lo,up,across,interior,caps,upper,odd,True,hot,joint)
    where=sum((y[k]>=0).astype(np.uint16)<<j for j,k in enumerate((19,25,55,87)))
    assert ((joint>>where)&1).all()"""
    assert t.count(point)==1
    prior=sys.argv
    try:
        sys.argv=['check_witness.py',str(path)]
        exec(compile(t.replace(point,replacement),'check_witness.py','exec'),dict(__name__='witness'))
    finally:sys.argv=prior
    print('All true local subsets retained.',flush=True)
with TemporaryDirectory() as tmp:
    alt=Path(tmp)/'alternative.py'
    (alt.parent/'previous.py').write_bytes(old.read_bytes())
    with (v/'allocations.patch').open('rb') as data:
        subprocess.run(['patch','-s','--batch','--fuzz=0','-o','alternative.py','previous.py'],cwd=tmp,stdin=data,check=True)
    prior=info('Previous',old)
    chosen=info('Revised',new)
    experiment=info('Alternative',alt)
    rev=experiment['_qrev']
    assert all(int(x)==int(f'{i:016b}'[::-1],2) for i,x in enumerate(rev))
    check(alt)
if '--witness' in sys.argv:sys.exit()
assert sys.argv[1:] in ([],['--largest'])
key,step=((31,16,12),8) if '--largest' in sys.argv else ((31,15,12),16)
for a,e,u,b in prior['buckets'](*key[:2]):
    if b[0,1]==key[2]:break
assert (a,e,int(b[0,1]))==key
u=u[::step].copy()
b=b[::step].copy()
u.flags.writeable=b.flags.writeable=False
print('Group',*key,'stride',step,len(u),len(b))
seen={}
for name,m in [('Previous',prior),('Alternative',experiment),('Revised',chosen),
               ('Revised',chosen),('Alternative',experiment),('Previous',prior)]:
    gc.collect()
    stats=np.zeros(12,np.int64)
    start=time.process_time()
    counts=m['check_boards'](m['boards'](u,b,m['score'],m['families'],stats),'narrow',None)
    elapsed=time.process_time()-start
    assert stats[3]==stats[7] and stats[2]==stats[4]
    data=tuple(stats[:4])+tuple(counts)
    assert seen.setdefault(name,data)==data
    print(name,'families',stats[0],'represented',stats[1],'packed',stats[2],'raw',stats[3],
          'assembled',counts[0],'late',counts[2],'CPU',round(elapsed,3),flush=True)
assert len({d[3] for d in seen.values()})==1
print('Repeated counts agree. Fixed sample only.')
