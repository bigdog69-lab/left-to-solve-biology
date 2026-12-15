"""Replay a closed range of upper populations with the full narrow search."""
import ast,hashlib,os,platform,resource,runpy,time,sys
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
first,last=map(int,sys.argv[1:])
assert 28<=first<=last<=54
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
print('Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
start=time.monotonic()
m=runpy.run_path(str(src))
ref=v.parents[1]/'s100a-python/validation/census22.txt'
expected={}
for line in ref.read_text().splitlines()[:-1]:
    key=tuple(map(int,line.split()[:3]))
    assert key not in expected
    if first<=key[0]<=last:
        expected[key]=ast.literal_eval(line[line.index('['):line.index(']')+1])[2]
stats=np.zeros(12,np.int64)
def selected():
    seen=set()
    for a,e,u,b in m['buckets']():
        if not first<=a<=last:continue
        key=a,e,int(b[0,1])
        assert key not in seen
        seen.add(key)
        before=int(stats[3])
        yield from m['boards'](u,b,m['score'],m['families'],stats)
        pairs=int(stats[3])-before
        assert pairs==expected[key]
        print('cut',*key,pairs,'cpu',round(time.process_time(),3),flush=True)
    assert seen==set(expected) and stats[2]==stats[4] and stats[3]==stats[7]==sum(expected.values())
m['check_boards'](selected(),'narrow',None)
print('Complete for upper populations',first,'through',last,'only. No global interval.')
print('Groups',len(expected),'raw pairs',stats[3],'packed passes',stats[2])
print('Wall',round(time.monotonic()-start,3),'CPU',round(time.process_time(),3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
