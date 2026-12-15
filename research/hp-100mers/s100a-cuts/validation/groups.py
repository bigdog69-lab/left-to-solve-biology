"""Replay selected upper H populations. Each job regenerates its own half table."""
import ast,hashlib,os,platform,resource,runpy,time,sys
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
src=v/'partial.py'
sha=hashlib.sha256(src.read_bytes()).hexdigest()
ref=v.parents[1]/'s100a-python/validation/census22.txt'
expected={}
for line in ref.read_text().splitlines()[:-1]:
    key=tuple(map(int,line.split()[:3]))
    assert key not in expected
    expected[key]=ast.literal_eval(line[line.index('['):line.index(']')+1])[2]
assert len(expected)==245 and sum(expected.values())==145036294074
def jobs(start,end):
    sel=[k for k in expected if start<=k[0]<=end]
    counts=[0]*6
    parts=[set() for _ in counts]
    for k in sorted(sel,key=lambda k:(-expected[k],k)):
        j=counts.index(min(counts))
        counts[j]+=expected[k]
        parts[j].add(k)
    assert set.union(*parts)==set(sel)
    assert sum(map(len,parts))==len(sel)
    return parts
def run(first,last,j):
    assert len(os.sched_getaffinity(0))==1 and 0<=j<6
    print('Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
    print('SHA256',sha,flush=True)
    resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
    start=time.monotonic()
    m=runpy.run_path(str(src))
    keep=jobs(first,last)[j]
    stats=np.zeros(12,np.int64)
    def selected():
        seen=set()
        d=m['SeamStore']()
        for key in list(d.part):
            a,e,n=key
            need=any((a==u and e in (k,u-k)) or (a==55-u and e==f) for u,k,f in keep)
            if not need:del d.part[key]
        for a,e,f in sorted(keep):
            key=(a,e,f)
            assert key not in seen and (a,e) in d.keys() and e+55-a-f in (27,28)
            u=d.load(a,e,False)
            b=d.load(55-a,f,True)
            x=b[:,7]
            b=b[2*b[:,2]-np.bitwise_count(x)-np.bitwise_count(x&~(x<<1))<22]
            assert len(u)>0 and len(b)>0
            seen.add(key)
            before=int(stats[3])
            yield from m['boards'](u,b,m['score'],m['families'],stats)
            pairs=int(stats[3])-before
            assert pairs==expected[key]
            print('cut',*key,pairs,'cpu',round(time.process_time(),3),flush=True)
            del u,b,x
        assert seen==keep and stats[2]==stats[4] and stats[3]==stats[7]==sum(expected[k] for k in keep)
    m['check_boards'](selected(),'narrow',None)
    print('Complete',first,last,j,'raw pairs',stats[3],'packed passes',stats[2])
    print('Wall',round(time.monotonic()-start,3),'CPU',round(time.process_time(),3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    first,last,j=map(int,sys.argv[1:])
    assert 28<=first<=last<=54
    run(first,last,j)
