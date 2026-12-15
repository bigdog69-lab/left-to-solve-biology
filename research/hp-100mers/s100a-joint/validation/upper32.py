"""Recheck the 12 groups of upper population 32 in seven independent jobs."""
import ast,hashlib,os,platform,resource,runpy,time,sys
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
src=v.parents[1]/'s100a-halves/candidate/run.py'
sha=hashlib.sha256(src.read_bytes()).hexdigest()
ref=v.parents[1]/'s100a-python/validation/census22.txt'
expected={}
for line in ref.read_text().splitlines()[:-1]:
    key=tuple(map(int,line.split()[:3]))
    assert key not in expected
    expected[key]=ast.literal_eval(line[line.index('['):line.index(']')+1])[2]
assert len(expected)==245 and sum(expected.values())==145036294074
def jobs():
    largest=sorted((k for k in expected if k[0]==32),key=lambda k:(-expected[k],k))
    assert len(largest)==12
    parts=[[(k,j,2)] for k in largest[:2] for j in range(2)]
    parts.extend([[],[]])
    for k in largest[2:]:
        i=min((4,5),key=lambda n:sum(expected[z[0]] for z in parts[n]))
        parts[i].append((k,0,1))
    # Split the odd lower-row indices of the second-largest group in two.
    k=largest[1]
    parts[3]=[(k,1,4)]
    parts.append([(k,3,4)])
    return parts
def run(job):
    assert len(os.sched_getaffinity(0))==1 and 0<=job<7
    print('Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
    print('SHA256',sha,flush=True)
    resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
    start=time.monotonic()
    m=runpy.run_path(str(src))
    keep=jobs()[job]
    stats=np.zeros(12,np.int64)
    def selected():
        d=m['SeamStore']()
        for key in list(d.part):
            a,e,n=key
            if not any((a==u and e in (k,u-k)) or (a==55-u and e==f) for (u,k,f),_,_ in keep):
                del d.part[key]
        for key,j,step in keep:
            a,e,f=key
            assert (a,e) in d.keys() and e+55-a-f in (27,28)
            u=d.load(a,e,False)
            b=d.load(55-a,f,True)
            x=b[:,7]
            b=b[2*b[:,2]-np.bitwise_count(x)-np.bitwise_count(x&~(x<<1))<22]
            assert len(u)>0 and len(b)>0
            sub=b[j::step].copy() if step>1 else b
            print('Group',*key,'upper',len(u),'lower',len(b),'start',j,'step',step,'count',len(sub),flush=True)
            del b,x
            before=int(stats[3])
            yield from m['boards'](u,sub,m['score'],m['families'],stats)
            pairs=int(stats[3])-before
            if step==1:assert pairs==expected[key]
            print('cut',*key,pairs,'cpu',round(time.process_time(),3),flush=True)
            del u,sub
        assert stats[2]==stats[4] and stats[3]==stats[7]
    m['check_boards'](selected(),'narrow',None)
    print('Complete',job,'raw pairs',stats[3],'packed passes',stats[2])
    print('Wall',round(time.monotonic()-start,3),'CPU',round(time.process_time(),3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':run(int(sys.argv[1]))
