"""Rebuild the final placement multisets, verify their hashes, and check every difference."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys,runpy
import numpy as np
if not __debug__:raise RuntimeError("Enable assertions")
v=Path(__file__).resolve().parent
def read(name,key):
    lines=(v/(name+'.txt')).read_text().splitlines()
    assert lines[-1]=='Group complete. No global interval.'
    return next(line.split() for line in lines if line.startswith(key))
def verify(mode,data):
    log='group-'+mode
    n=len(data)//36
    assert len(data)==36*n
    assert read(log,'Direct checks ')==['Direct','checks',str(n),'sorted','SHA256',sha256(data).hexdigest()]
    return Counter(data[j:j+36] for j in range(0,len(data),36))
def profile(label):
    # Add counters only on the second run. Inputs, walk checks, and the
    # placement multiset digest must match the corresponding first run.
    script=v/'full_group.py'
    s=script.read_text()
    marker='    fn=m[\'place\']'
    assert s.count(marker)==1
    instrument="""
    metrics={}
    g=m['check_boards'].__globals__
    def timed(name):
        original=g[name]
        def run(*a,**kw):
            if name=='late' and not kw.get('refine',False):
                return original(*a,**kw)
            t=time.process_time()
            value=original(*a,**kw)
            elapsed=time.process_time()-t
            metrics[name][0]+=elapsed
            metrics[name][1]+=1 if name=='place' else a[0].shape[1]
            return value
        metrics[name]=[0.,0]
        return run
    for name in ('preliminary','word_late','late'):
        g[name]=timed(name)
    fn=timed('place')"""
    slot="print('Group complete."
    assert s.count(slot)==1
    show="""    for stage,(cost,count) in metrics.items():
        print('Phase',stage,'inputs',count,'CPU',round(cost,3))
"""
    env=dict(__file__=str(script),__name__='instrumented')
    exec(compile(s.replace(marker,instrument).replace(slot,show+slot),str(script),'exec'),env)
    assert env['sys'].argv[1]==label
    return env

if len(sys.argv)==3:
    label=sys.argv.pop(1)
    dst=Path(sys.argv[1])
    assert label in ('prior','revised')
    sys.argv[1]=label
    m=profile(label)
    data=b''.join(sorted(m['final']))
    verify(label,data)
    (dst/(label+'.bin')).write_bytes(data)
elif len(sys.argv)==2:
    dst=Path(sys.argv[1])
    left,right=(verify(s,(dst/(s+'.bin')).read_bytes()) for s in ('prior','revised'))
    old=v.parents[1]/'s100a-lookup/candidate/run.py'
    place=runpy.run_path(str(old))['place']
    print('Placement SHA256 source',sha256(old.read_bytes()).hexdigest())
    print('Common with multiplicities',sum((left&right).values()))
    for label,c in [('removed',left-right),('added',right-left)]:
        for data in c:
            board=np.frombuffer(data,dtype='<u2').tolist()
            assert len(board)==18
            assert place(board) is None
        print(label,'occurrences',sum(c.values()),'distinct',len(c),'successful placements 0')
    print('Both final multisets match their first-run hashes.')
else:raise ValueError('Pass an optional version and a scratch directory.')
