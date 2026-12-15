"""Read the final placement multisets, verify their hashes, and check every difference."""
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
if len(sys.argv)==2:
    dst=Path(sys.argv[1])
    left,right=(verify(s,(dst/(s+'.bin')).read_bytes()) for s in ('prior','revised'))
    old=v.parents[1]/'s100a-classes/candidate/run.py'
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
else:raise ValueError('Pass a scratch directory.')
