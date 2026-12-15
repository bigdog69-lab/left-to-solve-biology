"""Direct exact placement on the changed canonical boards, including repetitions."""
import sys,runpy,time,os,resource
from pathlib import Path
from hashlib import sha256
import numpy as np
if not __debug__:raise RuntimeError("Keep assertions enabled")
v=Path(__file__).resolve().parent
src=v.parents[1]/'s100a-classes/candidate/run.py'
ref=sha256(src.read_bytes()).hexdigest()
parts=12
def summary(label):
    row=next(x.split() for x in (v/'differences.txt').read_text().splitlines() if x.startswith(label+' assembled '))
    return int(row[2]),row[4]
def run(path,i):
    assert 0<=i<parts and len(os.sched_getaffinity(0))==1
    resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
    place=runpy.run_path(str(src))['place']
    print('Prior SHA256',ref)
    start=time.process_time()
    for label in ('removed','added'):
        n,digest=summary(label)
        data=(path/(label+'.bin')).read_bytes()
        assert len(data)==36*n and sha256(data).hexdigest()==digest
        rows=np.frombuffer(data,dtype='<u2').reshape(-1,18)
        batch=rows[i::parts]
        for row in batch:
            result=place(row.tolist())
            if result is not None:raise AssertionError((label,row,result))
        print(label,digest,i,parts,'direct',len(batch),'successful 0',flush=True)
    print('Complete CPU',round(time.process_time()-start,3))
def audit():
    cpu=0.
    print('Prior SHA256',ref)
    totals=dict(removed=0,added=0)
    for i in range(parts):
        lines=(v/f'direct-{i}.txt').read_text().splitlines()
        assert len(lines)==4 and lines[0].split()==['Prior','SHA256',ref]
        assert lines[3].startswith('Complete CPU ')
        cpu+=float(lines[3].split()[-1])
        for label,line in zip(totals,lines[1:3],strict=True):
            n,digest=summary(label)
            size=len(range(i,n,parts))
            assert line==f'{label} {digest} {i} {parts} direct {size} successful 0'
            totals[label]+=size
    for label,count in totals.items():
        assert count==summary(label)[0]
        print(label,'directly tested',count,'successful 0')
    print('Total direct checks',sum(totals.values()),'CPU seconds',round(cpu,3))
    print('All canonical differences checked in the fixed sample.')
if len(sys.argv)==3:run(Path(sys.argv[1]),int(sys.argv[2]))
elif len(sys.argv)==1:audit()
else:raise ValueError("Pass a scratch directory and a partition index, or no arguments for the audit")
