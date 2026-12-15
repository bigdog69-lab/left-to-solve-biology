"""Count scheduling choices and possible cache hits on the four dense samples."""
import hashlib
import os
import resource
import runpy
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parents[1]/'s100a-q19/candidate/run.py'
code=src.read_text()
print('Original SHA256',hashlib.sha256(code.encode()).hexdigest(),flush=True)

# Keep the old order and early tests fixed to isolate the scheduling rule.
# Do not execute the selected sweeps, member products, or placement.
point="            if getattr(score,'q19',False):ok,c=score(*vals,heavy[ix])"
assert code.count(point)==1
code=code.replace(point,"""            global physical,slot,weight
            physical=i
            slot=ss%16
            weight=word>>40
"""+point)
point="    ss=np.flatnonzero(valid if hot is None else valid&hot[idx])"
assert code.count(point)==1
code=code.replace(point,"""    sel=np.flatnonzero(valid)
    take=idx[sel]
    record(physical[take],slot[take],weight[take],up[sel],lo[sel],x0[sel],pre)
    ss=sel[:0]""")
def empty(*args):
    yield from ()
def record(i,slot,w,u,l,x,pre):
    # Physical ID is unique within a side of one group.
    assert len(i)==0 or i.max() < 2**24
    seam=(i.astype(np.uint64)<<30)|((u.astype(np.uint64)>>2)<<20)|((l.astype(np.uint64)>>2)<<10)|(x>>2).astype(np.uint64)
    rows[pre].append(np.array([i,slot,w,seam],np.uint64))
m=dict(__name__='instrumented',record=record)
exec(compile(code,'<measured>','exec'),m)
m['raw_pairs']=empty
slot=np.arange(16,dtype=np.int32)
n=np.bitwise_count(slot).astype(np.int32)
cuts=[np.full(16,128),64<<n,128<<n,256<<n,np.full(16,512)]
totals=np.zeros(4+len(cuts),np.int64)
targets={(28,14,13),(31,15,12),(35,17,10),(38,19,9)}
print('Columns are passing half entries, old split distinct physical rows, rows with seam masks, rows with seam masks and slot, old split entries, class 64, class 128, class 256, flat 512')
for a,e,u,b in m['buckets']():
    key=(a,e,int(b[0,1]))
    if key not in targets:continue
    targets.remove(key)
    rows={True:[],False:[]}
    assert not list(m['boards'](u[::8].copy(),b[::8].copy(),m['score'],m['families'],np.zeros(12,np.int64)))
    block=np.zeros_like(totals)
    for logs in rows.values():
        i,k,w,z=np.concatenate(logs,axis=1)
        act=w>=128
        block+=np.array([len(i),len(np.unique(i[act])),len(np.unique(z[act])),len(np.unique((z[act]<<4)|k[act])),*((w>=c[k]).sum() for c in cuts)],np.int64)
    assert block[3]==block[4]
    print('Group',*key,'counts',*block,flush=True)
    totals+=block
    if not targets:break
assert not targets and totals[4]==443252
print('Total',*totals)
print('Only preliminary entries counted. No global interval.')
