"""Compare all packed sweep domains from the previous and optimized programs."""
import hashlib
from pathlib import Path
import runpy
import sys
import numpy as np

if not __debug__: raise RuntimeError('Keep assertions enabled')
base=Path(__file__).resolve().parents[2]
new=Path(__file__).resolve().parents[1]/'candidate/run.py'
if len(sys.argv)>1:
    new=Path(sys.argv[1])
    base=Path(sys.argv[2])
prior=base/'s100a-families/candidate/run.py'
valid=runpy.run_path(str(base/'s100a-python/validation/check_domains.py'))['positives'](base/'tests/walk.txt.gz')
rng=np.random.default_rng(20261215)

def monitor(src):
    text=src.read_text()
    print('Program SHA256',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
    logs=[]
    def record(masks,ids,ok):
        digest=hashlib.sha256()
        for x in (ids,ok,*masks[7:]):
            digest.update(x.tobytes())
        logs.append((len(ids),digest.digest()))
    body=text[text.index('def _checkerboard_screen'):text.index('def word_late')]
    marker='            def union(ids):'
    assert body.count(marker)==1
    body=body.replace(marker,'            record(masks,ids,ok)\n'+marker)
    env=dict(record=record,np=np)
    exec(body,env)
    return env['_word_filters'],logs

def modify(h,n):
    rows,k=h.shape
    h=h.copy()
    # Pick an H and a vacancy of its checkerboard color by independent
    # random scores, then move that H. Keep the 28 / 27 color counts.
    for i in range(0,k,2048):
        t=h[:,i:i+2048]
        y,x=np.indices((rows,n))
        y=y.ravel()
        x=x.ravel()
        bit=(np.uint16(1)<<x.astype(np.uint16))
        p=(t[y]&bit[:,None])!=0
        side=(x+y)&1
        j=np.arange(t.shape[1])
        colors=rng.integers(2,size=len(j))
        s=side[:,None]==colors
        f=rng.random(p.shape)
        a=(f*p*s).argmax(0)
        b=(f*(~p)*s).argmax(0)
        assert p[a,j].all() and not p[b,j].any()
        assert (side[a]==side[b]).all()
        t[y[a],j]^=bit[a]
        t[y[b],j]^=bit[b]
    return h

old,lo=monitor(prior)
current,lc=monitor(new)
for (n,r,f),(m,t,g) in zip(old,current,strict=True):
    assert (n,r)==(m,t)
    h=valid[:r,(valid.max(0)<1<<n)&~valid[r:].any(0)]
    for k in range(4):
        if k:h=modify(h,n)
        lo.clear()
        lc.clear()
        x=f(h);y=g(h)
        assert np.array_equal(x,y) and lo==lc
        if not k:assert x.all()
        print('Frame',n,r,'changes',k,'layouts',len(x),'passing',x.sum(),'domain sets',sum(z[0] for z in lo),flush=True)
print('All per-round masks, active layout indices and final decisions matched.')
