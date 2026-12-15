"""Compare first-sweep masks with independently reserved N sites.

Run with no arguments from the checkout or pass a trusted revised program
and the root of the HP research directory. The predecessor supplies
the initial domains. Compute actual adjacency by grid coordinates and
check every decision and domain at the entrance to propagation.
"""
import hashlib
from pathlib import Path
import runpy
import sys

import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
v=Path(__file__).resolve().parent
if len(sys.argv)==3:
    src=Path(sys.argv[1])
    root=Path(sys.argv[2])
else:
    assert len(sys.argv)==1
    src=v.parent/'candidate/run.py'
    root=v.parents[1]
old=root/'s100a-q19/candidate/run.py'
fixed=runpy.run_path(str(root/'s100a-python/validation/check_domains.py'))['positives'](root/'tests/walk.txt.gz')
rng=np.random.default_rng(184)
def observe(path):
    text=path.read_text()
    print('Program SHA256',hashlib.sha256(text.encode()).hexdigest())
    body=text[text.index('def _checkerboard_screen'):text.index('def word_late')]
    hook='        ids=np.flatnonzero(ok)'
    assert body.count(hook)==1
    records=[]
    body=body.replace(hook,'        record((a,b,s,masks,ok))\n        return ok')
    env=dict(record=records.append,np=np)
    exec(body,env)
    return env['_word_filters'],records
def reserve(letters,opposite,color,n,h,count):
    # Directly identify each opposite-color H site adjacent to a
    # candidate Q. Coordinates are checked before forming each edge.
    y=np.zeros_like(opposite)
    for i in range(h):
        for j in range(n):
            p=i*n+j
            if (p&1)==color:continue
            neighbors=0
            for x,z in ((j-1,i),(j+1,i),(j,i-1),(j,i+1)):
                if 0<=x<n and 0<=z<h:
                    neighbors|=1<<((z*n+x)//2)
            y|=((letters&np.uint64(neighbors))!=0).astype(np.uint64)<<(p//2)
    y&=opposite
    y[np.bitwise_count(y)!=count]=0
    return y
def mutate(x,n):
    out=x.copy()
    h,k=x.shape
    for start in range(0,k,2048):
        t=out[:,start:start+2048]
        rows,cols=np.indices((h,n))
        rows,cols=rows.ravel(),cols.ravel()
        bits=np.uint16(1)<<cols.astype(np.uint16)
        has=(t[rows]&bits[:,None])!=0
        side=((rows+cols)&1)[:,None]==rng.integers(2,size=t.shape[1])
        score=rng.random(has.shape)
        add=(score*(side&~has)).argmax(axis=0)
        remove=(score*(side&has)).argmax(axis=0)
        ix=np.arange(t.shape[1])
        assert (has[remove,ix]&~has[add,ix]).all()
        t[rows[remove],ix]^=bits[remove]
        t[rows[add],ix]^=bits[add]
    return out
base,A=observe(old)
test,B=observe(src)
total=removed=restricted=0
for (n,h,f),(m,g,t) in zip(base,test,strict=True):
    assert (n,h)==(m,g)
    x=fixed[:h,(fixed.max(0)<(1<<n))&~fixed[h:].any(0)].copy()
    for step in range(4):
        if step:x=mutate(x,n)
        A.clear();B.clear()
        initial=f(x);actual=t(x)
        if not step:assert actual.all()
        total+=x.shape[1]
        removed+=int((initial&~actual).sum())
        count=0
        for (a,b,s,raw,ok),(u,w,d,new,keep) in zip(A,B,strict=True):
            assert s==d and np.array_equal(a,u) and np.array_equal(b,w)
            count+=len(a)
            odd=raw[19]|raw[25]|raw[55]|raw[87]
            even=raw[8]|raw[38]|raw[44]|raw[58]|raw[98]
            mandatory_even=reserve(odd,b,s,n,h,8)
            mandatory_odd=reserve(even,a,1-s,n,h,10)
            rm=raw[16]&~mandatory_even
            ru=raw[65]&~mandatory_odd
            expect=ok&(np.bitwise_count(rm)>=2)&(np.bitwise_count(ru)>=3)
            assert np.array_equal(expect,keep)
            restricted+=int((ok&((rm!=raw[16])|(ru!=raw[65]))).sum())
            for i in range(7,101):
                expected=rm if i in (16,90) else ru if i in (65,77,83) else raw[i]
                assert np.array_equal(expected,new[i]),(n,h,step,s,i)
        assert count==x.shape[1]
        print('Frame',n,h,'changes',step,'layouts',count,'before',int(initial.sum()),'after',int(actual.sum()))
print('Matched all 94 masks and decisions on',total,'layouts')
print('Prior survivors with restricted masks',restricted,'removed',removed)
