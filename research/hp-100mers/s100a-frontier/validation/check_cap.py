"""Check the packed six-row test at all fitting cuts of known positive boards."""
from pathlib import Path
import numpy as np
import runpy
if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
base=v.parents[1]
m=runpy.run_path(str(v.parent/'candidate/run.py'))
w=runpy.run_path(str(v.parent/'width7/search.py'))
# Both use the exact same implementation of this optional test.
def part(path):
    s=path.read_text()
    return s[s.index('CW=(1<<60)'):s.index('def assemble(')].rstrip()
assert part(v.parent/'candidate/run.py')==part(v.parent/'width7/search.py')
controls=runpy.run_path(str(base/'s100a-python/validation/check_domains.py'))
a=controls['positives'](base/'tests/walk.txt.gz')
def check(h,cut,positive):
    n=m['n']
    O=np.array(([0x155,0x2aa] if cut%2 else [0x2aa,0x155])*9,np.uint16)[:,None]
    odd=n(h&O)==28
    o=O ^ ((~odd)*np.uint16(1023))
    assert np.all(n(h&o)==28)
    x,y,i=m['degree'](h)
    x&=~h
    i&=h
    N=h&m['neigh'](x)
    B=h&~(i|N)
    Lo=i&o&~(m['neigh'](N)&m['neigh'](B))
    Le=i&~o&~m['neigh'](B)
    expect=(n(Lo)-n(N&~o)<=3)&(n(Le)-n(N&o)<=1)
    result=np.zeros_like(expect)
    for phase in (True,False):
        idx=np.flatnonzero(odd==phase)
        if not len(idx):continue
        u=np.zeros((len(idx),17),np.uint16)
        t=u.copy()
        u[:,7:7+cut]=h[:cut,idx][::-1].T
        t[:,7:7+min(18-cut,10)]=h[cut:cut+10,idx].T
        assert not np.any(h[cut+10:,idx])
        cap=m['_cap_setup'](u,t,phase)
        result[idx]=m['_cap_test'](cap,np.arange(len(idx)),np.arange(len(idx)))
    assert np.array_equal(expect,result)
    if positive:assert expect.all()
    return len(expect),int(expect.sum())
rng=np.random.default_rng(9125)
for positive in (True,False):
    cnt=kept=0
    for k in range(1,11):
        if positive:
            h=a[:,(~a[k+10:].any(0))&(a.max(0)<1024)].copy()
        else:
            # Random boards have both H count and checkerboard quotas.
            ht=min(18,k+10)
            h=np.zeros((18,4096),np.uint16)
            t=np.arange(4096)
            valid=np.arange(ht*10)
            for p in (0,1):
                cand=valid[(valid//10+valid%10)%2==p]
                for start in [0,2048]:
                    want=28-(p^(start>0))
                    v1=cand[rng.random((len(cand),2048)).argsort(axis=0)[:want]]
                    np.bitwise_or.at(h,(v1//10,t[start:start+2048]),1<<(v1%10))
        n0,n1=check(h,k,positive)
        cnt+=n0;kept+=n1
    print('valid walks' if positive else 'random boards',cnt,'comparisons,',kept,'passed')
# Use a wrapper so the optional packed test does not censor its own inputs.
def broad(*args):
    return w['score'](*args)
stats=np.zeros(12,np.int64)
tot=passed=0
for _,_,u,t in w['buckets']():
    for z in w['boards'](u,t,broad,w['families'],stats):
        for cut in (8,9,10):
            count,good=check(z,cut,False)
            tot+=count
            passed+=good
        if tot>=400000:break
    if tot>=400000:break
assert 0<passed<tot
print('assembled boards',tot,'comparisons,',passed,'passed,',tot-passed,'rejected')
