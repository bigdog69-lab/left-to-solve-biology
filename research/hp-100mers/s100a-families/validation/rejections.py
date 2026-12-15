"""Revisit every rejected family in the two samples with the member-level comparator."""
import hashlib,os,resource,time
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
def audit(a,b,gt,gb,keep,prior,slack,mirror,odd):
    left=a[0][keep].astype(np.int64)
    right=b[0][keep].astype(np.int64)
    totals[:2]+=(len(prior),left@right)
    gone=keep.copy()
    gone[keep]=~prior
    if gone.any():
        check=np.zeros(12,np.int64)
        top=m['_emit'](a,gt,gone)
        bottom=m['_emit'](b,gb,gone)
        for i,j in m['raw_pairs'](top,bottom,slack[:,~prior],check,mirror,odd):
            assert len(i)==len(j)==0
        assert check[0]==(~prior).sum() and check[1]==left[~prior]@right[~prior] and check[2]==0
        totals[2:]+=check[:3]
    # Compare all remaining combinations with explicit product indices.
    # A family with one successful cost comparison cannot be excluded
    # as a unit by those costs alone, regardless of the lower bound.
    top=m['_emit'](a,gt,keep)
    bottom=m['_emit'](b,gb,keep)
    size=left*right
    assert np.all(size>0)
    ends=size.cumsum()
    k=0
    passed=np.zeros(len(size),np.int64)
    while k<len(size):
        stop=max(k+1,int(np.searchsorted(ends,(ends[k-1] if k else 0)+500000,side='right')))
        ns=size[k:stop]
        assert ns.sum()<2000000
        family=np.repeat(np.arange(k,stop),ns)
        q=np.arange(len(family))-(ends-size)[family]+(ends[k-1] if k else 0)
        i,j=np.divmod(q,right[family])
        lhs=top[3][top[0][family]+i]
        rhs=bottom[3][bottom[0][family]+j]
        # Decode the two costs and compare without any guard arithmetic.
        valid=np.ones(len(q),bool)
        bit=0
        for z,w in enumerate((*m['_width'],4)):
            budget=slack[z,family] if z<4 else (5 if z==15 else m['_minima'][z-4])
            mask=(1<<w)-1
            valid&=(((lhs>>bit)&mask)+((rhs>>bit)&mask))<=budget
            bit+=w
        assert bit==64
        passed[k:stop]=np.bincount(family[valid]-k,minlength=len(ns))
        k=stop
    assert (passed[~prior]==0).all()
    lost=passed==0
    limit[stride]+=(len(passed),size.sum(),lost.sum(),size[lost].sum(),passed.sum())

s=src.read_text()
point='            prior=_family_ok(t,u,slack)'
assert s.count(point)==1
s=s.replace(point,point+'\n            audit(a,b,gt,gb,keep,prior,slack,mirror,odd)')
m=dict(__name__='instrumented',audit=audit)
exec(compile(s,src,'exec'),m)
dense={(28,14,13),(31,15,12),(35,17,10),(38,19,9)}
results={64:np.zeros(5,np.int64),8:np.zeros(5,np.int64)}
raw={64:0,8:0}
limit={64:np.zeros(5,np.int64),8:np.zeros(5,np.int64)}
n=0
def one(u,v):
    upper=m['board_data'](u,False)
    lower=m['board_data'](v,True)
    w,t=lower[1],lower[3]
    r=m['rev10'][t]
    need=np.zeros_like(t)
    for k in range(5,10):need+=t>(r>>(10-k))
    mirror=np.minimum(5,10-upper[1]),np.where(t<=(r>>(10-w)),0,need),upper[7],lower[7]
    stats=np.zeros(12,np.int64)
    def log(*x):stats[3]+=x[2]
    for top,bottom,slack in m['families'](u,v,m['score'],log,mirror):
        stats[0]+=len(top[1])
        stats[1]+=top[1].astype(np.int64)@bottom[1]
    return stats[:4]
for a,e,x,y in m['buckets']():
    key=a,e,int(y[0,1])
    n+=1
    for stride in (64,8):
        if stride==8:
            if key not in dense:continue
            dense.remove(key)
        totals=np.zeros(5,np.int64)
        check=one(x[::stride].copy(),y[::stride].copy())
        assert np.array_equal(check[:2],totals[:2]-totals[2:4])
        if stride==8:print('Dense group',*key,*totals,flush=True)
        results[stride]+=totals
        raw[stride]+=check[3]
    del x,y
assert n==245 and not dense and raw=={64:35332053,8:239561311}
for k,z in results.items():
    print('Stride',k,'families',z[0],'represented',z[1],'rejected families',z[2],'rejected pairs',z[3],'member passes among rejected',z[4])
    a,b,c,d,e=limit[k]
    assert a==z[0] and b==z[1] and c>=z[2] and d>=z[3]
    print('Stride',k,'all-fail families',c,'all-fail pairs',d,'member passes',e)
print('Rechecked both samples. No global interval.')
