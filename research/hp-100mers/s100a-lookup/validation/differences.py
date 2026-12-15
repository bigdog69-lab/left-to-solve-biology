"""Check every differing packed pair in the fixed distance-table timing sample."""
from pathlib import Path
import hashlib, runpy, resource, os
import numpy as np

assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
code=src.read_text()
print('SHA256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
i=code.index('        # The 20 target positions')
j=code.index('        sweep(100,7,-1)',i)
alt=code[:i]+'        sweep(19,7,-1)\n        sweep(19,100,1)\n'+code[j:]
prior=runpy.run_path(str(v.parents[1]/'s100a-q19/candidate/run.py'))
for a,e,u,b in prior['buckets'](31,15):
    if b[0,1]==12:break
assert (a,e,int(b[0,1]))==(31,15,12)
u=u[::8].copy()
b=b[::8].copy()
u.flags.writeable=b.flags.writeable=False
print('Group 31 15 12 stride 8',len(u),len(b),flush=True)

def collect(name,body):
    record=[]
    pairs=[]
    def observe(ids,slots,ok,pre):
        # Fixed ordering of the physical indices and allowance classes.
        record.append((pre,ids.copy(),slots.copy(),ok.copy()))
    def store(U,V,ii,jj,cap):
        pairs.append((ii.astype(np.int64)<<21)|jj)
        return None
    tag='            if getattr(score,\'q19\',False):ok,c=score(*vals,heavy[ix])'
    assert body.count(tag)==1
    body=body.replace(tag,tag.replace(':ok,c=',':\n                ok,c=')+
                      '\n                if heavy[ix].any():observe(i,ss,ok,pre)')
    m=dict(__name__='capture',observe=observe)
    exec(compile(body,name,'exec'),m)
    m['assemble']=store
    stats=np.zeros(12,np.int64)
    assert not list(m['boards'](u,b,m['score'],m['families'],stats))
    words=np.concatenate(pairs)
    assert len(words)==stats[2]==stats[4] and stats[3]==stats[7]
    words.sort()
    assert not (words[1:]==words[:-1]).any()
    print(name,'raw',stats[3],'packed',len(words),'accepted in selected batches',sum(int(z[3].sum()) for z in record),flush=True)
    return record,words

before,x=collect('sweeps',alt)
after,y=collect('table',code)
dropped=added=0
for old,new in zip(before,after,strict=True):
    assert all(np.array_equal(a,b) for a,b in zip(old[:3],new[:3],strict=True))
    dropped+=int((old[3]&~new[3]).sum())
    added+=int((new[3]&~old[3]).sum())
print('Half entries removed',dropped,'added',added,flush=True)
assert dropped-added==24
U=prior['board_data'](u,False)
V=prior['board_data'](b,True)
def diff(label,first,second):
    delta=[]
    for k in range(0,len(first),262144):
        f=first[k:k+262144]
        ix=np.minimum(np.searchsorted(second,f),len(second)-1)
        delta.append(f[second[ix]!=f])
    a=np.concatenate(delta)
    print(label,'packed pair differences',len(a),flush=True)
    def layouts():
        for i in range(0,len(a),24576):
            part=a[i:i+24576]
            top=(part>>21).astype(np.int32)
            bot=(part&0x1fffff).astype(np.int32)
            # Bypass the optional geometric capacity filter. Then use
            # the previous release for the entire remaining search.
            h=prior['assemble'](U,V,top,bot,None)
            if h is not None:yield h
    boards=list(layouts())
    prior['check_boards'](iter(boards),label,None)
    count=0
    for block in boards:
        for row in block.T:
            assert prior['place'](row.tolist()) is None
            count+=1
    print(label,'direct placements',count,'successful 0',flush=True)
diff('removed',x,y)
diff('added',y,x)
print('No differing pair yielded a counterexample. Sample only.')
