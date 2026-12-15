"""Check the Q19 half filter against explicit self-avoiding walks.

Run with python3 -I validation/check_witness.py from the round directory,
or pass a trusted candidate Python file as the first argument. The check
executes that file with a read-only observer inserted in score(), just
after propagation and before minimizing over the Q19 branches.

The walk supplies exact positions and counts, including the two residues
flanking each HPH center. Every horizontal cut that fits two 10-row halves
is tested in both orientations. One pass uses exact seam information. A
second pass loosens the bounds and tests a mix of hot and cold rows.

The masks must retain the actual position of every residue from 7 to 100
or its outside flag. This is a sampled necessary-condition test. Walks
may repeat and need not reach 48 contacts. Only the row packing and
single-cell adjacency checks enumerate their complete input domains.
"""
from pathlib import Path
from random import Random
import sys
import hashlib
import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'candidate/run.py'
source = path.read_bytes()
print('SHA256', hashlib.sha256(source).hexdigest(), flush=True)
program = source.decode()
point = '        o=np.full(len(ss),100,np.int8)'
assert program.count(point)==1
hook = '        inspect_branch(idx[ss],at,fx,live,masks,outside,len(h),oc,ec)'
program = program.replace(point,hook+'\n'+point)
lib = dict(__name__='instrumented')
exec(compile(program,path,'exec'),lib)
seq = ' '+lib['S100A']
hidx = [i for i in range(1,101) if seq[i]=='H']
qidx = [i for i in range(2,100) if seq[i-1:i+2]=='HPH']
assert qidx==[8,19,25,38,44,55,58,87,98]
assert set(hidx)==set(sum(lib['_ns']+lib['_us']+lib['_rs'],()))
assert set(qidx)==set(sum(lib['_qs'],()))
assert lib['_ext']==set(range(7,101))-set(hidx+qidx)

def bit(x,y):
    return 1<<((x+11*y)//2)

def check_geometry():
    for k in range(2):
        for y in range(10):
            table = lib['_packrow'][k,y]
            for row in range(1024):
                expected = sum(bit(x,y) for x in range(10) if (x+y)%2==k and (row>>x)&1)
                assert int(table[row])==expected
            for x in range(10):
                if (x+y)%2!=k:continue
                expected=sum(bit(i,j) for i in range(10) for j in range(10) if abs(x-i)+abs(y-j)==1)
                actual=lib['_near'](np.uint64(bit(x,y)),k)&lib['_all'][k^1]
                assert int(actual)==expected
    print('Row-mask checks',2*10*1024,'single-site neighbor masks',100,flush=True)

def walks():
    # Random end reversals of a Hamiltonian path on a ten by ten grid.
    rng=Random(891475)
    p=[(x if y%2==0 else 9-x)+1j*y for y in range(10) for x in range(10)]
    for j in range(4000):
        if rng.getrandbits(1):p.reverse()
        k=rng.choice([i for i in range(3,100,2) if abs(p[i]-p[0])==1])
        p[:k]=p[:k][::-1]
        if j%5==0:yield p.copy()
    # Perturb the 48-contact walk, including rotations and exterior P runs.
    moves=lib['WALK48']
    count=0
    for it in range(20000):
        if it%200==0:m=lib['WALK48']
        else:
            a=rng.randrange(99)
            b=rng.randint(a+1,min(99,a+18))
            m=moves[:a]+moves[a:b][::-1]+moves[b:]
        p=[0j]
        for c in m:p.append(p[-1]+dict(R=1,L=-1,U=1j,D=-1j)[c])
        if len(set(p))!=100:continue
        moves=m
        for factor in (1,1j,-1,-1j):
            yield [factor*z for z in p]
        count+=1
        if count==500:break

def cases():
    rng=Random(277261)
    data={}
    for p in walks():
        assert len(p)==len(set(p))==100 and all(abs(u-v)==1 for u,v in zip(p,p[1:]))
        sites=[p[j-1] for j in hidx]
        x0,x1=int(min(z.real for z in sites)),int(max(z.real for z in sites))
        y0,y1=int(min(z.imag for z in sites)),int(max(z.imag for z in sites))
        if x1-x0>=10 or y1-y0>=20:continue
        shift=rng.randrange(10-(x1-x0))
        pts=[(-1,-1)]+[(int(z.real)-x0+shift,int(z.imag)-y0) for z in p]
        h=set(pts[j] for j in hidx)
        height=y1-y0+1
        rows=[sum(1<<x for x,y in h if y==j) for j in range(height)]
        def deg(x,y):return sum((x+i,y+j) in h for i,j in [(1,0),(-1,0),(0,1),(0,-1)])
        # X contains empty sites with at least two H neighbors. Each
        # HPH center consumes one X site. I contains H sites with four
        # H neighbors. Its members must have H chain neighbors only.
        X={(x,y) for x in range(10) for y in range(height) if (x,y) not in h and deg(x,y)>=2}
        I={(x,y) for x,y in h if deg(x,y)==4}
        Q={pts[j] for j in qidx}
        assert Q<=X
        for cut in range(max(1,height-10),min(11,height)):
            for upper in (True,False):
                def project(x,y):return x,cut-1-y if upper else y-cut
                points=[project(x,y) for x,y in pts]
                odd=sum(points[19])%2==0
                face=cut if upper else cut-1
                side=rows[:cut][::-1] if upper else rows[cut:]
                def parity(P,k):return sum(sum(project(x,y))%2==k for x,y in P)
                # Reconstruct the two X omission and two interior
                # shortfall budgets from the entire walk in local colors.
                caps=[parity(X-Q,k) for k in (0,1)]
                caps+=[14-(int(odd)==1-k)-parity(I,k) for k in (0,1)]
                lost=[sum(sum(project(x,y))%2==k and project(x,y)[1]>=0 for x,y in (X-Q)) for k in (0,1)]
                def mask(P):return sum(1<<x for x,y in P if y==face)
                args=(side+[0]*(10-len(side)),rows[face],mask(X),mask(I),caps,lost,points)
                data.setdefault((upper,odd,max(2,len(side))),[]).append(args)
    return data

def test(args,upper,odd,rng,mode):
    arr,face,across,interior,caps,lost,points=zip(*args)
    h=np.asarray(arr,np.uint16).T.copy()
    lo=up=np.asarray(face,np.uint16)
    across=np.asarray(across,np.uint16)
    interior=np.asarray(interior,np.uint16)
    x,y=np.asarray(points,np.int16).transpose(2,1,0)
    caps=np.asarray(caps,np.int8).T
    lost=np.asarray(lost,np.int8).T
    if mode:
        def noise():return rng.integers(0,1024,len(args),dtype=np.uint16)
        lo=lo&noise()
        up=up|noise()
        across|=noise()
        interior|=noise()
        caps=caps+rng.integers(0,3,caps.shape,dtype=np.int8)
    hot=np.ones(len(args),bool) if not mode else rng.integers(0,2,len(args),dtype=np.uint8)>0
    hot[0]=True
    checked=[]
    def inspect_branch(rows,at,fx,live,masks,outside,height,oc,ec):
        assert height==max(2,1+max(np.nonzero(h)[0]))
        # Rows beyond the last retained H row may be treated as exterior.
        interior=(x>=0)&(x<10)&(y>=0)&(y<height)
        offset=np.where(interior,(x+11*y)//2,0).astype(np.uint64)
        expected=np.where(interior,np.uint64(1)<<offset,np.uint64(0))
        assert np.array_equal(rows,np.flatnonzero(hot))
        # Exactly one branch on each hot row must match the witness.
        # A zero bit represents Q19 in the opposite half.
        keep=np.flatnonzero(fx==expected[19,rows[at]])
        take=rows[at[keep]]
        assert np.array_equal(np.sort(take),rows)
        assert np.all(live[keep])
        here=interior[19,take]
        assert np.all(oc[keep]<=2*lost[int(not odd),take]+interior[55,take])
        assert np.all(ec[keep]<=2*lost[int(odd),take]+~here)
        for j in range(7,101):
            visible=(masks[j][keep]&expected[j,take])!=0
            off=np.broadcast_to(outside[j],live.shape)[keep]
            assert np.all(visible|(~interior[j,take]&off)), (j,mode,upper,odd)
        checked.append((len(keep),int(here.sum())))
    lib['inspect_branch']=inspect_branch
    ok,c=lib['score'](h,lo,up,across,interior,caps,upper,odd,True,hot)
    assert ok.all()
    # Q55 can pay on its own side whether hot or cold. Q19 pays on the opposite hot side.
    fee=np.zeros_like(lost)
    fee[int(not odd)]=(y[55]>=0)
    fee[int(odd)]=hot&(y[19]<0)
    assert (c[:2]<=2*lost+fee).all()
    assert len(checked)==1
    return len(args),*checked[0]

check_geometry()
rng=np.random.default_rng(912732)
groups=cases()
assert set(k[2] for k in groups)==set(range(2,11))
totals=np.zeros(3,np.int64)
for mode in (0,1):
    for (upper,odd,height),group in sorted(groups.items()):
        for start in range(0,len(group),2048):
            totals+=test(group[start:start+2048],upper,odd,rng,mode)
all_rows,checked,inside=totals
print('Heights',sorted(set(k[2] for k in groups)))
print('Half checks',all_rows,'actual Q19 branches',checked,'inside',inside,'opposite',checked-inside)
print('Retained position domains',94*checked)
