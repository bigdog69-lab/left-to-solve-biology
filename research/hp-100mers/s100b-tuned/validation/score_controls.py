"""Independent valid-walk checks of the seam score. Called by controls.py."""
from random import Random
import numpy as np

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
SEQ = 'PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH'
WALK = 'URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU'
H_POS = [k for k,c in enumerate(SEQ) if c=='H']
D = dict(U=1j, D=-1j, L=-1, R=1)

def board(path):
    assert len(path)==len(SEQ)==100 and len(set(path))==100
    assert all(abs(a-b)==1 for a,b in zip(path,path[1:]))
    h=[path[k] for k in H_POS]
    x0=min(z.real for z in h)
    y0=min(z.imag for z in h)
    rows=[0]*17
    for z in h:
        x,y=int(z.real-x0),int(z.imag-y0)
        if x>=10 or y>=17:
            return None
        rows[y]|=1<<x
    return tuple(rows)

def compact(rng):
    # Backbite moves of a Hamiltonian path on a 10 x 10 grid.
    path=[(x if y%2==0 else 9-x)+1j*y for y in range(10) for x in range(10)]
    for _ in range(18000):
        if rng.getrandbits(1):
            path.reverse()
        k=rng.choice([j for j in range(3,100,2) if abs(path[0]-path[j])==1])
        path[:k]=path[:k][::-1]
        yield board(path)

def perturb(rng):
    old=WALK
    for trial in range(25000):
        if trial%120==0:
            moves=WALK
        else:
            a=rng.randrange(99)
            b=rng.randint(a+1,min(99,a+15))
            moves=old[:a]+old[a:b][::-1]+old[b:]
        pts=[0j]
        for c in moves:
            pts.append(pts[-1]+D[c])
        if len(set(pts))<100:continue
        old=moves
        for t in (1,1j):
            rows=board([z*t for z in pts])
            if rows is not None:
                width=max(rows).bit_length()
                offset=rng.randrange(11-width)
                yield tuple(r<<offset for r in rows)

def degree_masks(rows):
    # Scalar neighbor counts via 2D arrays instead of the bitwise degree routine.
    plane=((rows[:,None,:]>>np.arange(10,dtype=np.uint16)[None,:,None])&1).astype(np.uint8)
    grid=np.pad(plane,((1,1),(1,1),(0,0)))
    deg=grid[1:-1,:-2]+grid[1:-1,2:]+grid[:-2,1:-1]+grid[2:,1:-1]
    def masks(m):
        return (m*(1<<np.arange(10,dtype=np.uint16))[None,:,None]).sum(axis=1,dtype=np.uint16)
    return masks((deg>=2)&(plane==0)),masks((deg==4)&(plane==1))

def check(rows, score, rng):
    trials=0
    x,i=degree_masks(rows)
    e=np.array([0x5555,0xaaaa]*9,np.uint16)[:17,None]
    def counts(z):
        return np.stack([np.bitwise_count(z&q).sum(0,dtype=np.int16) for q in (e,~e)])
    slack=np.vstack((counts(x)-4,13-counts(i)))
    assert (slack>=0).all()
    height=(17-np.argmax(rows[::-1]!=0,axis=0))
    # Every internal cut for which each piece has at most ten rows.
    for cut in range(1,11):
        sites=np.flatnonzero((cut<height)&(height<=10+cut))
        for j in range(0,len(sites),4096):
            v=sites[j:j+4096]
            a=np.zeros((10,len(v)),np.uint16)
            b=np.zeros_like(a)
            a[:cut]=rows[cut-1::-1,v]
            b[:min(10,17-cut)]=rows[cut:cut+10,v]
            left=slack[:,v]
            if cut%2==0:
                left=left[[1,0,3,2]]
            right=left[[1,0,3,2]]
            for mode in range(3):
                def parameters(y,k,q):
                    lo=up=y
                    xc=x[k,v];ic=i[k,v]
                    if mode==1:
                        z=rng.integers(0,1024,len(v),dtype=np.uint16)
                        lo=lo&z; up=up|z
                        xc=xc|rng.integers(0,1024,len(v),dtype=np.uint16)
                        ic=ic|rng.integers(0,1024,len(v),dtype=np.uint16)
                    if mode==2:
                        lo=np.zeros_like(y);up=np.full_like(y,1023)
                        xc=ic=up
                        q=q+rng.integers(0,3,q.shape,dtype=np.int16)
                    return lo,up,xc,ic,q
                p,u=score(a,*parameters(b[0],cut,left),True)
                q,w=score(b,*parameters(a[0],cut-1,right),False)
                total=u[:10].astype(np.int16)+w[[1,0,3,2,5,4,7,6,8,9]]
                se,so=left[2:]
                ok=(p&q&(total[:4]<=left).all(0)&(total[4]<=1+se+2*so)&
                    (total[5]<=1+so+2*se)&(total[6]<=1+se+so)&
                    (total[7]<=1+se+so)&(total[8]>=7)&(total[9]>=1))
                if u.shape[0]==18:
                    # Optional Hall subset flags for Q assignments.
                    flags=u[10:].T.copy().view(np.uint16)&w[10:].T.copy().view(np.uint16)
                    ok &= ((flags[:,0]!=0)&(flags[:,1]!=0))|((flags[:,2]!=0)&(flags[:,3]!=0))
                else:
                    assert u.shape[0]==10
                if not ok.all():
                    k=np.flatnonzero(~ok)[0]
                    raise AssertionError((cut,mode,rows[:,v[k]],left[:,k],p[k],q[k],total[:,k]))
                trials+=len(v)
    return trials

def main(score):
    rand=np.random.default_rng(180765)
    for gen in (compact,perturb):
        rows=np.array(sorted(set(gen(Random(8291)))),np.uint16).T.copy()
        assert rows.shape[1]>1000
        result=check(rows,score,rand)
        print(gen.__name__,rows.shape[1],'distinct H layouts,',result,'checks',flush=True)

