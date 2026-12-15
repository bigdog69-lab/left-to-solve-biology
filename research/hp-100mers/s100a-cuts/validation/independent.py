"""Cross-check conflict charges with an independent set calculation.

Take a candidate file as the only argument. Restrict instrumentation to
returning the weighted decisions and both signed sides of the cut bounds.
The synthetic shapes need not have any walk.
"""
from pathlib import Path
import random
import sys
import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
src=Path(sys.argv[1]).read_text()
assert src.count('        req=x&((o*(xo==0))')==1
assert src.count('    return A\n\ndef assemble')==1
src=src.replace('        req=x&((o*(xo==0))','        return np.flatnonzero(ok)\n        req=x&((o*(xo==0))')
src=src.replace('    return A\n\ndef assemble','''    return (np.bitwise_count(C&o).astype(int)+(K>>20).astype(np.uint8)+5-(np.bitwise_count(Y&even)+np.bitwise_count(X&even)+96),
            np.bitwise_count(C&even).astype(int)+(K>>28).astype(np.uint8)+4-(np.bitwise_count(Y&o)+np.bitwise_count(X&o)+96))

def assemble''')
module={'__name__':'candidate'}
exec(src,module)

def neighbors(cell):
    r,k=cell
    return {(r+1,k),(r-1,k),(r,k+1),(r,k-1)}

def cases(rng,number):
    # A biased random growth rule favors compact layouts. Alternate
    # checkerboard colors to give 28 sites on one side and 27 on the other.
    for _ in range(number):
        if _%4==0:
            p=rng.randrange(2)
            yield set().union(*(rng.sample([(u,v)for u in range(11)for v in range(10)if (u+v)%2==k],27+(k==p))for k in range(2)))
            continue
        root=(rng.randrange(3,8),rng.randrange(2,8))
        H={root}
        contacts={t:1 for t in neighbors(root)}
        for j in range(1,55):
            avail=[t for t in contacts if 0<=t[0]<16 and 0<=t[1]<10 and
                   (sum(t)-sum(root)-j)%2==0]
            if not avail:
                break
            p=max(avail,key=lambda t:contacts[t]+rng.random()*2.3)
            del contacts[p]
            H.add(p)
            for t in neighbors(p)-H:
                contacts[t]=contacts.get(t,0)+1
        if len(H)==55:
            y=min(t[0] for t in H)
            yield {(r-y,k)for r,k in H}

def direct(H):
    phase=sum((r+k)%2 for r,k in H)==28
    O={(r,k)for r in range(18)for k in range(10)if (r+k)%2==phase}
    assert len(H&O)==28 and len(H-O)==27
    ns=set.union(*(neighbors(t)for t in H))-H
    X={t for t in ns if len(neighbors(t)&H)>=2}
    F={t for t in X if len(neighbors(t)&H)==2}
    C={t for t in H if len(neighbors(t)&F)>=2}
    Y={t for t in F if len(neighbors(t)&C)>=2}
    A={t for t in C if not (neighbors(t)&Y)}
    a=len(C&O)+5-len(Y-O)-len(X-O)
    b=len(C-O)+4-len(Y&O)-len(X&O)
    w=(len(C&O)+len(A&O)<=2*(len(X-O)-5) and len(C-O)+len(A-O)<=2*(len(X&O)-4))
    return phase,a,b,w

cells=list(cases(random.Random(18374),256))
phase,a,b,w=map(np.array,zip(*(direct(H)for H in cells)))
assert 0<w.sum()<len(cells)
z=np.zeros((len(cells),18),np.uint16)
for j,H in enumerate(cells):
    for row,col in H:
        z[j,row]|=1<<col
assert np.array_equal(np.flatnonzero(w),module['preliminary'](z.T.copy()))
count=0
for cut in range(1,11):
    for upper in (True,False):
        idx=np.flatnonzero((phase==((cut-1)%2 if upper else cut%2))&~np.any(z[:,10+cut:],axis=1))
        if not len(idx):
            continue
        U=np.zeros((len(idx),17),np.uint16)
        V=U.copy()
        U[:,7:7+cut]=z[idx,:cut][:,::-1]
        V[:,7:7+min(18-cut,10)]=z[idx,cut:cut+10]
        m=np.arange(len(idx))
        i,j=module['_cap_test'](module['_cap_setup'](U,V,upper),m,m)
        assert np.array_equal(i,a[idx]) and np.array_equal(j,b[idx])
        count+=len(idx)
print('Weighted decisions',len(cells),'of which passed',int(w.sum()))
print('Pairs of exact signed cut differences',count)
print('All matched the scalar calculations')
