"""Scalar references for S100a compact halves and local color assignments."""
import numpy as np
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
import runpy

def summary(rows):
    cells={(x,y) for y,row in enumerate(rows) for x in range(10) if row>>x&1}
    n = Counter(t for x,y in cells for t in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)))
    p=sum((x-1,y) not in cells for x,y in cells)+sum((x,y-1) not in cells for x,y in cells)
    def counts(t):
        even=sum((x+y)%2==0 for x,y in t)
        return even,len(t)-even
    X=counts([t for t in n if t not in cells and n[t]>=2])
    I=counts([t for t in cells if n[t]==4])
    return len(cells),counts(cells)[0],p,*X,*I

def controls(SeamStore,budget=22):
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    rnd=Random(230123)
    # Random boundary erosion from dense rectangles. Include both color phases.
    target=set()
    for trial in range(125000):
        w=rnd.randrange(6,11)
        h=rnd.randrange(max(w,56//w+1),min(13,23-w))
        board=[(1<<w)-1]*h
        for _ in range(w*h-55):
            edge=rnd.randrange(4)
            if edge<2:
                i=rnd.randrange(h)
                while not board[i]:
                    i=rnd.randrange(h)
                y=board[i]
                board[i]^=y&-y if edge==0 else 1<<(y.bit_length()-1)
            else:
                b=1<<rnd.randrange(w)
                indices=range(h) if edge==2 else reversed(range(h))
                i=next((j for j in indices if board[j]&b),None)
                if i is None:break
                board[i]^=b
        else:
            if not board[0] or not board[-1] or any(not(x|y) for x,y in zip(board,board[1:])):
                continue
            _,ev,p,q,r,i,j=summary(board)
            if p>budget or not ((ev==28 and q>=4 and r>=5 and i<=13 and j<=14) or
                           (ev==27 and q>=5 and r>=4 and i<=14 and j<=13)):
                continue
            target.add(tuple(board))
    print('geometrically admissible controls',len(target),flush=True)
    assert len(target)=={21:46,22:430}[budget]
    tests=defaultdict(set)
    for a in target:
        p=summary(a)[2]
        charge=prev=0
        for k,b in enumerate(a):
            runs=(b&~(b<<1)).bit_count()
            charge+=runs+(b&~prev).bit_count()
            if 2*charge-runs-b.bit_count()>p:
                break
            prev=b
        top=a[:k][::-1]
        bottom=a[k:]
        if 2*summary(top)[2]-(top[0]&~(top[0]<<1)).bit_count()-top[0].bit_count()==p:
            if 2*sum(x.bit_count() for x in top)<55+top[0].bit_count():
                top,bottom=(top[0],)+bottom,top[1:]
        elif sum(x.bit_count() for x in top)<28:
            top,bottom=bottom,top
        assert sum(x.bit_count()for x in top)>=28
        if int(f'{bottom[-1]:010b}'[::-1],2)<bottom[-1]:
            top,bottom=(tuple(int(f'{x:010b}'[::-1],2)for x in side) for side in (top,bottom))
        for half,flag in ((top,False),(bottom,True)):
            n,e=summary(half)[:2]
            tests[n,e,flag].add(half+(0,)*(10-len(half)))
    store=SeamStore()
    print('store',store.num.sum((0,1)),flush=True)
    checked=found=0
    for (a,e,flag),sample in sorted(tests.items()):
        arr=store.load(a,e,flag)
        assert len(arr)
        for r in rnd.sample(range(len(arr)),min(30,len(arr))):
            rows=tuple(map(int,arr[r,7:]))
            assert tuple(arr[r,:7])==summary(rows)
            checked+=1
        dt=np.dtype((np.void,20))
        ids=arr[:,7:].copy().view(dt).ravel()
        refs=np.asarray(sorted(sample),np.uint16).view(dt).ravel()
        # Check exact membership against full ten-row records.
        assert np.all(np.isin(refs,ids)),(a,e,flag,len(sample))
        found+=len(refs)
        del arr,ids
    print('groups',len(tests),'required halves',found,'scalar summaries',checked,flush=True)
