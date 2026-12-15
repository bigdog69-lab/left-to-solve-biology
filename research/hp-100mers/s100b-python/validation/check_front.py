"""Independent positive controls loaded by verify.py."""
from random import Random
import numpy as np

SEQUENCE = 'PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH'
WITNESS = 'URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU'

def layouts(trials):
    rng = Random(137)
    bases = set()
    directions = dict(U=1j,D=-1j,L=-1,R=1)
    for k in range(trials):
        if k%80 == 0:
            candidate = WITNESS
        elif rng.randrange(3):
            a = rng.randrange(98)
            b = rng.randint(a+2,min(99,a+12))
            candidate = walk[:a]+walk[a:b][::-1]+walk[b:]
        else:
            a = rng.randrange(99)
            candidate = walk[:a]+rng.choice('UDLR')+walk[a+1:]
        points = [0j]
        for direction in candidate:
            points.append(points[-1]+directions[direction])
        assert len(points)==len(SEQUENCE)==100
        if len(set(points))!=100:
            continue
        walk = candidate
        raw = tuple(z for z,d in zip(points,SEQUENCE) if d=='H')
        assert len(raw)==56
        bases.add(raw)
    rows = set()
    for raw in bases:
        for orient in (1,-1,1j,-1j):
            pts = [z*orient for z in raw]
            x0 = min(z.real for z in pts)
            y0 = min(z.imag for z in pts)
            w = int(max(z.real for z in pts)-x0)+1
            h = int(max(z.imag for z in pts)-y0)+1
            if w>11 or h>17:
                continue
            for mirror in (False,True):
                r = [0]*17
                for z in pts:
                    x = int(z.real-x0)
                    r[int(z.imag-y0)] |= 1 << (w-1-x if mirror else x)
                for shift in range(12-w):
                    rows.add(tuple(a << shift for a in r))
    return np.array(sorted(rows),np.uint16).T.copy()

def test():
    if not __debug__:
        raise RuntimeError('Enable assertions for controls')
    boards = layouts(8000)
    n = boards.shape[1]
    assert n and np.array_equal(early(boards),np.arange(n))
    for split in range(1,17):
        halves = boards[:split][::-1].copy(),boards[split:]
        for widen in (False,True):
            costs = []
            for rows,other in (halves,halves[::-1]):
                actual = other[0]
                alternative = np.roll(actual,split) if widen else actual
                costs.append(count_half_A(rows,actual&alternative,True,actual|alternative))
            (a,m,we,wo,be,bo),(b,k,ve,vo,ce,co) = costs
            assert np.all((a+b>=7)&(m+k>=1))
            assert np.all((we+vo<=40)&(wo+ve<=40))
            assert np.all((be+co<=13)&(bo+ce<=13))
    print(n,'distinct layouts, each with 16 exact and 16 uncertain seams')

if __name__=='__main__':
    test()
