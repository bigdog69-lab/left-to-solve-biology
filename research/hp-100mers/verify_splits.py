"""Standalone exact check for disconnected H+Q sets at half-perimeter <=22.
Run with python3 -I verify_splits.py. No data files or third-party packages.

Benchmark sequences and walks from mrcoven94, pull requests 472 and 564 in
lefttosolve-bio/left-to-solve-biology. This independent implementation uses
their row-mask idea, with a block decomposition and forced-degree tests.
"""
import itertools
import json
from functools import cache

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
seqs = [
    "PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH",
    "PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH",
]
moves = [
    "UUUUURURDDLDRRUUUURDDRRULUURRDRRURDDRDLLULLDRDRRDLLDDLULLURRULLLDDLDRRDDRRURRUURDDDRURULURRURULLDLU",
    "URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU",
]

def walk(s, steps):
    assert len(s) == 100 and len(steps) == 99
    pos = [0j]
    for c in steps:
        pos.append(pos[-1]+dict(U=1j, D=-1j, L=-1, R=1)[c])
    assert len(set(pos)) == 100
    h = [i for i in range(100) if s[i] == 'H']
    return sum(j > i+1 and pos[j]-pos[i] in {1, -1, 1j, -1j}
               for i, j in itertools.combinations(h, 2))


def splits(s):
    # Entries of a summary count H, singleton P (Q), and H requiring P.
    def summary(ids):
        return (sum(s[i]=='H' for i in ids), sum(s[i]=='P' for i in ids),
                sum(s[i]=='H' and 'P' in s[max(0,i-1):i+2] for i in ids))
    def marked(i):
        return s[i]=='H' or 0<i<99 and s[i-1:i+2]=='HPH'
    blocks = [list(g) for k, g in itertools.groupby(range(100), marked) if k]
    assert min(map(len, blocks))==2 and 'HPHPH' not in s
    assert sum(map(len,blocks)) == 64
    whole = summary(list(itertools.chain(*blocks)))
    pairs = set()
    for k in range(1,len(blocks)):
        for subset in itertools.combinations(blocks,k):
            first = summary(list(itertools.chain(*subset)))
            pairs.add((first, tuple(a-b for a,b in zip(whole,first))))
    return pairs

def strip(width, budget):
    # A frontier holds the last H row x and a single pending mask t.
    # Track minimal additional interiors for each demand 0..9, using 64 as infinity.
    cap = 1 << width
    by_size = [[0] * (budget+1) for _ in range(width+1)]
    for k, col in enumerate(by_size):
        for d in range(budget+1):
            col[d] = max(j*min(width,k+d-j) for j in range(d+1))
    rev = [int(bin(x+cap)[3:][::-1], 2) for x in range(cap)]
    @cache
    def outgoing(x):
        choices = []
        for y in range(0 if x else 1,cap):
            cost = (y & ~(y>>1)).bit_count() + (y & ~x).bit_count()
            l, r = (y*2) % cap, y//2
            now = ~y & ((l&r) | (x&(l|r)))
            later = (x&y&l&r) | (~(y|now) & (l|r|x))
            choices.append((cost,y,y.bit_count(),now.bit_count(),later))
        return sorted(choices)

    @cache
    def feasible(x,n,d):
        out = []
        for delta,y,m,ready,later in outgoing(x):
            if delta>d or width+by_size[width][d-delta]<n:
                break
            if m<=n and n-m<=by_size[m][d-delta]:
                out.append((y,later,n-m,d-delta,ready))
        return out

    def row(x,t,n,d):
        if rev[x]<x:
            return costs(rev[x],rev[t],n,d)
        return costs(x,t,n,d)

    @cache
    def costs(x,t,n,d):
        if n==0:
            return (0,)+(64,)*9
        best = [64]*10
        for y,u,m,b,z in feasible(x,n,d):
            rest = row(y,u,m,b)
            add = (x&t&y).bit_count()
            got = z + (t&y&~x).bit_count()
            for i in range(10):
                v = add + rest[max(0,i-got)]
                if v<best[i]:
                    best[i]=v
        return tuple(best)

    @cache
    def branches(x,t,n,d,need,allow):
        out = []
        for y,u,m,b,z in feasible(x,n,d):
            a = allow - (x&t&y).bit_count()
            q = max(0,need-z-(t&y&~x).bit_count())
            if row(y,u,m,b)[q] <= a:
                out.append((y,u,m,b,q,a))
        return out

    def layouts(n,q,allow):
        # Two unused columns separate rows. Only H and its candidate sites
        # (all inside the strip) may be the centers of a local test.
        def visit(state,h,shift):
            if state[2] == 0:
                yield h
            else:
                for child in branches(*state):
                    yield from visit(child,h|(child[0]<<shift),shift+width+2)
        yield from visit((0,0,n,budget,q,allow),0,0)

    def clear():
        for f in (outgoing,feasible,costs,branches):
            f.cache_clear()
    return row,layouts,clear

def neighborhood(h, stride):
    left,right,above,below=h*2,h//2,h<<stride,h>>stride
    opp,vert=left&right,above&below
    x,y=left|right,above|below
    return opp|vert|(x&y),(opp&y)|(vert&x),opp&vert

def recheck(layouts, width, n, q, b):
    seen = conflicts = triple = 0
    for h in layouts(n,q,n-b):
        seen += 1
        two,three,four=neighborhood(h,width+2)
        x=two&~h
        force=x&~three
        assert h.bit_count()==n and x.bit_count()>=q and (h&four).bit_count()<=n-b
        if (neighborhood(force,width+2)[0]&h).bit_count()>2*(x.bit_count()-q):
            conflicts+=1
            continue
        # Each H with exactly three H neighbors has one non-H neighbor.
        # Three of these H cannot all have chain bonds to the same cell.
        # Count a fourth such H as one additional forced exception.
        r=h&three&~four
        _,three_r,four_r=neighborhood(r,width+2)
        needed=(three_r&~h).bit_count()+(four_r&~h).bit_count()
        if needed+(h&four).bit_count()>n-b:
            triple+=1
            continue
        raise AssertionError(('unexcluded layout',h))
    return (seen,conflicts,triple)

def main():
    pairs=[splits(s) for s in seqs]
    contacts = [walk(s,m) for s,m in zip(seqs,moves)]
    assert contacts == [48,50]
    for i,s in enumerate(seqs):
        assert s.count('H')==55+i and sum(s[j:j+2]=='HH' for j in range(99))==39
        print('S100'+'ab'[i],contacts[i],moves[i],flush=True)
    total = 0
    residual = {}
    for d in range(3,12):
        t = 22-d
        cases = [(i,a,b) for i,p in enumerate(pairs) for a,b in sorted(p)
                 if sum(a[:2])<=d*d//4 and sum(b[:2])<=t*t//4]
        if not cases:
            continue
        total += len(cases)
        row,layouts,clear=strip(t//2,t)
        for i,small,(n,q,b) in cases:
            if row(0,0,n,t)[q] <= n-b:
                key=('S100'+'ab'[i],t,n,q,b)
                counts=recheck(layouts,t//2,n,q,b)
                print('remaining set',key,'layouts, conflicts, triples',counts,flush=True)
                residual[key]=counts
        clear()
    assert residual == {('S100a',19,53,9,26):(1234316,1213310,21006),
                        ('S100a',18,52,8,25):(1576,1576,0),
                        ('S100b',19,54,8,28):(288,288,0)}
    print('Area-compatible partition summaries',total)
    print(json.dumps({'walk_contacts':contacts, 'disconnected_upper_bounds':[48,50]}))

if __name__ == '__main__':
    main()
