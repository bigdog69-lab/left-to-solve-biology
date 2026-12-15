"""Recover the effect of early half pruning with the previous join and placement code."""
from pathlib import Path
import runpy
import numpy as np

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
here = Path(__file__).resolve().parent
old = runpy.run_path(str(here.parents[1]/'s100b-perimeter/candidate/run.py'))
new = runpy.run_path(str(here.parent/'candidate/run.py'))
counts = [0, 0, 0]

def compare(*inputs):
    ok, costs = old['score'](*inputs)
    keep, other = new['score'](*inputs)
    assert not (keep & ~ok).any()
    assert np.array_equal(costs[:,keep], other[:,keep])
    counts[0] += len(keep)
    counts[1] += int(ok.sum())
    counts[2] += int(keep.sum())
    return ok, np.vstack((costs, (~keep).astype(np.int8)))

def affected(side):
    offset, length, _, charge = side
    prefix = np.empty(charge.shape[1]+1, np.int32)
    prefix[0] = 0
    np.cumsum(charge[10], out=prefix[1:])
    return prefix[offset+length] != prefix[offset]

def restrict(side, which):
    offset, length, ids, charge = side
    # Keep occurrence indices until both changed flags have been consulted.
    return offset[which], length[which], np.arange(len(ids), dtype=np.int32), charge[:10]

def changed(a,b):
    u = old['board_data'](a, False)
    v = old['board_data'](b, True)
    w, t = v[1], v[3]
    r = old['rev10'][t]
    need = sum((t > (r >> (10-m))).astype(np.uint16) for m in range(5,10))
    upper = np.minimum(5, 10-u[1])
    lower = np.where(t <= (r >> (10-w)), 0, need)
    x, y = [], []
    for p, q, budgets in old['families'](a,b,compare):
        which = affected(p) | affected(q)
        if not which.any():
            continue
        mirrors = (upper[p[2]],lower[q[2]])
        for i,j in old['raw_pairs'](restrict(p,which),restrict(q,which),budgets[:,which],None,mirrors):
            mask = (p[3][10,i] | q[3][10,j]).astype(bool)
            if mask.any():
                x.extend(p[2][i[mask]])
                y.extend(q[2][j[mask]])
    if not x:
        return 0, 0
    boards = old['assemble'](u, v, np.array(x), np.array(y))
    if boards is None:
        return len(x), 0
    for row in boards.T:
        assert old['place'](row.tolist()) is None
    return len(x), boards.shape[1]

def diffs(path):
    total = 0
    for line in path.read_text().splitlines():
        if line.startswith('cut '):
            z = line.split()
            current = int(z[5])
            yield (int(z[1]),int(z[2])), (current-total,int(z[6]))
            total = current

before = dict(diffs(here.parents[1]/'s100b-perimeter/validation/output.txt'))
after = dict(diffs(here/'output.txt'))
assert before.keys() == after.keys()
tested = set()
pairs = boards = 0
print('A E excluded-pairs excluded-layouts')
for a,e,left,right in old['buckets']():
    k = a,e
    assert k not in tested
    tested.add(k)
    assert before[k][1] == after[k][1]
    n,b = changed(left,right)
    assert n == before[k][0]-after[k][0], (k,n,before[k],after[k])
    pairs += n
    boards += b
    if n:
        print(a,e,n,b,flush=True)
    del left,right
assert tested == before.keys()
assert (pairs,boards) == (284,162)
print('Groups',len(tested),'half scores',counts[0],'old pass',counts[1],'new pass',counts[2])
print('Lost pair occurrences',pairs,'assembled',boards,'valid walks 0')
