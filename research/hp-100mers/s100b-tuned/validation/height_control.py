"""Positive walk and domain controls. Loaded by controls.py."""
import random
import numpy as np

SEQ = " PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH"
SEED = "URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU"
STEP = dict(U=1j, D=-1j, R=1, L=-1)
H = [i for i in range(1, 101) if SEQ[i] == 'H']
Q = [i for i in range(2, 100) if SEQ[i-1:i+2] == 'HPH']
assert len(H) == 56 and len(Q) == 8 and len(SEED) == 99

def paths():
    rng = random.Random(2841)
    moves = SEED
    for trial in range(12000):
        if trial % 100 == 0:
            candidate = SEED
        else:
            a = rng.randrange(99)
            b = min(99, a + rng.randrange(2, 12))
            if rng.randrange(4) == 0:
                candidate = moves[:a] + rng.choice('UDRL') + moves[a+1:]
            else:
                candidate = moves[:a] + moves[a:b][::-1] + moves[b:]
        pos = [None, 0j]
        for m in candidate:
            pos.append(pos[-1] + STEP[m])
        if len(set(pos[1:])) != 100:
            continue
        if trial == 0:
            score = sum(abs(pos[i]-pos[j]) == 1 for i in H for j in H if i > j+1)
            assert score == 50
        moves = candidate
        for rot in (1, 1j, -1, -1j):
            tr = [0j] + [rot*(p if trial%2 else p.conjugate()) for p in pos[1:]]
            mx, my = min(tr[i].real for i in H), min(tr[i].imag for i in H)
            w = 1 + int(max(tr[i].real for i in H) - mx)
            h = 1 + int(max(tr[i].imag for i in H) - my)
            if w > 11 or h > 17:
                continue
            delta = rng.randrange(12-w) - mx + 1j*(rng.randrange(18-h) - my)
            xy = [(int((p+delta).real), int((p+delta).imag)) for p in tr]
            rows = [0]*17
            for i in H:
                x, y = xy[i]
                rows[y] |= 1 << x
            yield tuple(rows), xy

def controls(module, records,h):
    n = len(records)
    rows = np.array(list(records), np.uint16).T.copy()
    assert np.array_equal(module['late'](rows), np.arange(n))
    xp, yp = np.array(list(records.values()), int).T
    xp += 2
    x = np.where(xp < 2, xp%2, np.where(xp > 12, 13+(xp-13)%2, xp))
    y = np.where(yp<0,h+1+yp%2,np.where(yp>=h,h+(yp-h)%2,yp))
    bit = np.left_shift(np.uint16(1), x.astype(np.uint16))
    j = np.arange(n)
    def check_mask(d, i):
        assert ((d[y[i], j] & bit[i]) != 0).all()
    def check_all(dom):
        for i in range(4, 101):
            check_mask(dom[i], i)
    idx, masks = module['_lf_roles'](rows[:h])
    assert np.array_equal(idx, j)
    actual_q = np.zeros_like(masks[0])
    for i in Q:
        actual_q[y[i], j] |= bit[i]
    assert not (masks[1] & ~actual_q).any()
    check_all(module['_lf_domains'](masks))
    ids, even, dom = module['_lf_probe'](masks)
    check_all(dom)
    k = np.flatnonzero((even[y[4,ids], np.arange(ids.size)] & bit[4,ids]) != 0)
    k = k[np.argsort(ids[k])]
    assert np.array_equal(ids[k], j)
    for i in range(4, 101):
        dom[i] = dom[i] & (~even[:, k] if i % 2 else even[:, k])
    for iteration in range(6):
        if iteration:
            for a,b in ((4,100), (100,4)):
                module['_lf_sweep'](dom,a,b)
                check_all(dom)
        assert module['_lf_bundles'](dom).all()
        assert module['_lf_unique'](dom, *masks[:2]).all()
        check_all(dom)
    return int(np.any((xp[4:] < 0) | (xp[4:] >= 15) | (yp[4:] < -2) | (yp[4:] >= 19), axis=0).sum())

def main():
    if not __debug__:
        raise RuntimeError("Controls require assertions")
    records = dict(paths())
    remote = 0
    items = list(records.items())
    for h in (11,13,17):
        use = [pair for pair in items if not any(pair[0][h:])]
        for j in range(0,len(use),2048):
            remote += controls(module, dict(use[j:j+2048]),h)
        print('height',h,'checked', len(use))
    print(f"Checked {len(items)} distinct H layouts, with {remote} remote P cases across height groups")
    assert len(items) > 1000 and remote > 0

if __name__ == '__main__':
    main()
