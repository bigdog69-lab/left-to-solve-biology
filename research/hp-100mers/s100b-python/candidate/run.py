"""Square-lattice S100b exact search in Python 3.12 and NumPy.

Runs the entire calculation locally without auxiliary files. All positions
including ordinary P are required in a successful final placement. The final
interval is the maximum number of contacts. A normal exit is required.
The original benchmark walk is credited to mrcoven94 in the Left to Solve
biology repository, PRs #472 and #564.
"""
import itertools
import json
import time
from functools import cache
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S100B = "PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH"
WALK50 = "URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU"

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


def check_disconnected():
    # p(H)=73-C. For a 51-contact improvement the budget is at most 22.
    s = S100B
    assert s.count('H')==56 and sum(s[i:i+2]=='HH' for i in range(99))==39
    assert walk(s, WALK50)==50
    print("S100b witness", WALK50, "contacts 50", flush=True)
    pairs = splits(s)
    residual = {}
    total = 0
    for d in range(3, 12):
        t = 22-d
        cases = [(a,b) for a,b in sorted(pairs)
                 if sum(a[:2])<=d*d//4 and sum(b[:2])<=t*t//4]
        if not cases:
            continue
        total += len(cases)
        row,layouts,clear=strip(t//2,t)
        for small,(n,q,b) in cases:
            if row(0,0,n,t)[q] <= n-b:
                counts=recheck(layouts,t//2,n,q,b)
                residual[t,n,q,b]=counts
        clear()
    assert residual == {(19,54,8,28):(288,288,0)}
    print("S100b disconnected cases", total, residual, flush=True)


def _make_square_boards():
    import numpy as np


    def square_boards(batch=16384):
        """Generate the S100b square cases as (17,B) uint16 row batches, B <= batch.

        Column zero is the low bit. Rows 11 through 16 are zero padding for the
        common narrow-board filters. Exhaust the generator to run the count checks.
        """
        assert batch > 0

        def interval(l, r):
            return (2 << r) - (1 << l)

        def delta(x):
            return (x & 0x555).bit_count() - (x & 0xaaa).bit_count()

        def grid():
            # Profile = [l,r], flags for left and right sides already reached,
            # and current H with H neighbors above, left and right.
            index, states, edges = {}, [], []

            def add(l, r, sides, above):
                row = interval(l, r)
                sides |= int(l == 0) | 2 * int(r == 10)
                profile = (l, r, sides, above & row & (row << 1) & (row >> 1))
                i = index.setdefault(profile, len(states))
                if i == len(states):
                    states.append(profile)
                return i

            for l in range(11):
                for r in range(l, 11):
                    add(l, r, 0, 0)
            # Iterating the growing list reaches every successor of every seed.
            for i, (l, r, sides, p) in enumerate(states):
                left = range(l, r + 1) if sides & 1 else range(l + 1)
                for L in left:
                    right = range(max(l, L), r + 1) if sides & 2 else range(r, 11)
                    for R in right:
                        y = interval(L, R)
                        a = add(L, R, sides, interval(l, r))
                        # Newly exposed X corners, relative to the old row's parity.
                        xe = (l % 2 if L < l else 1 - L % 2 if L > l else 0)
                        xe += (r % 2 if R > r else 1 - R % 2 if R < r else 0)
                        xo = int(L != l) + int(R != r) - xe
                        edges.append((i, a, y.bit_count(), delta(y),
                                      (p & y & 0x555).bit_count(),
                                      (p & y & 0xaaa).bit_count(), xe, xo))
            assert len(states) == 956 and len(edges) == 21309
            seeds = {10: [], 9: [], 8: []}

            def seed(rows, sides=0, xe=4, xo=4):
                x = rows[-1]
                l, r = (x & -x).bit_length() - 1, x.bit_length() - 1
                i = index[l, r, sides | (x & 1) | 2 * (x >> 10), 0]
                n = 56 - sum(v.bit_count() for v in rows)
                d = sum(delta(v) * (-1)**j for j, v in enumerate(rows[::-1]))
                seeds[11 - len(rows)].append(((i, n, d, 13, 13, xe, xo), rows))

            # Connected H, corner-isolated H, then straight-bridge isolated H.
            for r in range(11):
                for l in range(min(r, 10 - r) + 1):
                    seed([interval(l, r)])
            for r in range(1, 11):
                seed([1, interval(1, r)], 1, 2, 4)
            for x in range(6):
                for l in range(x + 1):
                    for r in range(x, 11):
                        seed([1 << x, 0, interval(l, r)], 0, 4 - x % 2, 3 + x % 2)
            return np.array(states, np.int32).T.copy(), np.array(edges, np.int32).T.copy(), seeds

        def expand(start, count):
            # Flatten adjacent index ranges. Also return the originating range.
            ends = np.cumsum(count, dtype=np.int32)
            p = np.repeat(np.arange(count.size, dtype=np.int32), count)
            q = np.arange(p.size, dtype=np.int32) + (start + count - ends)[p]
            return p, q

        def pack(s, n, d, ie, io, xe, xo):
            # 10 profile bits, then 6,5,4,4,3,3 bits. Each height is separate.
            return ((np.int64(s) << 25) | (n << 19) | ((d + 11) << 14)
                    | (ie << 10) | (io << 6) | (xe << 3) | xo)

        def unpack(keys):
            low = keys.astype(np.int32)
            return ((keys >> 25).astype(np.int32), (low >> 19) & 63,
                    ((low >> 14) & 31) - 11, (low >> 10) & 15,
                    (low >> 6) & 15, (low >> 3) & 7, low & 7)

        def dag():
            st, edges, seeds = grid()
            s, a, k, change, ie, io, xe, xo = edges
            first = np.flatnonzero(np.r_[True, np.diff(s) != 0]).astype(np.int32)
            degree = np.diff(first, append=s.size).astype(np.int32)
            assert first.size == st.shape[1]
            # Minimum additional interiors for each height, profile, number of
            # outstanding X sites and H population. Column 57 is unreachable.
            q = np.maximum(np.arange(9, dtype=np.int32)[None, :] - (xe + xo)[:, None], 0)
            offset = 58 * (9 * a[:, None] + q)
            remaining = np.arange(57, dtype=np.int32)[None, :] - k[:, None]
            idx = offset[:, :, None] + np.where(remaining < 0, 57, remaining)[:, None, :]
            cost = np.full((11, first.size, 9, 58), 63, np.uint8)
            cost[0, st[2] == 3, 0, 0] = 0
            for h in range(1, 11):
                cp = cost[h - 1].reshape(-1)[idx]
                cp += (ie + io)[:, None, None].astype(np.uint8)
                np.minimum.reduceat(cp, first, axis=0, out=cost[h, :, :, :57])
                np.minimum(cost[h], 63, out=cost[h])
            del idx, cp

            # Merge identical continuation states at each height. The color
            # difference and the two pairs of quotas switch reference each row.
            arcs, child = {}, np.array([], np.int64)
            for h in range(10, 0, -1):
                starts = seeds.get(h, [])
                initial = np.array([pack(*t) for t, rows in starts], np.int64)
                level, ix = np.unique(np.concatenate((initial, child)), return_inverse=True)
                if starts:
                    seeds[h] = [(int(j), rows) for j, (_, rows) in zip(ix, starts)]
                if h < 10:
                    arcs[h + 1][1] = ix[len(starts):].astype(np.int32)
                profile, n, d, I, J, X, Y = unpack(level)
                ff, cc = first[profile], degree[profile]
                parents, children = [], []
                for lo in range(0, len(level), 30000):
                    j, u = expand(ff[lo:lo+30000], cc[lo:lo+30000])
                    j += lo
                    v = a[u]
                    n1, d1 = n[j] - k[u], change[u] - d[j]
                    i1, j1 = J[j] - io[u], I[j] - ie[u]
                    x1, y1 = np.maximum(Y[j] - xo[u], 0), np.maximum(X[j] - xe[u], 0)
                    ok = ((np.abs(d1) < h) & (n1 >= h - 1) & (i1 >= 0) & (j1 >= 0)
                          & (cost[h-1, v, x1+y1, np.maximum(0, n1)] <= i1 + j1))
                    parents.append(j[ok])
                    children.append(pack(v[ok], n1[ok], d1[ok], i1[ok], j1[ok], x1[ok], y1[ok]))
                child = np.concatenate(children)
                arcs[h] = [np.concatenate(parents), None, level]
            v, n, d, _, _, x, y = unpack(child)
            assert np.all((n == 0) & (d == 0) & (x + y == 0) & (st[2, v] == 3))
            # Every edge into height zero succeeds. Keep its final row separately.
            arcs[1][1] = np.zeros(child.size, np.int32)
            masks = interval(st[0], st[1]).astype(np.uint16)
            row = {0: masks[v]}
            sides, live = {}, np.ones(1, np.bool_)
            for h in range(1, 11):
                j, k, level = arcs[h]
                p = level >> 25
                row[h] = masks[p]
                sides[h] = st[2, p].astype(np.uint8)
                good = live[k]
                c = np.bincount(j[good], minlength=len(level)).astype(np.int32)
                arcs[h] = (np.cumsum(c, dtype=np.int32) - c, c, k[good])
                live = c > 0
            return seeds, arcs, row, sides

        seeds, arcs, row, sides = dag()
        rev = np.array([int(format(i, '011b')[::-1], 2) for i in range(2048)], np.uint16)
        limit = np.minimum(np.arange(2048, dtype=np.uint16), rev)
        bits = np.array([i.bit_length() - 1 for i in range(2048)], np.int8)

        def continuations():
            # Concatenate the final four rows for each source state once.
            # These rows are shared by all prefixes reaching that state.
            b, c, _ = arcs[1]
            suffix = [row[0]]
            for h in range(2, 5):
                offset, _, k = arcs[h]
                starts, count = b[k], c[k]
                b = np.r_[np.int32(0), np.cumsum(count, dtype=np.int32)][offset]
                c = np.diff(b, append=count.sum()).astype(np.int32)
                _, q = expand(starts, count)
                suffix = [np.repeat(row[h-1][k], count)] + [v[q] for v in suffix]
                del q, _
            assert int(c.sum()) == 16826934
            left = np.zeros(c.sum(), np.uint16)
            right = left.copy()
            for j, y in enumerate(suffix, 7):
                left |= (y & 1) << j
                right |= (y >> 10) << j
            return suffix, b, c, left, right, limit[suffix[-1]]

        suffix, b, c, left, right, bottom = continuations()

        def products(prefix, state, orient):
            # Take every prefix with every suffix in its continuation list.
            start, count = b[state], c[state]
            ends = count.cumsum()
            cuts = np.unique(np.r_[0, np.searchsorted(ends, np.arange(100000, ends[-1], 100000)), len(ends)])
            if orient:
                pl = np.zeros(len(state), np.uint16)
                pr = pl.copy()
                for j, y in enumerate(prefix):
                    pl |= (y & 1) << j
                    pr |= (y >> 10) << j
            for i, j in zip(cuts, cuts[1:]):
                p, q = expand(start[i:j], count[i:j])
                p += i
                if orient:
                    # The top row must be minimal over the eight square images.
                    t = prefix[0][p]
                    ok = ((t <= bottom[q]) & (t <= limit[pl[p] | left[q]])
                          & (t <= limit[pr[p] | right[q]]))
                    p, q = p[ok], q[ok]
                for lo in range(0, len(p), batch):
                    P, Q = p[lo:lo+batch], q[lo:lo+batch]
                    z = np.zeros((17, len(P)), np.uint16)
                    for k, x in enumerate(prefix):
                        z[k] = x[P]
                    for k, x in enumerate(suffix, 7):
                        z[k] = x[Q]
                    yield z

        def visit(h, prefix, state, orient):
            if orient:
                # If the top row ends in column r, each extreme column must
                # begin by row 10-r and have its final set bit no earlier than r.
                r, y, f = bits[prefix[0]], prefix[-1], sides[h][state]
                ok = (((h > r) | (f == 3))
                      & ((h < 10-r) | (((f & 1 == 0) | (y & 1 != 0))
                                        & ((f & 2 == 0) | (y >> 10 != 0)))))
                state = state[ok]
                prefix = [x[ok] for x in prefix]
            if not state.size:
                return
            if h == 4:
                yield from products(prefix, state, orient)
                return
            first, degree, dest = arcs[h]
            p, ix = expand(first[state], degree[state])
            child = dest[ix]
            rows = row[h-1][child]
            for lo in range(0, len(p), 100000):
                v = slice(lo, lo + 100000)
                yield from visit(h-1, [x[p[v]] for x in prefix] + [rows[v]], child[v], orient)

        for h, expected in ((10, 203065455), (9, 1580472), (8, 14376600)):
            initial, seed_rows = zip(*seeds[h])
            count = 0
            for z in visit(h, list(np.array(seed_rows, np.uint16).T), np.array(initial, np.int32), h == 10):
                count += z.shape[1]
                yield z
            assert count == expected

    return square_boards

square_boards = _make_square_boards()


def _make_preliminary():
    """Necessary S100b conditions, using NumPy 2.2+ and Python only.

    early(rows) returns increasing column indices into a uint16 matrix of
    shape (height, number_of_layouts). Bit 0 is column 0. Layout width <=11.
    Trailing empty rows are harmless. Use 8192-32768 layouts per call for
    throughput, then concatenate survivors before the late placement filters.
    """
    import numpy as np

    _E = np.array([0x5555,0xaaaa] * 16,dtype=np.uint16)[:,None]

    def _near(x):
        # No wrap. Only H and X sites are used before padding for exterior P.
        y = (x<<1) | (x>>1)
        y[1:] |= x[:-1]
        y[:-1] |= x[1:]
        return y

    def _pad(x):
        y = np.empty((x.shape[0]+2,x.shape[1]),np.uint16)
        y[0] = y[-1] = 0
        y[1:-1] = x
        return y

    def _degree(x):
        v = _pad(x)
        a,b,c,d = x<<1,x>>1,v[2:],v[:-2]
        i,j = a&b,c&d
        s,t = a|b,c|d
        return i|j|(s&t), (i&t)|(j&s), i&j

    def _two(x):
        v = _pad(x)
        a,b,c,d = x<<1,x>>1,v[2:],v[:-2]
        return (a&b)|(c&d)|((a|b)&(c|d))

    def _count(x):
        # Every counted mask here is a subset of H (56) or X (<=112).
        return np.bitwise_count(x).sum(axis=0,dtype=np.int8)

    def _select(e,even,odd):
        return (e * even) | (~e * odd)

    def _pair(x,y):
        return _near(x)&_near(y)&_two(x|y)

    def _coarse(h):
        x = _two(h)&~h
        n = h&_near(x)
        d = n&_near(n)
        return np.flatnonzero(_count(x&_near(d))>=7)

    def _boundary(h):
        e = _E[:h.shape[0]]
        x,y,i = _degree(h)
        x &= ~h
        i &= h
        b = h&~i
        n = h&_near(x)
        d = n&_near(n)
        se,so = 13-_count(i&e),13-_count(i&~e)
        w = b&~(d|(n&~y)|_near(i))
        ok = (_count(w&e)<=1+se+2*so)&(_count(w&~e)<=1+so+2*se)
        r = b&y
        _,tr,quad = _degree(r)
        tr &= ~h
        quad &= ~h
        de = se-_count(tr&~e)-_count(quad&~e)
        do = so-_count(tr&e)-_count(quad&e)
        ok &= (de>=0)&(do>=0)
        # A degree-two Q must use both H neighbors. No H flanks two Q.
        conflict = h&_two(x&~y)
        ok &= (_count(conflict&~e)<=2*(_count(x&e)-4))
        ok &= (_count(conflict&e)<=2*(_count(x&~e)-4))
        return np.flatnonzero(ok)

    def _roles(h):
        # Allow ordinary P and a neighboring ordinary P two sites into the exterior.
        h = _pad(_pad(h<<2))
        e = _E[:h.shape[0]]
        x,y,i = _degree(h)
        x &= ~h
        i &= h
        b = h&~i
        se,so = 13-_count(i&e),13-_count(i&~e)
        req = x & _select(e,_count(x&e)==4,_count(x&~e)==4)
        must = h&_near(req&~y)
        r = b&y
        tw,tr,quad = _degree(r)
        tr &= ~h
        quad &= ~h
        de = se-_count(tr&~e)-_count(quad&~e)
        do = so-_count(tr&e)-_count(quad&e)
        sat = _select(e,do==0,de==0)
        qs = tw&~h&sat
        free = ~(req|qs|h)
        prep = free&_near(free)
        lo = prep&~(sat&_near(r))
        q = x&~qs
        n = h&((y&_near(x))|_near(q))
        d = n&_near(n)
        a = x&_near(d)
        u = n&~y&_near(lo)
        g = u&_near(a&q)
        m = x&_two(d)
        ok = (m!=0).any(axis=0)&(_count(a)>=7)
        bridge = g&_near(lo&_near(lo&_near(u)))
        bridge &= _select(e,_count(a&~e)>=4,_count(a&e)>=4)
        ok &= (bridge!=0).any(axis=0)
        w = b&~(d|u|_near(i))
        w0 = w&~(r&_near(tr))
        ok &= (_count(w0&e)<=1+de+2*so)&(_count(w0&~e)<=1+do+2*se)
        twin = b&_two(w)
        ok &= (_count(w&e)<=1+se+so+_count(twin&~e))
        ok &= (_count(w&~e)<=1+so+se+_count(twin&e))
        plain = (i|(h&_select(e,de>0,do>0))|(r&_near(tr)))&~must
        p = b&~must&_near(prep)&(y|_near(lo))
        mid = plain&_pair(p,n)
        ok &= _count(mid)>=3
        pp = p&_near(p)
        pu = p&_near(plain)
        l = n&_near(plain)
        j = n&_near(mid)
        ok &= ~((h&~(plain|_near(plain)|d|u|pp))!=0).any(axis=0)
        ok &= (_count(pu&e)>=6)&(_count(pu&~e)>=6)
        nn = d|u|l
        ok &= (_count(nn&e)>=8)&(_count(nn&~e)>=8)
        ok &= (_count(l)>=5)&(_count(j)>=3)&(pp!=0).any(axis=0)
        q17,q23 = x&_pair(d,j),x&_pair(d,l)
        q60,q83,q88 = x&_pair(g,d),x&_pair(bridge,d),x&_pair(u,j)
        ok &= (_count(q17)>=2)&(_count(q23)>=4)&(_count(q60)>=2)
        ok &= (q83!=0).any(axis=0)&(q88!=0).any(axis=0)
        qe = q17|q23|q60|m|q88
        cf = h&_two(qe&~y)
        ok &= _count(cf&e)<=2*(_count(qe&~e)-4)
        ok &= _count(cf&~e)<=2*(_count(qe&e)-4)
        bi = _near(q83)&bridge
        ui = _near(q88)&u
        ok &= (bi&_near(lo&_near(lo&_near(ui)))!=0).any(axis=0)
        df = d&_near(q17|q23|q60)
        ok &= (m&_two(d&_near(df))!=0).any(axis=0)
        return np.flatnonzero(ok)

    def preliminary(rows):
        idx = _coarse(rows)
        if idx.size:
            idx = idx[_boundary(np.take(rows,idx,axis=1))]
        return idx

    def early(rows):
        idx = preliminary(rows)
        if idx.size:
            idx = idx[_roles(np.take(rows,idx,axis=1))]
        return idx

    return preliminary

preliminary = _make_preliminary()


def _make_late():
    """Necessary conditions for a walk on an S100b board. Input is a 17 by B uint16 matrix."""
    import numpy as np

    def _lf_up(a):
        z = np.empty_like(a)
        z[1:] = a[:-1]
        z[0] = a[-1]
        return z

    def _lf_down(a):
        z = np.empty_like(a)
        z[:-1] = a[1:]
        z[-1] = a[0]
        return z

    def _lf_near(a):
        return (a << 1) | (a >> 1) | _lf_up(a) | _lf_down(a)

    def _lf_two(a):
        u, d, l, r = _lf_up(a), _lf_down(a), a << 1, a >> 1
        return (u & d) | (l & r) | ((u | d) & (l | r))

    def _lf_degree(a):
        u, d, l, r = _lf_up(a), _lf_down(a), a << 1, a >> 1
        ud, lr, U, L = u & d, l & r, u | d, l | r
        return ud | lr | (U & L), (ud & L) | (lr & U), ud & lr

    def _lf_pair(a, b):
        return _lf_near(a) & _lf_near(b) & _lf_two(a | b)

    def _lf_step(a, b):
        near = _lf_near
        return near(b & near(b & near(a)))

    def _lf_count(a):
        return np.bitwise_count(a).sum(axis=0, dtype=np.int16)

    def _lf_any(a):
        return np.bitwise_or.reduce(a, axis=0) != 0

    def _lf_compress(keep, *a):
        k = np.flatnonzero(keep)
        return tuple(np.take(x, k, axis=1) for x in a)

    def _lf_roles(rows):
        near, two, step, pair = _lf_near, _lf_two, _lf_step, _lf_pair
        count, any1 = _lf_count, _lf_any
        H = np.zeros((20, rows.shape[1]), dtype=np.uint16)
        H[:17] = rows << 2
        E = np.array([0x5555, 0xaaaa]*10, np.uint16)[:, None]
        X, Y, I = _lf_degree(H)
        X &= ~H
        I &= H
        B = H & ~I
        R = B & Y
        se, so = 13 - count(I & E), 13 - count(I & ~E)
        twice, triple, quad = _lf_degree(R)
        triple &= ~H
        quad &= ~H
        de = se - count(triple & ~E) - count(quad & ~E)
        do = so - count(triple & E) - count(quad & E)
        ae, ao = count(X & E), count(X & ~E)
        ok = (de >= 0) & (do >= 0) & (ae >= 4) & (ao >= 4)
        sat = np.where(de == 0, ~E, 0) | np.where(do == 0, E, 0)
        qs = twice & ~H & sat
        req = X & (np.where(ae == 4, E, 0) | np.where(ao == 4, ~E, 0))
        must = H & near(req & ~Y)
        req |= qs
        free = ~(req | H)
        prep = free & near(free)
        lo = prep & ~(sat & near(R))
        Q = X & ~qs
        N = H & ((Y & near(X)) | near(Q))
        D = N & near(N)
        A = X & near(D)
        U = N & ~Y & near(lo)
        G = U & near(A & Q)
        M = X & two(D)
        ok &= any1(M) & (count(A) >= 7)
        phase = np.where(count(A & ~E) >= 4, E, 0) | np.where(count(A & E) >= 4, ~E, 0)
        bridge = G & step(U, lo) & phase
        ok &= any1(bridge)
        W = B & ~(D | U | near(I))
        w0 = W & ~(R & near(triple))
        ok &= (count(w0 & E) <= 1 + de + 2*so) & (count(w0 & ~E) <= 1 + do + 2*se)
        twin = B & two(W)
        wa = count(W & E) - 1 - se - so
        wb = count(W & ~E) - 1 - so - se
        ok &= (wa <= so) & (wb <= se) & (wa <= count(twin & ~E)) & (wb <= count(twin & E))
        plain = (I | (H & (np.where(de > 0, E, 0) | np.where(do > 0, ~E, 0))) | (R & near(triple))) & ~must
        P = B & ~must & near(prep) & (Y | near(lo))
        mid = plain & pair(P, N)
        PP, PU, PM = P & near(P), P & near(plain), P & near(mid)
        L, J = N & near(plain), N & near(mid)
        ok &= (count(mid) >= 3) & (count(L) >= 5) & (count(J) >= 3) & any1(PP)
        ok &= ~any1(H & ~(plain | near(plain) | D | U | PP))
        ok &= (count(PU & E) >= 6) & (count(PU & ~E) >= 6)
        nn = D | U | L
        ok &= (count(nn & E) >= 8) & (count(nn & ~E) >= 8)
        q17 = X & pair(D, J)
        q23 = X & pair(D, L)
        q60 = X & pair(G, D)
        q83 = X & pair(bridge, D)
        q88 = X & pair(U, J)
        ok &= (count(q17) >= 2) & (count(q23) >= 4) & (count(q60) >= 2) & any1(q83) & any1(q88)
        qe = q17 | q23 | q60 | M | q88
        cf = H & two(qe & ~Y)
        ok &= (count(cf & E) <= 2*(count(qe & ~E) - 4)) & (count(cf & ~E) <= 2*(count(qe & E) - 4))
        bi, ui = near(q83) & bridge, near(q88) & U
        bi &= step(ui, lo)
        df = D & near(q17 | q23 | q60)
        uw = M & two(D & near(df))
        ok &= any1(bi) & any1(uw)
        RU = PU & near(plain & near(plain))
        masks = _lf_compress(ok, H, req, PP, RU, PM, J, L, D, G, bi, ui, q17, uw, q23, q60, q83, q88, mid, plain, prep, free)
        return np.flatnonzero(ok), masks

    def _lf_domains(masks):
        H, req, PP, RU, PM, J, L, D, G, bi, ui, q17, uw, q23, q60, q83, q88, mid, plain, prep, free = masks
        dom = [None] * 101
        for i in (4, 5): dom[i] = PP
        for i in (8, 11, 27, 36, 41, 44, 49, 74, 98): dom[i] = RU
        for i in (14, 77, 91): dom[i] = PM
        for i in (16, 79, 89): dom[i] = J
        for i in (24, 64): dom[i] = L
        for i in (18, 19, 21, 22, 61, 62, 81, 82): dom[i] = D
        dom[59], dom[84], dom[87] = G, bi, ui
        dom[17], dom[20], dom[23], dom[60], dom[63], dom[80], dom[83], dom[88] = q17, uw, q23, q60, q23, q17, q83, q88
        dom[15] = dom[78] = dom[90] = mid
        for i in (9, 10, 25, 26, 37, 38, 39, 40, 45, 46, 47, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 99, 100): dom[i] = plain
        for i in (6, 7, 12, 13, 42, 43, 75, 76, 85, 86): dom[i] = prep
        for i in (*range(28, 36), *range(50, 59), *range(92, 98)): dom[i] = free
        return dom

    def _lf_sweep(dom, start, stop):
        # Propagate directions. Only exterior points allow an immediate reversal.
        ext = np.array([0xe003]*17 + [0xffff]*3, np.uint16)[:, None]
        l = r = u = d = dom[start]
        step = 1 if start < stop else -1
        for i in range(start + step, stop + step, step):
            x = dom[i]
            a, b = ((l | u | d) << 1) & x, ((r | u | d) >> 1) & x
            c, e = _lf_up(u | l | r) & x, _lf_down(d | l | r) & x
            dom[i] = x = a | b | c | e
            m = ext & x
            l, r, u, d = a | m, b | m, c | m, e | m

    def _lf_union(dom, idx):
        res = dom[idx[0]].copy()
        for i in idx[1:]:
            res |= dom[i]
        return res

    def _lf_bundles(dom):
        # All positions tested here lie in the core or on its one-cell fringe.
        # Subsets of indices cannot share a smaller union of candidates.
        q = (17, 20, 23, 60, 63, 80, 83, 88)
        d = (18, 19, 21, 22, 61, 62, 81, 82)
        n = d + (16, 24, 59, 64, 79, 84, 87, 89)
        p = (4, 5, 8, 11, 14, 27, 36, 41, 44, 49, 74, 77, 91, 98)
        plain = (9, 10, 15, 25, 26, 37, 38, 39, 40, 45, 46, 47, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 78, 90, 99, 100)
        ok = np.ones(dom[4].shape[1], bool)
        for group in (q, d, n, p, plain, p+n):
            for parity in range(2):
                at = tuple(i for i in group if i%2 == parity)
                ok &= _lf_count(_lf_union(dom, at)) >= len(at)
        return ok

    def _lf_unique(dom, H, req):
        # Every H and every required Q must occur exactly once. If a site has
        # just one possible index, that index can belong only to that site.
        checked = (*range(4,28), *range(36,50), *range(59,92), *range(98,101))
        used = np.zeros_like(H)
        twice = np.zeros_like(H)
        for i in checked:
            x = dom[i]
            twice |= used & x
            used |= x
        ok = ~_lf_any((H | req) & ~used)
        forced = (H | req) & ~twice
        single = np.zeros_like(H)
        unique = []
        for i in checked:
            x = dom[i]
            s = x & forced
            want = _lf_any(s)
            x = np.where(want, s, x)
            cnt = _lf_count(x)
            once = cnt == 1
            z = x * once
            ok &= (cnt > 0) & (~want | once) & ~_lf_any(single & z)
            single |= z
            unique.append(once)
            dom[i] = x
        for i, done in zip(checked, unique):
            dom[i] &= ~(single * ~done)
        return ok

    def _lf_probe(masks):
        # Start with two stretches carrying six out of eight Q and the
        # shorter QHHQ region. In these stretches all points lie on H or
        # Q or on the one-site fringe. A reversal is never needed.
        dom = _lf_domains(masks)
        for i, end in ((91,74), (27,4), (74,91), (4,27), (64,59), (59,64)):
            l = r = u = d = dom[i]
            step = 1 if i < end else -1
            for j in range(i+step, end+step, step):
                x = dom[j]
                a = ((l | u | d) << 1) & x
                b = ((r | u | d) >> 1) & x
                c = _lf_up(u | l | r) & x
                e = _lf_down(d | l | r) & x
                l, r, u, d = a, b, c, e
                dom[j] = a | b | c | e
        E = np.array([0x5555, 0xaaaa]*10, np.uint16)[:, None]
        low, high = _lf_any(dom[91] & ~E), _lf_any(dom[91] & E)
        low &= _lf_any(dom[27] & ~E) & _lf_any(dom[64] & E)
        high &= _lf_any(dom[27] & E) & _lf_any(dom[64] & ~E)
        # Parity-specific role bounds.
        for t in ((20, 60, 80, 88), (17, 23, 63, 83), (18, 22, 62, 82), (19, 21, 61, 81),
                  (16, 18, 22, 24, 62, 64, 82, 84), (19, 21, 59, 61, 79, 81, 87, 89)):
            x = _lf_union(dom, t)
            e = E if t[0] % 2 == 0 else ~E
            low &= _lf_count(x & e) >= len(t)
            high &= _lf_count(x & ~e) >= len(t)
        k = np.concatenate((np.flatnonzero(low), np.flatnonzero(high)))
        even = np.where(np.arange(k.size) < low.sum(), E, ~E)
        return k, even, dom

    def _lf_arc(masks):
        H, req = masks[:2]
        ids, even, dom = _lf_probe(masks)
        if not ids.size:
            return ids
        H, req = H.take(ids, axis=1), req.take(ids, axis=1)
        for i in range(4, 101):
            dom[i] = dom[i].take(ids, axis=1) & (~even if i%2 else even)
        for iteration in range(6):
            if iteration:
                _lf_sweep(dom, 4, 100)
                _lf_sweep(dom, 100, 4)
            ok = _lf_bundles(dom) & _lf_unique(dom, H, req)
            k = np.flatnonzero(ok)
            ids = ids[k]
            if not k.size:
                break
            if iteration < 5:
                H, req = H.take(k, axis=1), req.take(k, axis=1)
                for i in range(4, 101):
                    dom[i] = dom[i].take(k, axis=1)
        return np.unique(ids)

    def late(rows):
        """Indices of boards requiring further checking. Leading dimension 17."""
        kept = []
        for start in range(0, rows.shape[1], 65536):
            indices, batches = [], []
            for j in range(start, min(rows.shape[1], start+65536), 4096):
                ids, masks = _lf_roles(rows[:, j:j+4096])
                if ids.size:
                    indices.append(j+ids)
                    batches.append(masks)
            if indices:
                positions = np.concatenate(indices)
                block = tuple(np.concatenate(x, axis=1) for x in zip(*batches))
                for j in range(0, len(positions), 8192):
                    part = tuple(x[:, j:j+8192] for x in block)
                    keep = _lf_arc(part)
                    kept.append(positions[j+keep])
        return np.concatenate(kept) if kept else np.empty(0, dtype=np.intp)

    return late

late = _make_late()


def _make_place():
    """Exact S100b placement on a fixed set of H cells. Python 3.10+, stdlib only.

    place(rows) returns 99 unit steps or None. Rows are unshifted integer masks
    with bit zero on the left. The board has at most 17 rows by 11 columns.
    A positive result covers the given H cells up to translation. Use this final search on the boards
    remaining after the faster necessary conditions.
    """
    from operator import index

    SEQUENCE = "PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH"
    _S = " " + SEQUENCE + " "
    _Q = tuple(i for i in range(2, 100) if _S[i-1:i+2] == "HPH")
    _H = tuple(i for i in range(1, 101) if _S[i] == "H")
    _PLAIN = tuple(i for i in _H if _S[i-1] != "P" and _S[i+1] != "P")
    assert len(_S) == 102 and len(_H) == 56 and len(_Q) == 8 and len(_PLAIN) == 26

    # Six blank rows and columns on each side. With both endpoints fixed, a
    # nine-P run is within five steps of some endpoint. The free tail has 3 P.
    _D = 23
    _N = 29 * _D
    _OFFSET = 6 * _D + 6
    _E = ((1 << (_N + 1)) - 1) // 3
    _O = _E << 1
    _DIR = {1: 'R', -1: 'L', _D: 'U', -_D: 'D'}
    _BIT = tuple(1 << i for i in range(_N))
    _NEAR = tuple(sum(1 << (j + delta) for delta in _DIR
                      if 0 <= j + delta < _N and
                      (abs(delta) == _D or j // _D == (j + delta) // _D))
                  for j in range(_N))


    # A diamond restricted to the required parity. Used for two-ended gaps.
    def _ball(r):
        return sum(1 << ((r + y) * _D + r + x) for y in range(-r, r + 1)
                   for x in range(abs(y) - r, r - abs(y) + 1, 2))

    def _table(r):
        m, offset = _ball(r), r * (_D + 1)
        return tuple(m << (j - offset) if j >= offset else m >> (offset - j)
                     for j in range(_N))


    _BALL = tuple(_table(r) for r in range(11))


    def _near(a):
        return (a << 1) | (a >> 1) | (a << _D) | (a >> _D)


    def _two(a):
        l, r, u, d = a << 1, a >> 1, a << _D, a >> _D
        return (l & r) | (u & d) | ((l | r) & (u | d))


    def _order():
        # Start at the Q-H-H-Q clusters and join up the short P bridges.
        order = (84, 83, 82, 81, 80, 79, 85, 86, 87, 88, 89, 90, 91, 78, 77, 76, 75, 74,
                 59, 60, 61, 62, 63, 64, 20, 19, 18, 17, 16, 21, 22, 23, 24,
                 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 25, 26, 27,
                 73, 72, 71, 70, 69, 68, 67, 66, 65, 98, 99, 100,
                 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49)
        seen = set()
        plan = []
        for i in order:
            assert i not in seen
            prev = i - 1 if i - 1 in seen else i + 1 if i + 1 in seen else 0
            other = min((a for a in seen if not prev or (a-i)*(prev-i)<0),
                        key=lambda a: abs(i-a), default=0)
            if abs(i-other)>10:
                other = 0
            plan.append((i, prev, other, _BALL[abs(i-other)] if other else None,
                         i in _PLAIN))
            seen.add(i)
        assert len(seen) == 74 and seen.issuperset(_H + _Q)
        gaps = ((98, 91), (49, 59), (36, 27), (4, 0))
        for a, b in gaps:
            assert a in seen and (not b or b in seen)
            for i in range(min(a, b)+1, max(a, b)):
                assert i not in seen and _S[i] == 'P'
                seen.add(i)
        assert len(seen) == 100
        return tuple(plan), gaps


    _PLAN, _GAPS = _order()


    def _finish(at, used):
        # Complete the long gaps exactly, in order of least slack in distance.
        todo = []
        for a, b in _GAPS:
            start = at[a]
            if b:
                end = at[b]
                dist = abs(start % _D - end % _D) + abs(start // _D - end // _D)
                if dist > abs(a-b):
                    return False
                todo.append((abs(a-b)-dist, a, b))
            else:
                todo.append((20, a, b))
        todo.sort()
        plan = []
        for _, a, b in todo:
            step = 1 if b>a else -1
            for i in range(a+step, b, step):
                plan.append((i, i-step, _BALL[abs(i-b)][at[b]] if b else -1))

        def fill(k, used):
            if k == len(plan):
                return True
            i, prev, limit = plan[k]
            options = _NEAR[at[prev]] & limit & ~used
            while options:
                bit = options & -options
                options ^= bit
                at[i] = bit.bit_length()-1
                if fill(k+1, used | bit):
                    return True
            return False

        return fill(0, used)


    def _check(at, H):
        if len(set(at[1:])) != 100 or sum(_BIT[at[i]] for i in _H) != H:
            raise AssertionError("inconsistent placement")
        if any(not (_NEAR[at[i-1]] & _BIT[at[i]]) for i in range(2, 101)):
            raise AssertionError("disconnected placement")
        return ''.join(_DIR[at[i]-at[i-1]] for i in range(2, 101))


    def place(rows):
        """Return an exact S100b walk on the prescribed H sites or None."""
        H = 0
        for y, row in enumerate(rows):
            x = index(row)
            if not 0 <= x < 2048 or y >= 17:
                raise ValueError('rows must fit within 17 rows and 11 columns')
            H |= x << (_OFFSET + y*_D)
        if H.bit_count() != 56 or (H & _E).bit_count() != 28:
            return None
        l, r, u, d = H << 1, H >> 1, H << _D, H >> _D
        two = (l & r) | (u & d) | ((l | r) & (u | d))
        three = (l & r & (u | d)) | (u & d & (l | r))
        interior = l & r & u & d & H
        X = two & ~H
        xe, xo = (X & _E).bit_count(), (X & _O).bit_count()
        se, so = 13-(interior & _E).bit_count(), 13-(interior & _O).bit_count()
        if xe < 4 or xo < 4 or se < 0 or so < 0:
            return None
        req = X & ((_E if xe == 4 else 0) | (_O if xo == 4 else 0))
        forced = req & ~three
        if H & _two(forced):
            return None
        # Both H neighbors of every required degree-two Q have to bond to it.
        # No H in this sequence bonds to two Q.
        locked = H & _near(forced)
        plain = H & ~locked & (interior | (_E if se else 0) | (_O if so else 0))
        regular = H & ~locked & ~interior
        # H adjacent to a Q along the walk. Those also touching a second
        # P (positions 59, 84, 87) need two distinct open neighbors.
        edge = H & _near(X)
        solo = edge & ~three
        # A Q is a singleton P between two H. In QHHQ the H must be
        # neighbors in edge. Only Q88 is absent from every QHHQ.
        pair = edge & _near(edge)
        qpair = X & _near(pair)
        middle = X & _two(pair)
        if not middle or solo.bit_count() < 3 or qpair.bit_count() < 7:
            return None
        # Every two-P bridge cell is adjacent to H and to its partner.
        free = ~H & ~req
        bridge = free & (l | r | u | d) & _near(free)
        # A pair of ordinary P can only occupy bridge cells. Each H
        # next to a longer ordinary run still needs one such cell at its end.
        regular &= _near(bridge)
        solo &= _near(bridge)
        # A plain H next to another plain H, next to both a regular
        # and a Q-adjacent H, or next to two distinct plain H.
        double = plain & _near(plain)
        mixed = plain & _near(edge) & _near(regular) & _two(edge|regular)
        along = double & _two(plain)
        flank = edge & _near(mixed)
        outer = edge & _near(double)
        entry = regular & _near(mixed)
        side = regular & _near(double)
        tail = regular & _near(regular)
        # The two P between 84 and 87 each touch a solo H.
        bridge_s = bridge & _near(solo)
        short = solo & _near(bridge_s & _near(bridge_s))
        dom = [0]*101
        dom[4] = dom[5] = tail
        for i in (8, 11, 27, 36, 41, 44, 49, 74, 98):
            dom[i] = side
        for i in (9, 10, 25, 26, 37, 40, 45, 48, 65, 73, 99, 100):
            dom[i] = double
        for i in (38, 39, 46, 47, 66, 67, 68, 69, 70, 71, 72):
            dom[i] = along
        dom[14] = dom[77] = dom[91] = entry
        dom[15] = dom[78] = dom[90] = mixed
        dom[16] = dom[79] = dom[89] = flank
        dom[24] = dom[64] = outer
        for i in (18, 19, 21, 22, 61, 62, 81, 82):
            dom[i] = pair
        dom[59] = solo
        dom[84] = dom[87] = short
        dom[17] = dom[80] = qpair & _near(flank) & _two(pair|flank)
        dom[20] = middle
        dom[23] = dom[63] = qpair & _near(outer) & _two(pair|outer)
        dom[60] = qpair & _near(solo) & _two(pair|solo)
        dom[83] = qpair & _near(short) & _two(pair|short)
        dom[88] = X & _near(short) & _near(flank) & _two(short|flank)
        for i in (6, 7, 12, 13, 42, 43, 75, 76, 85, 86):
            dom[i] = bridge
        # All sites are distinct. A color has exactly 13 H without a P
        # neighbor along the chain. Interior H use that quota first.
        at = [0]*101
        slip = [se, so]

        def dfs(k, used):
            if k == 74:
                return _finish(at, used)
            i, prev, other, limit, charge = _PLAN[k]
            opts = dom[i] & ~used
            if prev:
                opts &= _NEAR[at[prev]]
            else:
                opts &= colors[i&1]
            if other:
                opts &= limit[at[other]]
            while opts:
                bit = opts & -opts
                opts ^= bit
                site = at[i] = bit.bit_length()-1
                if charge and not bit & interior:
                    c = site & 1
                    if not slip[c]:
                        continue
                    slip[c] -= 1
                    if dfs(k+1, used|bit):
                        return True
                    slip[c] += 1
                elif dfs(k+1, used|bit):
                    return True
            return False

        # A fixed parity phase must have room for the four Q of each color.
        qe = dom[20] | dom[60] | dom[80] | dom[88]
        qo = dom[17] | dom[23] | dom[63] | dom[83]
        for colors in ((_E, _O), (_O, _E)):
            even, odd = colors
            if not (dom[20] & even and dom[60] & even and dom[80] & even and
                    dom[88] & even and dom[17] & odd and dom[83] & odd):
                continue
            if (qe & even).bit_count() < 4 or (qo & odd).bit_count() < 4:
                continue
            if (dom[23] & odd).bit_count() < 2 or req & ~((qe & even) | (qo & odd)):
                continue
            if dfs(0, 0):
                return _check(at, H)
        return None

    return place

place = _make_place()

def check_walk():
    x = y = 0
    sites=[]
    for i,letter in enumerate(S100B):
        if letter=='H':
            sites.append((x,y))
        if i < 99:
            c = WALK50[i]
            x += (c=='R')-(c=='L')
            y += (c=='U')-(c=='D')
    for t in range(8):
        board=np.zeros((17,1),np.uint16)
        a,b=zip(*[(u*(1-2*(t&1)),v*(1-(t&2))) for u,v in sites])
        if t&4:a,b=b,a
        for x,y in zip(a,b):
            board[y-min(b),0]|=1<<(x-min(a))
        assert preliminary(board).tolist()==[0]
        assert late(board).tolist()==[0]
        answer=place(board[:,0].tolist())
        assert answer and walk(S100B,answer)==50
    print('Witness passed all eight orientations',flush=True)

def check_boards(boards,label,expected):
    start=time.process_time()
    seen=intermediate=final=queued=0
    pending=[]
    def finish():
        nonlocal queued,final
        z=np.ascontiguousarray(np.concatenate(pending,axis=1))
        pending.clear()
        queued=0
        ids=late(z)
        for k in ids:
            board=z[:,k].tolist()
            result=place(board)
            if result:
                raise AssertionError(('Possible counterexample',board,result,walk(S100B,result)))
        final+=len(ids)
    for block,b in enumerate(boards):
        seen+=b.shape[1]
        ids=preliminary(b[:11] if label=='square' else b)
        if len(ids):
            pending.append(np.take(b,ids,axis=1))
            intermediate+=len(ids)
            queued+=len(ids)
            if queued>=49152:
                finish()
        if block%5000==0:
            print(label,seen,intermediate,final,'cpu',round(time.process_time()-start,3),flush=True)
    if pending:
        finish()
    if expected is not None:
        assert seen==expected,(seen,expected)
    print(label,'done',seen,intermediate,final,'cpu',round(time.process_time()-start,3),flush=True)
    return seen,intermediate,final

def narrow_boards(batch=16384):
    """Generate canonical S100b width <= 10 H boards after necessary tests.

    Each yielded array is C-contiguous uint16 with 17 rows. Its columns
    represent candidate H layouts. The leftmost site is bit 0 of a row.
    Unused trailing rows are zero. This is the connected-core search only.
    """
    from collections import defaultdict

    import numpy as np

    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    W=10
    N=56;P=22;M=1<<W;Q=8


    def log(*args):
        print("narrow",round(time.process_time(),3),*args,flush=True)

    a=np.arange(M,dtype=np.int32)
    rev=np.asarray([int(format(int(i),f'0{W}b')[::-1],2)for i in a],dtype=np.int32)
    pc=np.asarray([int(i).bit_count()for i in a],np.uint8)

    # x is the preceding row, y the new row. Read rows with the low bit on the left.
    # t tracks uncertain sites in y. For H, these have three known H neighbors.
    # For non-H, these have one known H neighbor. Exactly known candidates are ready.
    # A pair (y,t) and its reflection share a state. The low bit of Z records the flip.

    def setup():
        x=a[:,None];y=a[None,:]
        l=(y<<1)&(M-1);r=y>>1
        ready=~y&((l&r)|(x&(l|r)))
        t=(x&y&l&r)|(~y&(l|r|x)&~ready)
        k=y*M+t;r=rev[y]*M+rev[t]
        both=np.minimum(k,r)
        cost=pc[y&~x]+pc[y&~(y<<1)]
        states,where=np.unique(both,return_inverse=True)
        z=where.reshape((M,M)).astype(np.int32)*2+(r<k)
        cost[0,0]=77
        area=np.zeros((W+1,P+1),np.uint8)
        for k in range(W+1):
            for d in range(P+1):area[k,d]=max(j*min(W,k+d-j)for j in range(d+1))
        md=np.asarray([[np.searchsorted(area[k],n)for n in range(N+1)]for k in range(W+1)],np.uint8)
        return states//M,states%M,z.ravel(),ready.astype(np.int32).ravel(),cost,md
    X,T,Z,R,C,D=setup();S=len(X);F=int(np.argmax(X>0));EMPTY=F
    log('setup',S,F)

    # Pre-sort new rows by feasibility threshold, for each x. If j more nonempty
    # rows follow y, the remaining budget d permits at most d-j new vertical runs.
    # D[k,m] is a lower bound on d when k sites in y must accommodate m future H.

    def order(n):
        art=np.where(pc<=n,D[pc,n-pc.astype(np.int32)],77).astype(np.uint8)
        cost=C+art
        idx=np.argsort(cost,kind='stable').astype(np.int32)
        count=np.bincount((a[:,None]*256+cost).ravel(),minlength=M*256).reshape(M,256)[:,:P+1]
        return (idx+a[:,None]*M).ravel(),np.cumsum(count.T,axis=0,dtype=np.int32)

    def arcs(v,idx,L):
        L=L[X[v]]
        v=v[L>0];L=L[L>0]
        if len(v)==0:return
        for k in range(0,len(v),4096):
            b=v[k:k+4096];l=L[k:k+4096]
            offset=l.cumsum(dtype=np.int32)-l
            row=np.repeat(np.arange(len(b),dtype=np.int32),l)
            j=idx[np.arange(len(row),dtype=np.int32)+(X[b]*M-offset)[row]]
            d=C.ravel()[j]
            y=j&(M-1)
            yield b,row,j,d,y,offset

    # Reachability is acyclic. A nonempty y decreases the residual population n.
    # An empty y preserves n but forces the next y to be nonempty. Within each
    # (n,d) bucket, x!=0 is therefore processed first in forward order.

    def reach():
        V=np.zeros((N+1,P+1,S),np.bool_)
        V[N,P,0]=True
        work=0
        for n in range(N,0,-1):
            ds=np.nonzero(V[n].any(axis=1))[0]
            if len(ds)==0:continue
            oi,ns=order(n)
            for d in ds:
                u=V[n,d]
                for f,t in ((F,S),(0,F)):
                    v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                    for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                        V[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]=True
                        work+=len(row)
            if n%56==0:log('n',n,work)
        log('reach',V.sum(),work)
        return V

    # Uncolored lower bound. Column j gives the minimum number of future H
    # interiors subject to j additional possible Q sites. Values >=63 mean
    # impossible, and 63 + 56 < 256 leaves an exact uint8 bound at every step.

    def costs(V):
        idx=np.zeros(V.shape,np.int32)
        idx[V]=np.arange(V.sum(),dtype=np.int32)+1
        U=np.full((int(V.sum())+1,Q+1),63,np.uint8);U[idx[0][V[0]],0]=0
        qrange=np.arange(Q+1,dtype=np.int32)[None,:]
        for n in range(1,N+1):
            ds=np.nonzero(V[n].any(axis=1))[0]
            if len(ds)==0:continue
            oi,ns=order(n)
            for d in ds:
                u=V[n,d]
                for f,t in ((0,F),(F,S)):
                    v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                    for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                        assert o[-1]<len(row)
                        ch=idx[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]
                        x=j>>W;t0=T[b][row]&y
                        dc=pc[R[j]]+pc[t0&~x];di=pc[t0&x]
                        ru=U[ch[:,None],np.maximum(0,qrange-dc[:,None])]+di[:,None]
                        U[idx[n,d,b]]=np.minimum.reduceat(ru,o,axis=0)
            if n%56==0:log('cost',n)
        log('root',U[idx[N,P,0]])
        return idx,U

    # For a state z, h counts H remaining on the checker color matching the
    # next row's even bit positions. q,r are the two candidate deficits and i,j
    # are the two interior allowances. Fields occupy 16,5,3,3,4,4 bits.

    def pack(z,h,q,r,i,j):
        return z.astype(np.int64)+(h.astype(np.int64)<<16)+(q.astype(np.int64)<<21)+(r.astype(np.int64)<<24)+(i.astype(np.int64)<<27)+(j.astype(np.int64)<<31)

    def unpack(t):
        return tuple(((t>>s)&m).astype(np.int32) for s,m in ((0,65535),(16,31),(21,7),(24,7),(27,15),(31,15)))

    def follow(n,d,key,oi,ns,idx,U):
        v,h0,q0,r0,i0,j0=unpack(key)
        L=ns[d,X[v]]
        good=np.flatnonzero(L)
        for k in range(0,len(good),4096):
            b=good[k:k+4096];l=L[b]
            offset=l.cumsum(dtype=np.int32)-l
            row=np.repeat(np.arange(len(b),dtype=np.int32),l)
            j=oi[np.arange(len(row),dtype=np.int32)+(X[v[b]]*M-offset)[row]]
            row=b[row].astype(np.int32)
            x=j>>W; y=j&(M-1)
            p0=(T[v[row]]&y)
            B=p0&~x; F=p0&x
            h=h0[row]-pc[y&0x555]
            i=i0[row]-pc[F&0xaaa];e=j0[row]-pc[F&0x555]
            q=np.maximum(0,q0[row]-pc[R[j]&0x555]-pc[B&0xaaa])
            r=np.maximum(0,r0[row]-pc[R[j]&0xaaa]-pc[B&0x555])
            rn=n-pc[y].astype(np.int32);rd=d-C.ravel()[j].astype(np.int32)
            z=Z[j]//2
            assert np.all(idx[rn,rd,z]!=0)
            # Each future horizontal run can correct a color imbalance by at most one.
            valid=(np.abs(2*h-rn)<=rd)&(h>=0)&(h<=rn)&(i>=0)&(e>=0)&(U[idx[rn,rd,z],q+r]<=i+e)
            # Advancing one row swaps checker colors. Reflection in an even strip
            # also swaps colors and cancels the first effect.
            flip=((Z[j]&1)==0) | bool(W%2)
            t=np.flatnonzero(valid)
            destkey=pack(z[t],np.where(flip,rn-h,h)[t],np.where(flip,r,q)[t],np.where(flip,q,r)[t],np.where(flip,e,i)[t],np.where(flip,i,e)[t])
            yield rn[t]*64+rd[t]*2+(z[t]>=EMPTY),destkey,row[t],(y[t]+(Z[j[t]]&1)*M).astype(np.uint16)


    assert S<65536 and X[0]==T[0]==0

    def forward(idx,U):
        pending=defaultdict(list)
        root=pack(*map(np.int32,(0,28,4,4,13,13)))
        pending[64*N+2*P]=[np.atleast_1d(root)]
        keys={}
        nodes=edges=0
        for n in range(N,0,-1):
            oi,ns=order(n)
            for d in range(2*P+1,-1,-1):
                bucket=n*64+d
                if bucket not in pending:continue
                key=np.unique(np.concatenate(pending.pop(bucket)))
                keys[bucket]=key
                nodes+=len(key)
                for sel,t,_,_ in follow(n,d//2,key,oi,ns,idx,U):
                    if not len(sel):continue
                    edges+=len(sel)
                    o=np.argsort(sel,kind='stable')
                    sel=sel[o];t=t[o]
                    split=np.r_[0,np.flatnonzero(sel[1:]!=sel[:-1])+1,len(sel)]
                    for a,b in zip(split,split[1:]):
                        k=int(sel[a])
                        if k>=64:pending[k].append(t[a:b].copy())
            if not n%8:log('forward',n,nodes,edges,sum(len(k) for group in pending.values() for k in group))
        assert not pending
        log('forward completed',nodes,edges)
        return keys
    def expand_ranges(start,count):
        count=count.astype(np.int32,copy=False)
        subtotal=np.cumsum(count,dtype=np.int32)
        p=np.repeat(np.arange(len(start),dtype=np.int32),count)
        offsets=np.arange(len(p),dtype=np.int32)+(start+count-subtotal)[p]
        return p,offsets

    def unique_lists(labels,children,starts,counts):
        # Use a fingerprint to propose equal lists, but always compare each entry.
        raw=(children.astype(np.uint64)<<11)|labels.astype(np.uint64)
        h=raw*np.uint64(0x9e3779b97f4a7c15)
        h=(h^(h>>30))*np.uint64(0xbf58476d1ce4e5b9)
        hashes=np.bitwise_xor.reduceat(h,starts)
        order=np.argsort(hashes)
        a=order[:-1];b=order[1:]
        match=(hashes[a]==hashes[b])&(counts[a]==counts[b])
        k=np.flatnonzero(match)
        if len(k):
            old=a[k];new=b[k]
            which,p=expand_ranges(starts[old],counts[old])
            q=p+(starts[new]-starts[old])[which]
            match[k[np.unique(which[raw[p]!=raw[q]])]]=False
        sel=np.r_[True,~match]
        first=order[sel]
        ids=np.empty(len(starts),np.int32)
        ids[order]=np.cumsum(sel,dtype=np.int32)-1
        return first,ids

    def reverse_graph(idx,U,keys):
        capacity=2600000;limit=55000000
        start=np.empty(capacity,np.int32);degree=np.empty(capacity,np.uint16)
        paths=np.empty(capacity,np.int64);anycol=np.empty(capacity,np.uint16)
        allcol=np.empty(capacity,np.uint16);maxheight=np.empty(capacity,np.uint8)
        child=np.empty(limit,np.int32);label=np.empty(limit,np.uint16)
        start[:2]=degree[:2]=anycol[:2]=allcol[:2]=maxheight[:2]=paths[:2]=0
        paths[1]=1
        nodes=2;edges=0
        ids={}
        for n in range(1,N+1):
            oi,ns=order(n)
            for d in range(2*P+2):
                bucket=n*64+d
                if bucket not in keys:continue
                key=keys[bucket]
                dest=ids[bucket]=np.zeros(len(key),np.int32)
                cand=[];steps=[];rows=[]
                for sel,t,row,step in follow(n,d//2,key,oi,ns,idx,U):
                    if not len(sel):continue
                    o=np.argsort(sel,kind='stable')
                    sel=sel[o];t=t[o]
                    tmp=np.ones(len(o),np.int32)
                    split=np.r_[0,np.flatnonzero(sel[1:]!=sel[:-1])+1,len(sel)]
                    for a,b in zip(split,split[1:]):
                        k=int(sel[a])
                        if k>=64:
                            j=np.searchsorted(keys[k],t[a:b])
                            assert (keys[k][j]==t[a:b]).all()
                            tmp[a:b]=ids[k][j]
                    ch=np.empty(len(o),np.int32);ch[o]=tmp
                    ok=ch>0
                    if ok.any():
                        cand.append(ch[ok]);steps.append(step[ok]);rows.append(row[ok])
                if not cand:continue
                ca=np.concatenate(cand);st=np.concatenate(steps)
                deg=np.bincount(np.concatenate(rows),minlength=len(key)).astype(np.int32)
                alive=deg>0;deg=deg[alive]
                off=np.cumsum(deg,dtype=np.int32)-deg
                first,group=unique_lists(st,ca,off,deg)
                dest[alive]=nodes+group
                deg=deg[first]
                _,e=expand_ranges(off[first],deg)
                off=np.cumsum(deg,dtype=np.int32)-deg
                st=st[e];ca=ca[e]
                node_slice=slice(nodes,nodes+len(deg));arc_slice=slice(edges,edges+len(st))
                nodes+=len(deg);edges+=len(st)
                assert nodes<=capacity and edges<=limit
                start[node_slice]=arc_slice.start+off
                degree[node_slice]=deg
                child[arc_slice]=ca;label[arc_slice]=st
                weights=paths[ca]
                assert int(weights.max())*int(deg.max())<1<<63
                paths[node_slice]=np.add.reduceat(weights,off)
                maxheight[node_slice]=np.maximum.reduceat(maxheight[ca],off)+1
                for vec,op in ((anycol,np.bitwise_or),(allcol,np.bitwise_and)):
                    suffix=vec[ca]
                    masks=np.where(st>=M,rev[suffix],suffix).astype(np.uint16)|(st&(M-1))
                    vec[node_slice]=op.reduceat(masks,off)
            if not n%8:log('reverse',n,nodes,edges)
        assert ids[N*64+P*2][0]==nodes-1
        assert paths[nodes-1]==179308362334 and maxheight[nodes-1]==17
        log('graph',nodes,edges,paths[nodes-1])
        return (start[:nodes],degree[:nodes],paths[:nodes],anycol[:nodes],allcol[:nodes],maxheight[:nodes],child[:edges],label[:edges])

    def bridge(graph):
        start,degree,paths,anycol,allcol,maxheight,child,label=graph
        size=len(paths);root=size-1
        # Find contiguous antichains in reverse topological order. For every
        # vertex v < b its successors have smaller indices than first.
        levels=[]
        b=size
        while b>2:
            last=int(start[b-1])+int(degree[b-1])
            first=int(child[:last].max())+1
            assert 2<=first<b
            levels.append((first,b));b=first
        log('levels',len(levels))
        prefixes=np.zeros(len(paths),np.int64);prefixes[root]=1
        marked=np.empty(len(child),np.bool_)
        for a,b in levels:
            # Each node's prefix count is complete before it is propagated.
            for lo in range(a,b,200000):
                hi=min(b,lo+200000)
                s=int(start[lo]);e=int(start[hi-1])+int(degree[hi-1])
                p=np.repeat(prefixes[lo:hi],degree[lo:hi].astype(np.int32))
                assert np.all(p>0)
                np.add.at(prefixes,child[s:e],p)
                marked[s:e]=(child[s:e]!=1)&(p<=paths[child[s:e]])
        assert prefixes[1]==paths[root]
        # Preserve two lists of arcs. Marked arcs are traversed backwards.
        # The others remain forward. After a forward arc no later arc can
        # be marked, since prefix counts increase and suffix counts decrease.
        reverse_degree=np.zeros(size,np.int32);new_degree=np.zeros(size,np.int32)
        pa=np.zeros(size,np.int64);sa=np.zeros(size,np.int64)
        for lo in range(2,size,200000):
            hi=min(size,lo+200000)
            s=int(start[lo]);e=int(start[hi-1])+int(degree[hi-1])
            starts=start[lo:hi]-s
            mark=marked[s:e]
            new_degree[lo:hi]=np.add.reduceat(~mark,starts,dtype=np.int32)
            sa[lo:hi]=np.add.reduceat(np.where(mark,0,paths[child[s:e]]),starts)
            pre=np.repeat(prefixes[lo:hi],degree[lo:hi].astype(np.int32))[mark]
            dest=child[s:e][mark]
            np.add.at(reverse_degree,dest,1)
            np.add.at(pa,dest,pre)
        assert not pa[1] and not sa[root]
        assert int(np.max(pa))*int(np.max(sa))<1<<62
        assert np.sum(pa*sa)==paths[root]
        log("join",int(np.sum(pa*sa)),np.count_nonzero(pa*sa),pa.sum(),sa.sum(),pa.max(),sa.max())
        def locations(d):
            return np.cumsum(d,dtype=np.int32)-d
        rstart=locations(reverse_degree);fstart=locations(new_degree)
        rchild=np.empty(int(reverse_degree.sum()),np.int32)
        rlabel=np.empty(len(rchild),np.uint16)
        offset=rstart.copy()
        # Compact forward lists in place while filling reverse lists in groups.
        for lo in range(2,size,200000):
            hi=min(size,lo+200000)
            s=int(start[lo]);e=int(start[hi-1])+int(degree[hi-1])
            mark=marked[s:e]
            parent=np.repeat(np.arange(lo,hi,dtype=np.int32),degree[lo:hi].astype(np.int32))
            dest=child[s:e][mark]
            if len(dest):
                order=np.argsort(dest)
                dest=dest[order]
                first=np.r_[0,np.flatnonzero(dest[1:]!=dest[:-1])+1].astype(np.int32)
                index=np.arange(len(order),dtype=np.int32)
                out=index+offset[dest]-np.maximum.accumulate(np.where(np.r_[True,dest[1:]!=dest[:-1]],index,0))
                rchild[out]=parent[mark][order]
                rlabel[out]=label[s:e][mark][order]
                offset[dest[first]]+=np.diff(first,append=len(dest)).astype(np.int32)
            target=slice(int(fstart[lo]),int(fstart[hi-1])+int(new_degree[hi-1]))
            child[target]=child[s:e][~mark]
            label[target]=label[s:e][~mark]
        assert (offset==rstart+reverse_degree).all()
        fs=int(new_degree.sum())
        return (pa,sa,(rstart,reverse_degree,rchild,rlabel,root),(fstart,new_degree,child[:fs],label[:fs],1))

    def halves(graph,junction,count,back):
        start,degree,dest,step,finish=graph
        size=int(count.sum())
        result=np.zeros((17,size),np.uint16)
        flip=np.zeros(size,np.uint16)
        lengths=np.zeros(size,np.uint8)
        nodes=junction
        groups=np.arange(len(nodes),dtype=np.int32)
        filling=np.cumsum(count,dtype=np.int32)-count
        rows=np.zeros((0,len(nodes)),np.uint16)
        orient=np.zeros(len(nodes),np.uint16)
        for depth in range(1,18):
            mult=degree[nodes]
            assert np.all(mult>0)
            p,arcs=expand_ranges(start[nodes],mult)
            new=dest[arcs];z=step[arcs]
            old=orient[p];orient=old^(z>>10)
            y=z&1023
            y=np.where((orient if back else old)!=0,rev[y],y).astype(np.uint16)
            nextrows=np.empty((depth,len(p)),np.uint16)
            for k in range(depth-1):nextrows[k]=rows[k,p]
            nextrows[-1]=y
            groups=groups[p]
            done=new==finish
            if np.any(done):
                gp=groups[done]
                which,first,number=np.unique(gp,return_index=True,return_counts=True)
                out=np.arange(len(gp),dtype=np.int32)+np.repeat(filling[which]-first,number)
                result[:depth,out]=nextrows[:,done]
                flip[out]=orient[done]
                lengths[out]=depth
                filling[which]+=number.astype(np.int32)
            if done.all():break
            keep=~done
            nodes=new[keep];groups=groups[keep];orient=orient[keep]
            rows=nextrows[:,keep]
        assert np.all(lengths>0) and np.array_equal(filling,np.cumsum(count))
        return result,flip,lengths



    def _two(x,inside):
        a = x << 1
        b = x >> 1
        c = np.empty_like(x)
        d = np.empty_like(x)
        c[0] = inside
        c[1:] = x[:-1]
        d[-1] = 0
        d[:-1] = x[1:]
        return (a&b)|(c&d)|((a|b)&(c|d))

    def _near(x,inside):
        t = (x<<1)|(x>>1)
        t[1:] |= x[:-1]
        t[:-1] |= x[1:]
        t[0] |= inside
        return t

    def _n(x):
        return np.bitwise_count(x).sum(axis=0,dtype=np.uint8)

    def count_half_A(rows,inside,extended=False,possible=None):
        """Return uint8 upper bounds for A, M, then optional four costs.

        rows is uint16 with shape (height, batch), nearest row first.
        inside is uint16 with shape (batch,), the opposite seam row.
        If possible is supplied, use inside as intersection and possible as
        union of all rows that might meet this half.
        Sum a and m over both sides, requiring a>=7 and m>=1.
        If extended, combine we of one side with wo of the other and vice
        versa, requiring each sum <=40. Likewise be + bo must be <=13.
        """
        h = rows
        if possible is None:
            possible = inside
        x = ~h&_two(h,possible)
        x0 = ~inside&((possible<<1)|(possible>>1)|h[0])
        n = h&_near(x,x0)
        d = n&_near(n,possible)
        a = _n(x&_near(d,possible))
        m = _n(x&_two(d,possible))
        if not extended:
            return a,m
        l,r = h<<1,h>>1
        u,v = np.empty_like(h),np.empty_like(h)
        u[0],v[-1] = inside,0
        u[1:],v[:-1] = h[:-1],h[1:]
        i = h&l&r&u&v
        hi = i.copy()
        hi[0] = h[0]&l[0]&r[0]&possible&v[0]
        i0 = possible&(possible<<1)&(possible>>1)&h[0]
        y = (l&r&(u|v)) | (u&v&(l|r))
        w = h&~(hi|_near(hi,i0)|d|(n&~y))
        e = np.array([0x5555,0xaaaa]*16,np.uint16)[:h.shape[0],None]
        ie,io = _n(i&e),_n(i&~e)
        we,wo = _n(w&e)+ie+2*io,_n(w&~e)+io+2*ie
        rigid = h&y&~hi
        l,r = rigid<<1,rigid>>1
        u[0],v[-1] = 0,0
        u[1:],v[:-1] = rigid[:-1],rigid[1:]
        triple = ~h&((l&r&(u|v))|(u&v&(l|r)))
        quad = ~h&l&r&u&v
        be = ie+_n(triple&~e)+_n(quad&~e)
        bo = io+_n(triple&e)+_n(quad&e)
        return a,m,we,wo,be,bo

    bitwidth=np.array([x.bit_length() for x in range(M)],np.uint16)
    backwards=rev.astype(np.uint16)
    mirrors=np.array([backwards>>(W-w) for w in range(W+1)],np.uint16)
    minwidth=np.array([next((w for w in range(int(t).bit_length(),W+1) if mirrors[w,t]>=t),11) for t in range(M)],np.uint16)
    def relative(y,f):
        return np.where(f,backwards[y],y).astype(np.uint16)

    def metadata(half,count,other,other_count,pre):
        rows,flip,length=half
        h=int(length.max())
        offsets=np.cumsum(other_count,dtype=np.int32)-other_count
        certain=np.repeat(np.bitwise_and.reduceat(other[0][0],offsets),count)
        possible=np.repeat(np.bitwise_or.reduceat(other[0][0],offsets),count)
        a,m,we,wo,be,bo=count_half_A(rows[:h],certain,True,possible)
        if not pre:we,wo,be,bo=wo,we,bo,be
        col=np.bitwise_or.reduce(rows[:h],axis=0)
        last=rows[length-1,np.arange(len(length))]
        assert last.min()>0
        # Pack pairwise tests into disjoint lanes. No sum can overflow its lane.
        # A>=7 and M>=1. W charges <=40 and rigid charges <=13 on each color.
        fields=[(4,np.minimum(a,7)+int(pre)),(2,np.minimum(m,1)+int(not pre)),
                (7,(41 if pre else 63)-np.minimum(we,41)),
                (7,(41 if pre else 63)-np.minimum(wo,41)),
                (5,(14 if pre else 15)-np.minimum(be,14)),
                (5,(14 if pre else 15)-np.minimum(bo,14))]
        if pre:
            top=relative(last,flip)
            width=bitwidth[relative(col,flip)]
            want=np.where(width>=minwidth[top],0,minwidth[top])
            # Width must be large enough to keep this top row under reflection.
            # The combined set of columns must also reach the left edge.
            fields.extend([(11,1024-top),
                           (2,1+((flip!=0)|((col&1)!=0))),
                           (2,1+((flip==0)|((col&512)!=0))),
                           (5,16-np.where(flip==0,want,0)),
                           (5,16-np.where(flip!=0,want,0)),
                           (6,26-width-length)])
        else:
            fields.extend([(11,np.minimum(last,backwards[last])),
                           (2,(col&1)),(2,col>>9),
                           (5,bitwidth[col]),(5,bitwidth[backwards[col]]),
                           (6,28-length)])
        packed=np.zeros(len(last),np.uint64)
        peak=np.zeros(len(count),np.uint64)
        first=np.cumsum(count,dtype=np.int32)-count
        mask=0;shift=0
        for bits,value in fields:
            assert value.max() < 1<<bits
            packed |= value.astype(np.uint64)<<shift
            peak |= np.maximum.reduceat(value,first).astype(np.uint64)<<shift
            shift+=bits
            mask|=1<<(shift-1)
        assert shift<=64
        return packed,np.uint64(mask),col,last,peak

    def output_tables(p,s):
        # All 17-row windows are in-bounds views of padded 33-row storage.
        # The P half has its seam first and is reversed into top-first order.
        rp,fl,lp=p
        rs=s[0]
        pv=np.zeros((len(lp),33),np.uint16)
        pv[:,:17]=relative(rp[::-1],fl[None,:]).T
        w=np.lib.stride_tricks.sliding_window_view(pv,17,axis=1)
        top=w[np.arange(len(lp)),17-lp]
        sv=np.zeros((2,rs.shape[1],33),np.uint16)
        sv[0,:,16:]=rs.T
        sv[1,:,16:]=backwards[rs].T
        bottom=np.lib.stride_tricks.sliding_window_view(sv,17,axis=2)
        return top,bottom

    def full_pairs(P,S,pm,sm,ip,is_,views):
        rp,fl,lp=P;rs,_,ls=S
        f=fl[ip]
        c=relative(pm[2][ip]|sm[2][is_],f)
        w=bitwidth[c];h=lp[ip]+ls[is_]
        t=relative(pm[3][ip],f)
        b=relative(sm[3][is_],f)
        ok=((c&1)!=0)&(h>=w)&(h+w<=22)&(t<=b)&(t<=mirrors[w,b])&(t<=mirrors[w,t])
        if not ok.any():return None
        # Resolve first-row ties by comparing later rows in order.
        ix=np.flatnonzero(ok)
        for flipud,fliplr,u in ((True,False,b),(True,True,mirrors[w,b]),(False,True,mirrors[w,t])):
            use=ix[t[ix]==u[ix]]
            depth=1
            while len(use):
                use=use[h[use]>depth]
                if not len(use):break
                p=ip[use];s=is_[use]
                def row_at(z):
                    off=np.asarray(z,dtype=np.int32)-lp[p].astype(np.int32)
                    a=np.where(off<0,rp[np.maximum(-off-1,0),p],rs[np.maximum(off,0),s])
                    return relative(a,f[use])
                v=row_at(depth)
                z=row_at(h[use]-1-depth if flipud else depth)
                if fliplr:z=mirrors[w[use],z]
                ok[use[v>z]]=False
                use=use[v==z]
                depth+=1
        if not ok.any():return None
        p=ip[ok];s=is_[ok];f=fl[p]
        top,bottom=views
        output=top[p]
        output|=bottom[f,s,16-lp[p]]
        return output.T

    def join_slices(p,s,pa,sa):
        pm,sm=metadata(p,pa,s,sa,True),metadata(s,sa,p,pa,False)
        assert pm[1]==sm[1]
        op=np.cumsum(pa,dtype=np.int32)-pa
        os=np.cumsum(sa,dtype=np.int32)-sa
        pkeep=((pm[0]+np.repeat(sm[4],pa))&pm[1])==pm[1]
        skeep=((sm[0]+np.repeat(pm[4],sa))&sm[1])==sm[1]
        pidx=np.flatnonzero(pkeep).astype(np.int32)
        sidx=np.flatnonzero(skeep).astype(np.int32)
        pa=np.add.reduceat(pkeep,op,dtype=np.int32)
        sa=np.add.reduceat(skeep,os,dtype=np.int32)
        op=np.cumsum(pa,dtype=np.int32)-pa
        os=np.cumsum(sa,dtype=np.int32)-sa
        take=np.flatnonzero((pa>0)&(sa>0))
        bins=np.floor(np.log(pa[take])*4).astype(np.int32)*256+np.floor(np.log(sa[take])*4).astype(np.int32)
        take=take[np.argsort(bins)]
        pa,sa,op,os=pa[take],sa[take],op[take],os[take]
        views=output_tables(p,s)
        A,B=pm[0][pidx],sm[0][sidx]
        # Rectangular batches are padded with zero words. A zero first half
        # cannot set the A lane, and a zero second half cannot set the M lane.
        n=len(pa)
        lo=0
        while lo<n:
            hi=min(n,lo+max(1,300000//max(1,int(pa[lo])*int(sa[lo]))))
            while hi>lo+1 and (hi-lo)*int(pa[lo:hi].max())*int(sa[lo:hi].max())>500000:
                hi=(hi+lo+1)//2
            def rectangle(c,off,vector):
                sizes=c[lo:hi]
                j=np.arange(sizes.max(),dtype=np.int32)[None,:]
                valid=j<sizes[:,None]
                return np.where(valid,vector[np.where(valid,j+off[lo:hi,None],0)],0)
            a=rectangle(pa,op,A);b=rectangle(sa,os,B)
            for r in range(0,a.shape[1],max(1,500000//((hi-lo)*b.shape[1]))):
                v=a[:,r:r+max(1,500000//((hi-lo)*b.shape[1])),None]+b[:,None,:]
                v &= pm[1]
                g,q,t=np.nonzero(v==pm[1])
                if len(g):
                    ip=pidx[op[lo+g]+q+r];is_=sidx[os[lo+g]+t]
                    out=full_pairs(p,s,pm,sm,ip,is_,views)
                    if out is not None:yield out
            lo=hi

    def all_joined(data,batch):
        pa,sa,pgraph,sgraph=data
        junction=np.flatnonzero((pa>0)&(sa>0)).astype(np.int32)
        a=pa[junction];b=sa[junction]
        bins=np.floor(np.log(a)*5).astype(np.int32)*256+np.floor(np.log(b)*5).astype(np.int32)
        junction=junction[np.argsort(bins)]
        total=checked=last=0
        buf=np.empty((17,batch),np.uint16)
        filled=0
        start=0
        while start<len(junction):
            stop=min(start+10000,len(junction))
            group=junction[start:stop]
            work=np.cumsum(pa[group]+sa[group])
            stop=start+max(1,int(np.searchsorted(work,200000)))
            nodes=junction[start:stop]
            ca=pa[nodes].astype(np.int32);cb=sa[nodes].astype(np.int32)
            p=halves(pgraph,nodes,ca,True);s=halves(sgraph,nodes,cb,False)
            for out in join_slices(p,s,ca,cb):
                total+=out.shape[1];k=0
                while k<out.shape[1]:
                    length=min(batch-filled,out.shape[1]-k)
                    buf[:,filled:filled+length]=out[:,k:k+length]
                    k+=length;filled+=length
                    if filled==batch:
                        yield buf
                        filled=0;buf=np.empty((17,batch),np.uint16)
            checked+=int(pa[nodes]@sa[nodes])
            if checked>=last+1000000000:
                log('raw paths',checked,'surviving boards',total)
                last=checked
            start=stop
        if filled:yield np.ascontiguousarray(buf[:,:filled])
        assert checked==179308362334
        log('finished',checked,total)

    V=reach()
    idx,U=costs(V)
    del V
    keys=forward(idx,U)
    graph=reverse_graph(idx,U,keys)
    del idx,U,keys
    data=bridge(graph)
    del graph
    # Print a reproducibility tag for the arrays freshly computed above.
    # No decision in the search or claimed interval depends on this digest.
    import hashlib
    tag=hashlib.sha256()
    for item in (*data[:2],*data[2],*data[3]):
        tag.update(np.ascontiguousarray(item).view(np.uint8))
    log("graph tag",tag.hexdigest())
    yield from all_joined(data,batch)


def main():
    start=time.process_time()
    check_disconnected()
    check_walk()
    check_boards(square_boards(8192),'square',219022527)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)
    check_boards(narrow_boards(16384),'narrow',None)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)
    print(json.dumps({"interval":["50","50"]}))

if __name__=="__main__":
    main()
