"""Independent checks of family bounds, half ordering and frame trimming."""
from pathlib import Path
from types import SimpleNamespace
import hashlib
import runpy
import sys

import numpy as np


def check_bounds(lib, rng):
    widths = (6, 6, 6, 6, 6, 6, 2, 3, 3, 4, 3, 3, 2, 2, 2, 4)
    upper = (16, 16, 16, 16, 10, 8, 1, 2, 2, 3, 2, 2, 1, 1, 1, 5)
    assert tuple(lib['_width']) == widths[:-1]
    assert tuple(lib['_minima']) == upper[4:-1]
    offsets = [sum(widths[:i]) for i in range(len(widths))]
    all_bits = 2**64 - 1

    def pack(cost):
        return sum(int(x) << bit for x, bit in zip(cost, offsets))

    def direct_and(words):
        x = all_bits
        for w in words:
            x &= int(w)
        return x

    def packed_subset():
        counts = rng.integers(0, 6, 1500, dtype=np.int32)
        counts[0] = counts[-1] = 0
        starts = counts.cumsum(dtype=np.int32) - counts
        rows = int(counts.sum())
        fields = rng.integers(0, np.array(upper)+1, size=(rows, 16))
        fields[rng.random(fields.shape) < 0.82] = 0
        # Force shared failures even when there are many members.
        forced = np.repeat(np.arange(len(counts)), counts)
        for lane in range(16):
            fields[forced % 41 == lane, lane] = upper[lane]
        words = np.array([pack(r) for r in fields], np.uint64)
        meta = starts, counts, np.arange(rows, dtype=np.int32), words
        bound = lib['_family_words'](meta)
        expected = [direct_and(words[i:i+n]) for i, n in zip(starts, counts)]
        assert expected == bound.tolist()
        lengths = rng.integers(1, 6, 700, dtype=np.int32)
        order = np.repeat(np.arange(len(lengths), dtype=np.int32), lengths)
        sig = rng.integers(0, len(counts), len(order), dtype=np.int32)
        sig[:lengths[0]] = 0
        which = rng.integers(0, len(lengths), 12000, dtype=np.int32)
        which[:len(lengths)] = np.arange(len(lengths))
        out = lib['_floor']((sig, order, len(lengths), which), bound)
        members = [[] for _ in lengths]
        for group, index in zip(order, sig):
            members[group].extend(range(starts[index], starts[index]+counts[index]))
        raw = [direct_and(words[j] for j in g) for g in members]
        assert [raw[j] for j in which] == out.tolist()
        return out, [members[j] for j in which], fields

    left, top, a = packed_subset()
    right, bot, b = packed_subset()
    live = np.array([bool(x and y) for x, y in zip(top, bot)])
    slack = rng.integers(0, 7, (4, int(live.sum())), dtype=np.int8)
    keep = live.copy()
    prior = lib['_family_ok'](left[live], right[live], slack)
    keep[keep] = prior
    checked = rejected = 0
    for i, k in enumerate(np.flatnonzero(live)):
        cap = np.r_[slack[:, i], upper[4:]]
        low = [((int(left[k]) >> bit) & ((1 << width)-1)) +
               ((int(right[k]) >> bit) & ((1 << width)-1))
               for bit, width in zip(offsets, widths)]
        assert keep[k] == np.all(low <= cap)
        pairs = a[top[k], None, :] + b[None, bot[k], :]
        checked += pairs.shape[0] * pairs.shape[1]
        if not keep[k]:
            assert not np.any(np.all(pairs <= cap, axis=2))
            rejected += 1
    assert 0 < rejected < len(prior) and not keep[~live].any()
    print('Nonempty families', len(prior), 'rejected', rejected,
          'member pairs checked', checked)

    # Probe each lane at its upper endpoints and at all budget boundaries.
    costs = []
    for j, maximum in enumerate(upper):
        for x in range(maximum+1):
            for y in range(maximum+1):
                for cap in (range(14 if j < 2 else 13) if j < 4 else (maximum,)):
                    q = [0, 0, 0, 0]
                    if j < 4:
                        q[j] = cap
                    costs.append((x << offsets[j], y << offsets[j], q, x+y <= cap))
    f, g, q, truth = zip(*costs)
    got = lib['_family_ok'](np.array(f, np.uint64), np.array(g, np.uint64), np.array(q, np.int8).T)
    assert np.array_equal(got, truth)
    print('Scalar lane comparisons', len(truth))


def check_order(lib, rng):
    slots = lib['SLOTS']
    lengths = rng.integers(2, 10, 10000, dtype=np.int32)
    size = int(lengths.sum())
    row_ids = rng.permutation(size).astype(np.int32)
    start = lengths.cumsum(dtype=np.int32)-lengths
    table = (None,)*6 + (lengths, start, row_ids)
    b = np.zeros((size, 17), np.uint16)
    heights = rng.integers(1, 11, size)
    b[:, 7:] = rng.integers(1, 1024, (size, 10), dtype=np.uint16) * (np.arange(10) < heights[:, None])
    n = slots*len(lengths)
    raw = rng.integers(0, 1024, size=(4, n), dtype=np.uint16)
    live = rng.random(n) < 0.54
    flags = sum(raw[j].astype(np.uint64) << (10*j) for j in range(4))
    flags[~live] = 0
    slack = rng.integers(0, 12, (4, n), dtype=np.uint8)
    hist = SimpleNamespace(masks=flags, slack=slack)

    def scoring(h, lo, up, x0, i0, quota, pre, odd):
        assert pre and not odd
        ok = ((h[0] ^ up ^ lo ^ i0) & 3) != 0
        charges = np.vstack((h, x0, quota)).astype(np.int8)
        return ok, charges

    got = lib['_groups'](table, hist, b, scoring, True, False)
    off, count, ids, cost = got
    reference = []
    for key in np.flatnonzero(flags):
        row = key // slots
        for i in row_ids[start[row]:start[row]+lengths[row]]:
            reference.append((key, i))
    keys, which = np.array(reference, dtype=np.int32).T
    assert len(keys) > 262144
    ok, z = scoring(b[which, 7:].T, 1023-raw[1, keys], raw[0, keys],
                    raw[2, keys], raw[3, keys], slack[:, keys].astype(np.int8), True, False)
    target = np.bincount(keys[ok], minlength=n)
    assert np.array_equal(count, target)
    assert np.array_equal(off, target.cumsum()-target)
    assert np.array_equal(ids, which[ok])
    assert np.array_equal(cost, z[:, ok].T)
    print('Ordered half memberships', len(keys), 'retained', len(ids))


def check_frames(lib, rng):
    count = 0
    for odd in (True, False):
        for height in range(1, 11):
            n = 1537
            h = np.zeros((10, n), np.uint16)
            h[:height] = rng.integers(0, 1024, (height, n), dtype=np.uint16)
            h[height-1] |= 1
            h[-1, -1] = 1
            a = rng.integers(0, 1024, (4, n), dtype=np.uint16)
            args = a[0] & a[1], a[0] | a[1], a[2], a[3]
            q = rng.integers(0, 7, (4, n), dtype=np.int8)
            # An extra member ensures that the first call uses the full height.
            keep, charges = lib['score'](h, *args, q, True, odd)
            take, cost = lib['score'](h[:, :-1], *(x[:-1] for x in args), q[:, :-1], True, odd)
            assert np.array_equal(take, keep[:-1])
            assert np.array_equal(cost, charges[:, :-1])
            count += len(take)
    print('Full and trimmed score comparisons', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'candidate/run.py'
    print('SHA256', hashlib.sha256(src.read_bytes()).hexdigest())
    program = runpy.run_path(str(src))
    random = np.random.default_rng(321499)
    check_bounds(program, random)
    check_order(program, random)
    check_frames(program, random)
