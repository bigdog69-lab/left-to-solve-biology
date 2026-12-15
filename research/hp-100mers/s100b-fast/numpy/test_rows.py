"""Local transition tests for row_count.py, independent of its full counts.

Run python3 -I test_rows.py on Linux. No graph or data files are needed.
"""
import random
import runpy
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def cells(row, width):
    return {j for j in range(width) if row & (1 << j)}


def mask(indices):
    return sum(1 << i for i in indices)


def reverse(row, width):
    return mask(width - i - 1 for i in cells(row, width))


def direct(x, y, width):
    old = cells(x, width)
    new = cells(y, width)
    if not x and not y:
        return None
    if width == 11:
        def gaps(s):
            return set(range(min(s), max(s) + 1)) - s if s else set()
        left, right = gaps(old), gaps(new)
        for group in (left, right):
            if any(abs(i - j) <= 2 for i in group for j in group if i != j):
                return None
        if left & (new | right) or right & old:
            return None
    cost = sum((i - 1 not in new) + (i not in old) for i in new)
    pending, ready = set(), set()
    for i in range(width):
        known = (i - 1 in new) + (i + 1 in new) + (i in old)
        if i in new and known == 3 or i not in new and known == 1:
            pending.add(i)
        if i not in new and known >= 2:
            ready.add(i)
    state = y, mask(pending)
    reflected = tuple(reverse(row, width) for row in state)
    return cost, mask(ready), min(reflected, state), reflected < state


def test(width):
    path = Path(__file__).with_name('row_count.py')
    saved = sys.argv
    try:
        sys.argv = [str(path), str(width)]
        b = runpy.run_path(str(path))
    finally:
        sys.argv = saved
    assert b['S'] == {10: 33354, 11: 7749}[width]
    rng = random.Random(100 + width)
    m = 1 << width
    # Dense random pairs stress invalid width-11 transitions. Interval pairs
    # make sure we also exercise thousands of legal transitions at that width.
    def interval():
        start = rng.randrange(width)
        end = rng.randrange(start, width)
        return mask(range(start, end + 1))

    def sample():
        cases = [0, 1, m - 1, m - 2, m // 2, m // 3]
        for x in cases:
            for y in cases:
                yield x, y
        for _ in range(10000):
            yield rng.randrange(m), rng.randrange(m)
            yield interval(), interval()

    seen = 0
    for x, y in sample():
        expected = direct(x, y, width)
        if expected is None:
            assert b['C'][x, y] > 22
            continue
        seen += 1
        z = int(b['Z'][x*m + y])
        state = b['X'][z >> 1], b['T'][z >> 1]
        assert expected == (b['C'][x, y], b['R'][x*m + y], state, bool(z & 1))
    assert seen > 10000
    np = b['np']
    values = (b['S']-1, 28, 4, 4, 13, 13)
    assert b['unpack'](b['pack'](*map(np.int32, values))) == values
    groups = [(np.array([1, 3, 1]), np.array([2, 4, 8], np.uint64)),
              (np.array([3, 2]), np.array([16, 32], np.uint64))]
    keys, counts = b['agg'](groups)
    assert keys.tolist() == [1, 2, 3] and counts.tolist() == [10, 32, 20]
    try:
        b['agg']([(np.array([1, 1]), np.array([2**63, 2**63], np.uint64))])
    except AssertionError:
        pass
    else:
        raise AssertionError("unsafe aggregate accepted")
    print('Width', width, 'passed. Tested 20,036 row pairs, including', seen, 'legal pairs.')


if __name__ == "__main__":
    for width in (10, 11):
        test(width)
