"""Positive walk and direct partner census checks for the Q19 half-board pass.

Run with python3 -I validation/check_anchor.py from s100a-q19.
Pass 'scaled' or 'partners' to run one test independently.
"""
import hashlib
from pathlib import Path
import runpy
import sys

import numpy as np

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

v = Path(__file__).resolve().parent
root = v.parents[1]
src = v.parent / 'candidate/run.py'


def adapted(path, edits):
    # Retain the independent control in the earlier submission. Only the
    # changed comparison or additional assertions are inserted in memory.
    code = path.read_text()
    for old, new in edits:
        assert code.count(old) == 1, (path, old)
        code = code.replace(old, new)
    namespace = dict(__name__='controls', __file__=str(path), selected=[])
    exec(compile(code, str(path), 'exec'), namespace)
    return namespace


def scaled(lib):
    # Every valid pair has Q19 on one side, so each of the two omission
    # fields can use at most one additional unit across the two halves.
    # The original allowance passed to each half remains unchanged.
    tests = adapted(root / 's100a-python/validation/check_score.py', [
        ('(total[:4]<=left)', '(total[:4]<=np.vstack((2*left[:2]+1,left[2:])))')
    ])

    def force_anchor(*args):
        return lib['score'](*args, shared=True, hot=None)

    tests['main'](force_anchor)
    print('Scaled Q19 checks passed', flush=True)


def partners(lib):
    # Count literal partners per physical row and allowance class. Compare
    # against the high word for each row, including repeated signatures.
    live = '        assert np.array_equal(F.masks[which]!=0,live)'
    pair = '    assert int(valid.sum())==w[2]'
    tests = adapted(root / 's100a-optimized/validation/check_join.py', [
        (live, live + '\n        assert np.array_equal(F.masks[which]>>40,np.bincount(a,minlength=m))'),
        (pair, pair + '\n    if valid.any() and not selected:'
         '\n        selected.append((upper[i[valid][:1]].copy(),lower[j[valid][:1]].copy()))')
    ])
    tests['run'](lib)
    upper, lower = tests['selected'][0]
    for k in (127, 128, 129):
        for a, b in ((upper, np.repeat(lower, k, axis=0)),
                     (np.repeat(upper, k, axis=0), lower)):
            result = tests['control'](a, b, lib)
            assert result[2] == k
    print('Partner counts passed, including 127, 128, 129 on both sides', flush=True)


if __name__ == '__main__':
    modes = {'scaled': scaled, 'partners': partners}
    todo = sys.argv[1:] or list(modes)
    if set(todo) - modes.keys():
        raise SystemExit('Expected scaled or partners')
    print('SHA256', hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
    lib = runpy.run_path(str(src))
    for mode in todo:
        modes[mode](lib)
