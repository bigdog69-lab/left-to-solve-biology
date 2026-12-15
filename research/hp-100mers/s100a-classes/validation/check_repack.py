"""Check the packed board representation against a site-by-site traversal.

Run python3 -I check_repack.py path/to/run.py
"""
import inspect
import runpy
import sys

import numpy as np


def reference(rows, width):
    words = np.zeros((2, rows.shape[1]), dtype=np.uint64)
    offset = [0, 0]
    for y, row in enumerate(rows):
        for x in range(width):
            color = (x + y) % 2
            occupied = ((row >> x) & 1).astype(np.uint64)
            words[color] |= occupied << offset[color]
            offset[color] += 1
    return words


def check(n, h, split, rng):
    # Vary one row through all masks in every possible row position.
    stride = 1 << n
    isolated = np.zeros((h, h * stride), dtype=np.uint16)
    for y in range(h):
        isolated[y, y*stride:(y+1)*stride] = np.arange(stride, dtype=np.uint16)
    # Combine arbitrary masks across stripe boundaries.
    dense = rng.integers(0, stride, size=(h, 100000), dtype=np.uint16)
    for rows in (isolated, dense):
        expected = reference(rows, n)
        actual = np.stack(split(rows))
        assert actual.dtype == np.uint64
        np.testing.assert_array_equal(actual, expected)
    print(f'{n} x {h} passed {isolated.shape[1]} isolated and {dense.shape[1]} random boards')
    return isolated.shape[1] + dense.shape[1]


def main(path):
    from pathlib import Path
    from hashlib import sha256
    print("SHA256",sha256(Path(path).read_bytes()).hexdigest())
    program = runpy.run_path(path)
    rng = np.random.default_rng(313)
    total = 0
    frames = set()
    for n, h, filt in program['_word_filters']:
        split = inspect.getclosurevars(filt).nonlocals['split']
        total += check(n, h, split, rng)
        frames.add((n, h))
    assert frames == {(9, 14), (11, 11), (7, 18)}
    assert total == 332000
    print(f'Packing matched on all {total} boards')


if __name__ == '__main__':
    main(sys.argv[1])
