"""Positive controls generated independently of the 50-contact walk."""
from random import Random
import numpy as np


def hamiltonian_layouts(sequence, trials=4000):
    """Build complete paths on square and rectangular patches.

    In each update, connect the first site to a nonconsecutive adjacent
    site and break the edge just before that site in the path. Reversing
    the intervening prefix then gives a path covering the same patch.
    Check the path before projecting H membership.
    """
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert len(sequence) == 100
    rng = Random(594823)
    marks = [i for i, ch in enumerate(sequence) if ch == 'H']
    out = np.zeros((17, trials), np.uint16)
    for j in range(trials):
        if j in (0, trials // 2):
            width = 10 if j == 0 else 6
            height = (100 + width - 1) // width
            path = [x + 1j*y for y in range(height)
                    for x in (range(width) if y % 2 == 0 else reversed(range(width)))][:100]
        for _ in range(14):
            if rng.getrandbits(1):
                path.reverse()
            z = path[0]
            choices = [path.index(q) for q in (z+1, z-1, z+1j, z-1j)
                       if q in path and q != path[1]]
            if choices:
                cut = rng.choice(choices)
                path[:cut] = path[:cut][::-1]
        assert len(set(path)) == len(path) == 100
        assert all(abs(a-b) == 1 for a, b in zip(path, path[1:]))
        dy = rng.randrange(18-height)
        dx = rng.randrange(11-width)
        for i in marks:
            z = path[i]
            out[int(z.imag)+dy, j] |= 1 << (int(z.real)+dx)
    return np.unique(out, axis=1)
