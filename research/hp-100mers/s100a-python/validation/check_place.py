"""Positive and negative tests for place(). Pass the candidate module as 'module'."""
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

place = module['place']
SEQ = module['S100A']
WALK = module['WALK48']
move = dict(U=1j, D=-1j, R=1, L=-1)
def positions(steps):
    path = [0j]
    for x in steps:
        path.append(path[-1] + move[x])
    return path

def marked(path):
    return {z for z,s in zip(path,SEQ) if s=='H'}

def norm(cells):
    shift = min(z.real for z in cells)+1j*min(z.imag for z in cells)
    return frozenset(z-shift for z in cells)

def verify(cells, dx, dy):
    rows = [0]*18
    for z in cells:
        rows[int(z.imag)+dy] |= 1 << (int(z.real)+dx)
    steps = place(rows)
    assert isinstance(steps,str) and len(steps)==99
    path = positions(steps)
    assert len(set(path))==100 and norm(marked(path))==cells
    return (sum((z+1 in cells)+(z+1j in cells) for z in cells)-39)

count=0
boards=set()
for rotation, sign in product((1,1j,-1,-1j),(1,-1)):
    cells=norm(
        {rotation*complex(z.real,sign*z.imag) for z in marked(positions(WALK))})
    boards.add(cells)
    for dx,dy in product(range(12-int(max(z.real for z in cells))),
                         range(18-int(max(z.imag for z in cells)))):
        assert verify(cells,dx,dy)==48
        count+=1
assert len(boards)==8 and count==184
print('Every witness symmetry and translation',count,flush=True)

# Exchange nearby steps in a self-avoiding path, keeping only valid paths.
rng=Random(295748)
steps=WALK
extra=0
for _ in range(120000):
    lo=rng.randrange(98)
    hi=rng.randrange(lo+2,min(99,lo+10)+1)
    trial=steps[:lo]+steps[lo:hi][::-1]+steps[hi:]
    path=positions(trial)
    if len(set(path))!=100:
        continue
    if rng.randrange(10)==0:steps=WALK
    else:steps=trial
    cells=norm({z*1j for z in marked(path)})
    if cells in boards or max(z.real for z in cells)>=12 or max(z.imag for z in cells)>=18:
        continue
    boards.add(cells)
    dx=rng.randrange(12-int(max(z.real for z in cells)))
    dy=rng.randrange(18-int(max(z.imag for z in cells)))
    if sum((z+1 in cells)+(z+1j in cells) for z in cells)<83:continue
    verify(cells,dx,dy)
    extra+=1
    if extra==64:
        break
assert extra==64,extra
print('Distinct additional known-valid H layouts',extra,flush=True)
# These 22 boards were sampled from the previous C++ search and each
# rejected by its exact placement stage. They are regression fixtures.
cases = [
    [3, 127, 255, 254, 246, 498, 510, 254, 60],
    [28, 508, 1016, 1016, 1008, 764, 1022, 254, 48],
    [5, 511, 511, 415, 254, 254, 254, 62, 12],
    [14, 126, 114, 254, 252, 248, 504, 504, 248, 240, 112],
    [4, 28, 28, 412, 508, 508, 1022, 1022, 1008, 192, 192, 128],
    [6, 14, 78, 127, 119, 119, 127, 126, 126, 62, 56],
    [16, 63, 510, 510, 414, 510, 254, 254, 204],
    [4, 12, 14, 14, 30, 30, 30, 63, 63, 62, 62, 248, 120, 112],
    [54, 63, 127, 255, 255, 254, 230, 118, 124],
    [2, 14, 254, 1018, 1022, 1022, 510, 412, 28, 12],
    [6, 6, 31, 63, 255, 249, 504, 508, 508, 126],
    [3, 63, 127, 126, 31, 31, 254, 254, 126, 15],
    [12, 14, 14, 62, 510, 462, 1022, 1020, 1020, 224],
    [16, 496, 892, 894, 1022, 1022, 126, 124, 112, 48],
    [48, 254, 510, 510, 414, 508, 1020, 1004, 96],
    [2, 782, 830, 1022, 1023, 496, 496, 496, 496, 224],
    [14, 31, 127, 255, 207, 238, 126, 126, 124, 28],
    [24, 248, 252, 508, 412, 508, 254, 254, 254, 130],
    [24, 255, 255, 510, 510, 480, 254, 254, 28],
    [2, 14, 126, 126, 246, 246, 510, 510, 508, 960],
    [4, 7, 31, 255, 255, 127, 126, 58, 62, 62, 38],
    [24, 30, 31, 62, 62, 60, 124, 124, 1008, 1008, 480, 480],
]
for rows in cases:
    assert sum(x.bit_count() for x in rows)==55 and place(rows) is None
print('Prior negative placement fixtures',len(cases),flush=True)
for bad in ([-1],[4096],[0]*19):
    try:
        place(bad)
    except ValueError:
        pass
    else:
        raise AssertionError(bad)
assert place([]) is None
print('Bad inputs rejected')
