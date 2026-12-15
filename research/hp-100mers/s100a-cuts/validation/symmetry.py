"""Cross-check the square boundary test against explicit lattice images."""
from pathlib import Path
import sys
import textwrap
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are required")
source = Path(sys.argv[1]).read_text()
square = source[source.index("def _make_square_boards"):source.index("square_boards = _make_square_boards")]
def select(region, start, end):
    part = region[region.index(start):]
    return textwrap.dedent(part[:part.index(end)])
code = select(square, "        rev = np.array", "        bits =")
code += select(square, "            left = np.zeros(c.sum()", "            return suffix")
code += 'ending = packed\n'
code += select(square, "            pl = np.zeros(len(state)", "            for i, j in zip(cuts")
code += select(square, "                x,y=begin.take(p)", "                sel=np.flatnonzero(ok)")
checker = compile(code, "boundary test", "exec")
def sides(x):
    # Eleven occupied bits are read left to right or top to bottom.
    weights = 1 << np.arange(11, dtype=np.uint64)
    w = x[:, (0,-1), :] @ weights
    z = x[:, :, (0,-1)].transpose(0,2,1) @ weights
    return (w[:,0]<<33)|(w[:,1]<<22)|(z[:,0]<<11)|z[:,1]
def check(x,orient):
    # The independent reference uses the four reflected images of each
    # orientation, measuring the four outer edges directly from the cells.
    best = []
    for y in (x,x.transpose(0,2,1)) if orient else (x,):
        for v in (y,y[:,::-1,:]):
            best.extend((sides(v),sides(v[:,:,::-1])))
    expected = best[0] == np.minimum.reduce(best)
    rows = (x @ (1<<np.arange(11,dtype=np.uint16))).T
    count=len(x)
    p=np.arange(count,dtype=np.int32)
    q=p[::-1]
    env = dict(np=np, orient=orient, prefix=rows[:8],suffix=rows[8:,::-1],
               p=p, q=q, c=np.ones(count,np.int32), state=p)
    exec(checker,env)
    assert np.array_equal(expected,env['ok'])
    return int(expected.sum())
rng=np.random.default_rng(381119)
for orient in (False,True):
    n=0
    accepted=0
    for i in range(32):
        x=rng.integers(0,2,size=(2048,11,11),dtype=np.uint16)
        # Introduce ties on individual edges, as well as symmetric pictures.
        x[:512,-1] = x[:512,0]
        x[512:1024,0,:] = x[512:1024,:,0]
        x[1024:1280] &= x[1024:1280,::-1,:].copy()
        x[1280:1536] &= x[1280:1536,:,::-1].copy()
        x[1536:1792] &= x[1536:1792].transpose(0,2,1).copy()
        if not orient:
            x[:, 1+i%9]=0
        accepted+=check(x,orient)
        n+=len(x)
    print(8 if orient else 4,"images per test,",n,"boundary tests,",accepted,"accepted, all matched")
