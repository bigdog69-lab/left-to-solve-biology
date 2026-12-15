"""Try each simple lattice segment joining two frame cells across 4, 5 or 6 P steps."""
import hashlib
from pathlib import Path
import numpy as np

if not __debug__:raise RuntimeError("Keep assertions enabled")
src=Path(__file__).resolve().parents[1]/'candidate/run.py'
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
s=src.read_text()
start=s.index("def _checkerboard_screen")
prefix=s[start:s.index("    def run(a,b,s):",start)]
i=s.index("        def span(x,k,p,t,n):",start)
j=s.index("        p=P[ids]",i)
env={'np':np}
exec(prefix+'\n'.join(line[4:] for line in s[i:j].splitlines())+'\n    return span\n',env)

def paths(length,path=((0,0),)):
    if len(path)==length+1:
        yield path
        return
    x,y=path[-1]
    for z in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
        if z not in path:
            yield from paths(length,path+(z,))

total=outside=0
for gap,expected in [(4,284),(5,780),(6,2172)]:
    offsets=np.asarray(list(paths(gap+1)),dtype=np.int16)
    assert offsets.shape==(expected,gap+2,2)
    for n,h in ((9,14),(11,11),(7,18)):
        span=env['_checkerboard_screen'](n,h)
        for k in (0,1):
            # Each column has only the actual interior P sites of that
            # particular path, with nothing else allowed on either color.
            starts=np.asarray([(x,y) for y in range(h) for x in range(n) if (x+y)%2==k],np.int16)
            xy=(offsets[None,:,:,:]+starts[:,None,None,:]).reshape(-1,gap+2,2)
            inside=((xy[:,:,0]>=0)&(xy[:,:,0]<n)&(xy[:,:,1]>=0)&(xy[:,:,1]<h))
            good=inside[:,-1]
            xy=xy[good]
            inside=inside[good]
            flat=xy[:,:,0]+n*xy[:,:,1]
            bits=np.where(inside,1,0).astype(np.uint64)<<np.where(inside,flat//2,0).astype(np.uint64)
            same=np.bitwise_or.reduce(bits[:,2:-1:2],axis=1)
            other=np.bitwise_or.reduce(bits[:,1:-1:2],axis=1)
            keep=span(bits[:,0],k,same,other,gap)
            assert (keep&bits[:,-1]).all()
            ext=int(np.count_nonzero(~inside.all(axis=1)))
            total+=len(keep)
            outside+=ext
            print('Gap',gap,'frame',n,h,'color',k,'all retained',len(keep),'with excursions',ext)
print('Translated segments',total,'including exterior excursions',outside,'lost 0')
