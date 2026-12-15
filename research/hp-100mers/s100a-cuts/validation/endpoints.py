"""Check endpoint partitions and the second-fringe projection for ordinary runs."""
from pathlib import Path
import itertools
import runpy
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')

def labels(program):
    seen = []
    for distance,name in ((4,'_diff_colors'),(6,'_sep')):
        mask = program[name]
        assert len(mask) == 4
        signatures = {}
        for x, y in itertools.product(range(2,12),range(10)):
            signs = tuple((int(row[y,0]) >> x) & 1 for row in mask)
            signatures[x,y] = signs
        count = 0
        for (x,y),(u,v) in itertools.combinations(signatures,2):
            d = abs(x-u)+abs(y-v)
            if 0 < d <= distance and d % 2 == 0:
                count += 1
                assert signatures[x,y] != signatures[u,v]
        seen.append(count)
    print('Distinct same-color pairs at lattice distances through four and six',*seen)

def excursions():
    # Distances from one outer column of the frame. A block of m positions
    # beyond the first fringe fits inside the ordinary run of k positions.
    # Both adjacent first-fringe positions are occupied, so m <= k - 2.
    total = 0
    for m in range(1, 6-2+1):
        for steps in itertools.product((1,-1,1j,-1j), repeat=m-1):
            path = [2+0j]
            for z in steps:
                path.append(path[-1]+z)
            if path[-1].real != 2 or any(z.real < 2 for z in path):
                continue
            height = int(path[-1].imag)
            spare = m-1-abs(height)
            assert spare >= 0 and not spare % 2
            vertical = [2+0j]
            for j in range(spare//2):
                vertical.extend((2+1j,2+0j))
            for j in range(abs(height)):
                vertical.append(vertical[-1]+(1j if height>0 else -1j))
            assert len(vertical)==m
            assert all(z.real==2 for z in vertical)
            assert vertical[0]==path[0] and vertical[-1]==path[-1]
            extended = [1+0j,*vertical,1+height*1j]
            assert all(abs(a-b)==1 for a,b in zip(extended,extended[1:]))
            total+=1
    print('Second-fringe excursion shapes through length four',total)

if __name__=='__main__':
    labels(runpy.run_path(str(Path(sys.argv[1]))))
    excursions()
