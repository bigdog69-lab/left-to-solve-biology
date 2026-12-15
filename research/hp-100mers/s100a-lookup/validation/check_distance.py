"""Independently check the Q19 distance masks by propagating lattice steps.

Run from the round directory with python3 -I validation/check_distance.py
or pass a trusted candidate script as the first argument.
"""
import hashlib
from pathlib import Path
import runpy
import sys
import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'candidate/run.py'
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
m=runpy.run_path(str(src))
seq=' '+m['S100A']
code=src.read_text()
targets=(7,8,9,10,16,17,18,20,21,22,23,24,25,26,27,32,33,36,37,38)
assert all(seq[j]=='H' or seq[j-1:j+2]=='HPH' for j in targets)
assert code.count('for j in '+str(targets).replace(' ','')+':')==1
assert code.count('masks[j]=masks[j]&_q19_reach[s,gap,anchor]')==1
assert code.count('outside[j]=distance<=gap')==1

# Start from each anchor, allowing all four moves including backtracking.
# The opposite branch may start from any site just across the seam.
# Any target below the cut reachable from farther away is also reachable
# in exactly as many moves from some site on this first opposite row.
directions=((1,0),(-1,0),(0,1),(0,-1))
fixed=left=right=0
for k in (0,1):
    anchors=[(x,y) for x in range(10) for y in range(10) if (x+y)%2==k]
    fx=np.array([0]+[1<<((x+11*y)//2) for x,y in anchors],np.uint64)
    ix=m['_ct'](fx-1)+1
    ix[fx==0]=0
    assert len(set(ix))==51
    for n,site in enumerate([None]+anchors):
        i=ix[n]
        active={site} if site else {(x,-1) for x in range(10) if (x-1)%2==k}
        for gap in range(1,20):
            active={(x+dx,y+dy) for x,y in active for dx,dy in directions}
            expected=sum(1<<((x+11*y)//2) for x,y in active if 0<=x<10 and 0<=y<10)
            assert int(m['_q19_reach'][k,gap,i])==expected,(site,gap)
            # Outside support includes all earlier opportunities to leave.
            assert bool(m['_q19_leave'][k,i]<=gap)==any(y<0 for x,y in active)
            left+=1
            right+=1
        fixed+=1
print('Anchor indices',fixed,'local masks',left,'opposite flags',right,'target chain positions',len(targets))
print('All distance masks and flags matched direct lattice steps.')
