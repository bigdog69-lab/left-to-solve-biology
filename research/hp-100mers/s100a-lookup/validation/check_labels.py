"""Check both precomputed endpoint separators by direct distances on the padded grid.

Run with python3 -I validation/check_labels.py, or supply a candidate run.py.
The enumeration uses Manhattan distances and does not compute diagonal residues.
"""
import hashlib
from pathlib import Path
import runpy
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"candidate/run.py"
m=runpy.run_path(str(src))
print("SHA256",hashlib.sha256(src.read_bytes()).hexdigest())
size=0
for name,limit,n,k in [("_diff_colors",4,5,2),("_sep",6,6,3)]:
    labels=m[name]
    assert len(labels)==n
    assert all(f.shape==(12,1) and f.dtype==np.uint16 for f in labels)
    size+=sum(f.nbytes for f in labels)
    codes={}
    for x in range(16):
        for y in range(12):
            codes[x,y]=sum(1<<j for j,f in enumerate(labels) if int(f[y,0])&(1<<x))
    assert len(set(codes.values()))==(limit//2+1)**2
    count=0
    for (x,y),a in codes.items():
        assert a.bit_count()==k
        assert a and a!=(1<<n)-1
        for (u,v),b in codes.items():
            d=abs(x-u)+abs(y-v)
            if d==0 or d>limit or d%2:continue
            assert a&~b, (name,x,y,u,v)
            count+=1
    print(name,"sites",len(codes),"ordered distinct pairs",count,"masks",n,"weight",k)
print("Table bytes",size)

# Check each scheduling threshold immediately below, at and above the cutoff.
assert m['SLOTS']==16
for k in range(16):
    cutoff=128*2**sum((k>>i)&1 for i in range(4))
    for n in (cutoff-1,cutoff,cutoff+1):
        key=np.array([k,16+k,16*904+k],np.int32)
        words=np.full(16*905,(n<<40)+((1<<40)-1),np.uint64)
        actual=(words[key]>>40)>=m['_threshold'][key%16]
        assert np.all(actual==(n>=cutoff))
a=[m['_q19_reach'],m['_q19_leave'],m['_threshold'],*m['_diff_colors'],*m['_sep']]
print('Scheduling classes',16,'counts per class',3)
print('Combined table data bytes',sum(x.nbytes for x in a))
