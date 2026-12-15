"""Check the Q19 split from the selected source using direct cell coordinates."""
from pathlib import Path
from hashlib import sha256
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
src=Path(sys.argv[1]).read_bytes()
print("SHA256",sha256(src).hexdigest())
s=src.decode()
start=s.index("def _checkerboard_screen")
head=s[start:s.index("    def run(a,b,s):",start)]
i=s.index("            if repeat==2:\n                options=masks[19]*ok",start)
j=s.index("                    for i in range(8,101,2):",i)
j=s.index("\n",s.index("                        masks[i]&=",j))
body=head+"""    def split_control(s,masks,b,ok):
        ids=np.arange(len(b))
        U=a=b.copy()
        for repeat in (2,):
"""+s[i:j]+"""
        return masks,ids,b,ok
    return split_control
"""
env={"np":np}
exec(body,env)
rng=np.random.default_rng(20261215)
rows=branches=0
full=(1<<64)-1
for n,h in ((7,18),(9,14),(11,11)):
    control=env["_checkerboard_screen"](n,h)
    for phase in (0,1):
        cells=[(x,y) for y in range(h) for x in range(n) if (x+y)%2==phase]
        index={(x,y):j for j,(x,y) in enumerate((x,y) for y in range(h) for x in range(n) if (x+y)%2!=phase)}
        k=512
        valid=rng.integers(0,2,k,dtype=np.uint8).astype(bool)
        domain=rng.integers(0,1<<len(cells),k,dtype=np.uint64)
        domain[:8]=0
        domain[8]=(1<<len(cells))-1
        valid[8]=True
        other=rng.integers(0,1<<len(index),k,dtype=np.uint64)
        original=[None]*7+[rng.integers(0,2**64,k,dtype=np.uint64) for _ in range(7,101)]
        original[19]=domain
        masks,ids,y,passed=control(phase,original.copy(),other,valid.copy())
        direct=[]
        for row in range(k):
            if not valid[row]:continue
            for bit,(x0,y0) in enumerate(cells):
                if not int(domain[row])>>bit&1:continue
                near=0
                for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                    p=(x0+dx,y0+dy)
                    if p in index:near|=1<<index[p]
                pair=near&int(other[row])
                direct.append((row,1<<bit,pair))
        assert passed.all() and np.array_equal(y,other[ids])
        assert sorted(zip(ids.tolist(),masks[19].tolist()))==[(r,x) for r,x,_ in direct]
        p=np.lexsort((masks[19],ids))
        want=np.array([r for r,_,_ in direct])
        fixed=np.array([x for _,x,_ in direct],np.uint64)
        neighbor=np.array([m for _,_,m in direct],np.uint64)
        allow=np.array([full^m if m.bit_count()==2 else full for _,_,m in direct],np.uint64)
        for pos in range(7,101):
            if pos==19:continue
            permitted=~fixed if pos%2 else neighbor if pos in (18,20) else allow
            assert np.array_equal(masks[pos][p],original[pos][want]&permitted)
        rows+=k
        branches+=len(direct)
print(rows,"synthetic layouts,",branches,"branches checked including every restricted index")
# A batch beyond the option cap must continue unsplit.
k=2049
x=np.full(k,2**32-1,np.uint64)
a=[None]*7+[x]*94
masks,ids,y,passed=control(phase,a.copy(),x,np.ones(k,bool))
assert np.array_equal(ids,np.arange(k)) and np.array_equal(y,x)
assert passed.all() and all(np.array_equal(v,x) for v in masks[7:])
print(32*k,"options exceeded the split threshold. All",k,"layouts retained.")
