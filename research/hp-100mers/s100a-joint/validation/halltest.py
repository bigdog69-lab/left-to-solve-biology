"""Compare the actual two-label calculation with exact small matchings."""
from itertools import product
from hashlib import sha256
from pathlib import Path
from textwrap import dedent
import numpy as np
import runpy
if not __debug__:raise RuntimeError("Keep assertions enabled")
path=Path(__file__).resolve().parents[1]/'candidate/run.py'
s=path.read_text()
print('SHA256',sha256(s.encode()).hexdigest())
body=s[s.index('        def deficiency(cells):'):s.index('        ec=_ct(B&~qe1)')]
assert 'oc=np.maximum' in body
program=compile(dedent(body),str(path),'exec')
lib=runpy.run_path(str(path))
def optimum(u,v,w):
    # Explicitly assign each label to no site or to one free site.
    def search(i,taken):
        if i==3:return taken.bit_count()
        free=(u,v,w)[i]&~taken
        ans=search(i+1,taken)
        while free:
            ans=max(ans,search(i+1,taken|(free&-free)))
            free&=free-1
        return ans
    return search(0,0)
total=0
for k in range(7):
    full=(1<<k)-1
    n=1<<(3*k)
    code=np.arange(n,dtype=np.uint64)
    m={j:(code>>(k*(2-i)))&full for i,j in enumerate((25,55,87))}
    env=dict(np=np,_ct=lib['_ct'],A=np.full(n,full,np.uint64),fx=np.uint64(0),masks=m)
    exec(program,env)
    for i,(a,b,c) in enumerate(product(range(full+1),repeat=3)):
        assert env['oc'][i]==k-optimum(a,b,c)
        assert env['due'][i]==k-optimum(a,0,c)
    total+=n
    print('Sites',k,'domains',n,flush=True)
assert total==299593
print('Verified both deficiencies for',total,'domain triples.')
