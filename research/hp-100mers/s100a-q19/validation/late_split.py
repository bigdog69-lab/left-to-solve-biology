"""Disable only the Q19 split on assembled layouts. Rebuild two fixed samples by default."""
import hashlib
import runpy
import sys
from pathlib import Path
import numpy as np

if not __debug__: raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
frontier=v.parents[1]/'s100a-frontier/validation'
rebuild=runpy.run_path(str(frontier/'regression.py'))
hashes=[x.split()[-1] for x in (frontier/'regression.txt').read_text().splitlines() if x.startswith('Rows ')]
assert len(hashes)==2 and len(sys.argv) in (1,3)
script=v.parent/'candidate/run.py'
code=script.read_text()
print('SHA256',hashlib.sha256(code.encode()).hexdigest())
gate='if repeat==2:'
assert code.count(gate)==1
control=dict(__name__='no_split')
exec(compile(code.replace(gate,'if False:'),'no_split','exec'),control)
new=runpy.run_path(str(script))
for i,case in enumerate(('square','narrow')):
    h=np.load(sys.argv[i+1]) if len(sys.argv)==3 else rebuild[case]()
    digest=hashlib.sha256(h.tobytes()).hexdigest()
    assert digest==hashes[i]
    print(case,h.shape,digest,flush=True)
    refined=[]
    for name,m in (('disabled',control),('enabled',new)):
        ix=np.concatenate([j+m['word_late'](h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
        assert len(ix)==len(np.unique(ix))
        finish=ix[m['late'](h[:,ix],refine=True)] if len(ix) else ix
        print(name,'packed survivors',len(ix),'after general refinement',len(finish),flush=True)
        refined.append(np.sort(finish))
    assert np.array_equal(*refined)
    assert all(new['place'](h[:,k].tolist()) is None for k in refined[0])
    print('Identical indices after refinement. No successful placements.')
