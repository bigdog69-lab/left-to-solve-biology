"""Check differing survivors of the old and current walk tests by exact placement."""
from pathlib import Path
import sys,runpy,hashlib,numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
prev=v.parents[1]/'s100a-frontier'
rebuild=runpy.run_path(str(prev/'validation/regression.py'))
old=runpy.run_path(str(prev/'candidate/run.py'))
new=runpy.run_path(str(v.parent/'candidate/run.py'))
hashes=[x.split()[-1] for x in (prev/'validation/regression.txt').read_text().splitlines() if x.startswith('Rows ')]
assert len(hashes)==2 and len(sys.argv) in (1,3)
for i,case in enumerate(('square','narrow')):
    h=np.load(sys.argv[i+1]) if len(sys.argv)==3 else rebuild[case]()
    digest=hashlib.sha256(h.tobytes()).hexdigest()
    assert digest==hashes[i]
    print(case,h.shape,digest,flush=True)
    result=[]
    for name,method in (('old general',old['late']),('old packed',old['word_late']),('current packed',new['word_late'])):
        idx=np.concatenate([j+method(h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
        assert len(idx)==len(np.unique(idx))
        result.append(idx)
        print(name,len(idx),flush=True)
    ix=np.union1d(result[0],result[1])
    missing=np.setdiff1d(ix,result[2])
    added=np.setdiff1d(result[2],ix)
    for k in np.union1d(missing,added):
        assert old['place'](h[:,k].tolist()) is None
    print('Direct placement rejected',len(missing),'new exclusions and',len(added),'additional survivors',flush=True)
    # The general refinement remains the last screen of the complete program.
    ids=new['late'](h[:,result[2]],refine=True)
    assert all(new['place'](h[:,k].tolist()) is None for k in result[2][ids])
    print('Current survivors of last refinement',len(ids),'successful placements 0')
