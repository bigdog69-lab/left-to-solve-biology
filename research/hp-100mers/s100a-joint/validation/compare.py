"""Compare fixed square and narrow samples, checking new exclusions by exact placement."""
from pathlib import Path
import sys,runpy,time,hashlib,numpy as np

if not __debug__: raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
if len(sys.argv)==5:
    src=Path(sys.argv[1])
    root=Path(sys.argv[2])
elif len(sys.argv)==1:
    src=v.parent/'candidate/run.py'
    root=v.parents[1]
else:
    raise ValueError('Use no arguments to rebuild, or pass source, checkout, square and narrow sample files.')
prev=root/'s100a-frontier/validation'
rebuild=runpy.run_path(str(prev/'regression.py'))
hashes=[x.split()[-1] for x in (prev/'regression.txt').read_text().splitlines() if x.startswith('Rows ')]
assert len(hashes)==2
old=root/'s100a-halves/candidate/run.py'
for name,f in (('Previous',old),('Revised',src)):
    print(name,'SHA256',hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
orig=runpy.run_path(str(old));new=runpy.run_path(str(src))
runpy.run_path(str(root/'s100a-frontier/validation/check_word.py'))['check'](new,root)
for i,case in enumerate(('square','narrow')):
    h=np.load(sys.argv[i+3]) if len(sys.argv)==5 else rebuild[case]()
    digest=hashlib.sha256(h.tobytes()).hexdigest()
    assert digest==hashes[i]
    print(case,h.shape,digest,flush=True)
    out=[]
    for name,m in (('Previous',orig),('Revised',new)):
        method=m['word_late']
        idx=np.concatenate([j+method(h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
        assert len(idx)==len(np.unique(idx))
        out.append(idx)
        print(name,'packed survivors',len(idx),flush=True)
    removed=np.setdiff1d(out[0],out[1]);added=np.setdiff1d(out[1],out[0])
    for k in np.union1d(removed,added):
        assert orig['place'](h[:,k].tolist()) is None
    print('Direct placement rejected',len(removed),'new exclusions and',len(added),'additional survivors',flush=True)
    ids=new['late'](h[:,out[1]],refine=True)
    assert all(new['place'](h[:,k].tolist()) is None for k in out[1][ids])
    print('Surviving final refinement',len(ids),'successful placements 0')
