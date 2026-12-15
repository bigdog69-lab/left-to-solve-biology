"""Independent controls for combined search. Run from any directory in this checkout."""
from pathlib import Path
import runpy,sys,hashlib
import numpy as np
if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
root=v.parents[1]
src=v.parent/'candidate/run.py'
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
corpus=root/'tests/walk.txt.gz'
m=runpy.run_path(str(src))
def control(name):
    p=root/('s100a-optimized' if name=='join' else 's100a-python')/'validation'/('check_'+name+'.py')
    return runpy.run_path(str(p),init_globals={'module':m})
m['check_walk']()
control('place')
control('score')['main'](m['score'])
control('packed')['main'](m)
d=control('domains')
d['check'](m,d['positives'](corpus))
runpy.run_path(str(root/'s100a-optimized/validation/check_branch.py'))['check'](src,corpus)
runpy.run_path(str(root/'s100a-frontier/validation/check_word.py'))['check'](m,root)
control('seams')['controls'](m['SeamStore'])
control('join')['run'](m)
print('All integrated controls passed')
