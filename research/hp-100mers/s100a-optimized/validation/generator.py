"""Regenerate the reference sample in memory and compare the updated square generator."""
from pathlib import Path
import numpy as np
import runpy,resource,time
if not __debug__:raise RuntimeError('Keep assertions enabled')
d=Path(__file__).resolve().parents[1]
old=runpy.run_path(str(d.parent/'s100a-python/candidate/run.py'))
new=runpy.run_path(str(d/'candidate/run.py'))
parts=[]
number=0
for j,a in enumerate(old['square_boards'](8192)):
    if j%500==0:parts.append(a[:11].copy())
    number+=a.shape[1]
assert number==752646079
orig=np.concatenate(parts,axis=1)
del parts
t=time.process_time()
k=c=0
for j,a in enumerate(new['square_boards'](8192)):
    if j%500==0:
        assert np.array_equal(a[:11],orig[:,k:k+a.shape[1]])
        k+=a.shape[1]
    c+=a.shape[1]
    if j%10000==0:print(c,time.process_time()-t,resource.getrusage(0).ru_maxrss)
assert k==orig.shape[1]==1561835 and c==number
print('total',k,c,time.process_time()-t)
