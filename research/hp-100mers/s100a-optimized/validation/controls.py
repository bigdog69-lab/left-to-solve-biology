"""Component and integrated controls for the S100a single-file development search."""
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
corpus=v.parents[1]/'tests/walk.txt.gz'
m=runpy.run_path(str(src))
def control(name):
    return runpy.run_path(str((v if name=='join' else v.parents[1]/'s100a-python/validation')/('check_'+name+'.py')),init_globals={'module':m})
m['check_walk']()
control('place')
control('score')['main'](m['score'])
control('packed')['main'](m)
print('Small square cores, markings and classes',control('square')['square_controls']())
d=control('domains')
d['check'](m,d['positives'](corpus))
runpy.run_path(str(v/'check_branch.py'))['check'](src,corpus)
control('seams')['controls'](m['SeamStore'])
control('join')['run'](m)
print('All integrated controls passed')
