"""Check the same cut logic with the smaller perimeter budget of 21."""
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
m=runpy.run_path(str(v.parent/'candidate/bound49.py'))
m['check_walk']()
base=v.parents[1]/'s100a-python/validation'
corpus=v.parents[1]/'tests/walk.txt.gz'
def control(name):
    return runpy.run_path(str(base/('check_'+name+'.py')),init_globals={'module':m})
control('place')
control('score')['main'](m['score'])
control('packed')['main'](m)
d=control('domains')
d['check'](m,d['positives'](corpus))
control('trace')['check'](v.parent/'candidate/bound49.py',corpus)
runpy.run_path(str(base/'check_seams.py'))['controls'](m['SeamStore'],21)
runpy.run_path(str(v/'check_join.py'))['run'](m,budget=21)
print('Budget 21 controls passed')
