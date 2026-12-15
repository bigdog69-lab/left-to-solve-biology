"""Check the same cut logic with the smaller perimeter budget of 21."""
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
m=runpy.run_path(str(v.parent/'candidate/bound49.py'))
m['check_walk']()
runpy.run_path(str(v/'check_seams.py'))['controls'](m['SeamStore'],21)
runpy.run_path(str(v/'check_join.py'))['run'](m,budget=21)
print('Budget 21 controls passed')
