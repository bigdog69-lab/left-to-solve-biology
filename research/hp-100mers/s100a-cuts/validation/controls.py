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
p=runpy.run_path(str(v/'partial.py'))
print("Partial replay SHA256",hashlib.sha256((v/'partial.py').read_bytes()).hexdigest())
control('score')['main'](p['score'])
for k,l in (('def _make_late','def _make_square_boards'),('def _build_seams','def n(')):
    def portion(path):
        a=path.read_text()
        return a[a.index(k):a.index(l)]
    assert portion(src)==portion(v/'partial.py')
def screen(text):
    return text[text.index('def _checkerboard_screen'):text.index('def check_boards')]
assert screen(src.read_text())==screen((v/'partial.py').read_text())
print('Same packed propagation, late, placement and half-generation functions')
control('seams')['controls'](m['SeamStore'])
control('join')['run'](m)
print('All integrated controls passed')
