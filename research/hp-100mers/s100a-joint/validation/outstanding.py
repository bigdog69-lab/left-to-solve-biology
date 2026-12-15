"""Describe the remaining census. No time estimates or additional group credits."""
import contextlib,io,runpy
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    done=runpy.run_path(str(v/'audit.py'))
expected=done['expected']
remaining=sorted(((qty,k) for k,qty in expected.items() if k not in done['allkeys']),reverse=True)
total=sum(n for n,k in remaining)
assert total+sum(expected[k] for k in done['allkeys'])==sum(expected.values())
print('Remaining',len(remaining),'raw pairs',total)
for a in sorted(set(k[0] for _,k in remaining)):
    rows=[qty for qty,k in remaining if k[0]==a]
    print('Upper',a,'groups',len(rows),'raw pairs',sum(rows))
for size in (8,16):
    number=sum(n for n,k in remaining[:size])
    print('Largest',size,'raw pairs',number,'percent of remaining',round(100*number/total,2))
for qty,k in remaining: print('Group',*k,'raw pairs',qty)
