"""Compare every completed stage with the first sub-600 second Python search."""
from pathlib import Path
import re
if not __debug__:
    raise RuntimeError("Keep assertions enabled")
v = Path(__file__).resolve().parent
def stages(f):
    out = f.read_text().strip().splitlines()
    assert out[-1]=='{"interval": ["50", "50"]}'
    return [line.split(" cpu ")[0] for line in out if line.startswith(("S100b ", "Witness ", "square done ", "cut ", "perimeter totals ", "narrow done ", "{"))]
base = stages(v.parents[1]/'s100b-optimized/validation/output.txt')
new = stages(v/'output.txt')
assert new==base
assert sum(line.startswith('cut ') for line in new)==116
print('All 116 completed narrow groups and stage totals agree with s100b-optimized.')
for line in new:
    if not line.startswith('cut '):
        print(line)
