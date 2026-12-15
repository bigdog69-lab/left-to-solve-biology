"""Check the printed witness independently against the upstream problem file."""
from pathlib import Path
import json
import re
import runpy
import sys

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v = Path(__file__).resolve().parent
statement = json.loads(Path(sys.argv[1]).read_text())['statement']
sequence, = re.findall(r'S100b\s*=\s*([HP]+)', statement)
program = runpy.run_path(str(v.parent/'candidate'/'run.py'))
assert sequence == program['S100B'] and len(sequence) == 100
line = (v/'output.txt').read_text().splitlines()[0]
moves, = re.findall('^S100b witness ([UDLR]{99}) contacts 50$', line)
assert moves == program['WALK50']
points = [(0, 0)]
for move in moves:
    x,y = points[-1]
    points.append((x+(move=='R')-(move=='L'), y+(move=='U')-(move=='D')))
assert len(set(points)) == len(points) == 100
marked = {p for p,s in zip(points,sequence) if s=='H'}
edges = sum(((x+1,y) in marked)+((x,y+1) in marked) for x,y in marked)
bonds = sum(a==b=='H' for a,b in zip(sequence,sequence[1:]))
assert edges - bonds == 50
print('Upstream S100b matches,', len(set(points)), 'distinct sites,', len(marked), 'H sites')
print('Adjacent H pairs', edges, 'consecutive H pairs', bonds, 'contacts', edges-bonds)
