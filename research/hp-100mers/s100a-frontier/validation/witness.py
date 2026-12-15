"""Check the S100a program inputs and the published walk against the problem file."""
import json,re,runpy,sys
from pathlib import Path
if not __debug__:
    raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
sequence,=re.findall(r'S100a\s*=\s*([HP]+)',json.loads(Path(sys.argv[1]).read_text())['statement'])
steps,=re.findall('^S100a witness ([UDLR]{99}) contacts 48$',(v.parents[1]/'s100a-optimized/validation/bound49.txt').read_text().splitlines()[0])
for name in ('candidate/run.py','width7/search.py','square/run.py'):
    m=runpy.run_path(str(v.parent/name))
    assert sequence==m['S100A'] and steps==m['WALK48']
p=[(0,0)]
for x in steps:
    a,b=p[-1]
    p.append((a+(x=='R')-(x=='L'),b+(x=='U')-(x=='D')))
assert len(set(p))==len(sequence)==len(p)==100
h={x for x,s in zip(p,sequence) if s=='H'}
edges=sum(((a+1,b) in h)+((a,b+1) in h) for a,b in h)
bonds=sum(s==t=='H' for s,t in zip(sequence,sequence[1:]))
assert (len(h),edges,bonds)==(55,87,39)
print('All three files agree with the upstream S100a sequence and printed witness.')
print(len(set(p)),'distinct sites,',len(h),'H,',edges,'adjacent HH pairs,',bonds,'bonded,',edges-bonds,'contacts')
