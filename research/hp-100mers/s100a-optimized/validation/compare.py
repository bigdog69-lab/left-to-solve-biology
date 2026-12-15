"""Compare all narrow-group counts of the budget-21 replay with the census."""
import ast
from pathlib import Path
if not __debug__:
    raise RuntimeError("Keep assertions enabled")
v=Path(__file__).resolve().parent
for name in ('bound49.txt','combined.txt'):
    print(name)
    out=(v/name).read_text().strip().splitlines()
    assert out[-1]=='{"interval": ["48", "49"]}'
    cuts=[line.split() for line in out if line.startswith('cut ')]
    rows=(v.parents[1]/'s100a-python/validation/census21.txt').read_text().strip().splitlines()
    assert len(cuts)==len(rows)-1==206 and rows[-1].startswith('complete 206 ')
    p=0
    for i,(cut,row) in enumerate(zip(cuts,rows)):
        assert cut[1:4]==row.split()[:3]
        p+=ast.literal_eval(row[row.index('['):row.index(']')+1])[2]
        assert p==int(cut[7])==int(row.split()[-2]),i
    assert p==3723144419
    print('All',len(cuts),'groups agree with the 21-budget census.',p,'pre-score pairs.')
    print(*out[-4:],sep='\n')
