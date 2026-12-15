"""Audit the disjoint upper-population replays. Width-seven work overlaps and is excluded here."""
from pathlib import Path
import hashlib,ast
assert __debug__
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
digest=hashlib.sha256(src.read_bytes()).hexdigest()
base=v.parents[1]/'s100a-python/validation/census22.txt'
sizes={}
for line in base.read_text().splitlines()[:-1]:
    k=tuple(map(int,line.split()[:3]))
    assert k not in sizes
    sizes[k]=ast.literal_eval(line[line.index('['):line.index(']')+1])[2]
assert len(sizes)==245 and sum(sizes.values())==145036294074
seen=set()
totals=[0]*4
for name,first,last in (('tail',45,54),('middle',42,44),('group41',41,41),('group40',40,40)):
    lines=(v/(name+'.txt')).read_text().splitlines()
    assert lines[1]=='SHA256 '+digest
    assert lines[-1].startswith('Wall ') and lines[-4].startswith('narrow done ')
    assert lines[-5].startswith('narrow after branching ')
    assert lines[-3]==f'Complete for upper populations {first} through {last} only. No global interval.'
    keys=set()
    for line in lines:
        if not line.startswith('cut '):continue
        fields=line.split()
        key=tuple(map(int,fields[1:4]))
        assert key not in seen and int(fields[4])==sizes[key]
        keys.add(key)
        seen.add(key)
    assert keys=={k for k in sizes if first<=k[0]<=last}
    pairs=sum(sizes[k] for k in keys)
    assert lines[-2].startswith(f'Groups {len(keys)} raw pairs {pairs} packed passes ')
    counts=[*map(int,lines[-4].split()[2:5]),int(lines[-5].split()[3])]
    totals=[x+y for x,y in zip(totals,counts)]
    print('Upper population',first,'through',last,'groups',len(keys),'raw pairs',pairs)
assert seen=={k for k in sizes if k[0]>=40}
print('Narrow groups covered',len(seen),'of',len(sizes))
print('Raw pair count',sum(sizes[k] for k in seen),'of',sum(sizes.values()))
print('Assembled, preliminary, late, placement',*totals)
print('Upper populations 28 through 39 left by these runs. No global interval.')
