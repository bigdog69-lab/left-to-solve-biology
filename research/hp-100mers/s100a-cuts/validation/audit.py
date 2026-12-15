"""Check the work lists against the pre-filter counts for every group and replay."""
from pathlib import Path
import runpy,hashlib
if not __debug__:raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
d=runpy.run_path(str(v/'groups.py'))
expected=d['expected']
def audit(first,last):
    seen=set()
    total=[0]*4
    budget=0
    for j,keys in enumerate(d['jobs'](first,last)):
        if j==0:
            assert keys=={(38,19,9)}
            digest=hashlib.sha256((v.parent/'candidate/run.py').read_bytes()).hexdigest()
            qty=pairs=0
            for l in range(4):
                lines=(v/f'quarter{l}.txt').read_text().splitlines()
                assert lines[1]=='SHA256 '+digest
                n=len(range(l,1672366,4))
                assert lines[2]==f'Group 38 19 9 upper 193701 lower 1672366 start {l} step 4 count {n}'
                assert lines[-1].startswith('Wall ') and lines[-3].startswith('narrow done ')
                assert lines[-4].startswith('narrow after branching ')
                assert lines[-2].startswith(f'Complete quarter {l} raw pairs ')
                cnt=int(lines[-2].split()[5])
                qty+=n
                pairs+=cnt
                counts=[*map(int,lines[-3].split()[2:5]),int(lines[-4].split()[3])]
                total=[x+y for x,y in zip(total,counts)]
                budget+=float(lines[-1].split()[3])
                print('Job 0 piece',l,'lower halves',n,'raw pairs',cnt,lines[-1])
            assert qty==1672366 and pairs==expected[38,19,9]
            seen.update(keys)
            continue
        lines=(v/f'job{first}-{last}-{j}.txt').read_text().splitlines()
        assert lines[1]=='SHA256 '+d['sha']
        assert lines[-1].startswith('Wall ') and lines[-3].startswith('narrow done ')
        assert lines[-4].startswith('narrow after branching ')
        here=set()
        for line in lines:
            if not line.startswith('cut '):continue
            fields=line.split()
            key=tuple(map(int,fields[1:4]))
            assert key not in seen and int(fields[4])==expected[key]
            seen.add(key)
            here.add(key)
        assert keys==here
        pairs=sum(expected[k] for k in keys)
        assert lines[-2].startswith(f'Complete {first} {last} {j} raw pairs {pairs} packed passes ')
        counts=[*map(int,lines[-3].split()[2:5]),int(lines[-4].split()[3])]
        total=[x+y for x,y in zip(total,counts)]
        budget+=float(lines[-1].split()[3])
        print('Job',j,'groups',len(keys),'raw pairs',pairs,lines[-1])
    assert seen=={k for k in expected if first<=k[0]<=last}
    print('Upper H count',first,'through',last,'groups',len(seen),'pairs',sum(expected[k] for k in seen))
    print('Assembled, preliminary, late, placement',*total)
    print('Aggregate CPU seconds',round(budget,3))
    return seen
prev=v.parents[1]/'s100a-frontier/validation'
prior=runpy.run_path(str(prev/'audit.py'))
current=audit(38,39)
assert prior['sizes']==expected and prior['seen'].isdisjoint(current)
allkeys=current|prior['seen']
assert allkeys=={k for k in expected if k[0]>=38}
print('Combined full narrow groups',len(allkeys),'of',len(expected))
print('Combined raw pairs',sum(expected[k] for k in allkeys),'of',sum(expected.values()))
print('Outstanding upper H populations 28 through 37, without credit for width-specific work.')
print('No global interval.')
