"""Audit saved job results, including the split groups and the preceding searches."""
from pathlib import Path
import runpy
from collections import defaultdict
if not __debug__:raise RuntimeError('Enable assertions')
v=Path(__file__).resolve().parent
prior=runpy.run_path(str(v.parents[1]/'s100a-halves/validation/audit.py'))
mod=runpy.run_path(str(v/'upper32.py'))
expected=mod['expected']
assert prior['expected']==expected
dims={tuple(map(int,z.split()[:3])):tuple(map(int,z.split()[3:5])) for z in mod['ref'].read_text().splitlines()[:-1]}
pieces=defaultdict(dict)
counts=[0]*4
cpu=0.0
for job,work in enumerate(mod['jobs']()):
    file='remainder.txt' if job==6 else f'upper32-{job}.txt'
    data=(v/file).read_text().splitlines()
    assert data[1]=='SHA256 '+mod['sha']
    assert data[-4].startswith('narrow after branching ') and data[-3].startswith('narrow done ')
    assert data[-1].startswith('Wall ') and 'CPU'==data[-1].split()[2]
    cpu+=float(data[-1].split()[3])
    finish=data[-2].split()
    assert finish[:4]==['Complete',str(job),'raw','pairs'] and finish[5:7]==['packed','passes']
    starts=[l for l in data if l.startswith('Group ')]
    done=[l for l in data if l.startswith('cut ')]
    assert len(starts)==len(done)==len(work)
    total=0
    for (key,i,step),s,d in zip(work,starts,done,strict=True):
        u,b=dims[key]
        n=len(range(i,b,step))
        tag=' '.join(map(str,key))
        assert s==f'Group {tag} upper {u} lower {b} start {i} step {step} count {n}'
        assert d.startswith('cut '+tag+' ')
        number=int(d.split()[4])
        assert i not in pieces[key] and 0<=i<step
        pieces[key][i]=step,n,number
        total+=number
    assert total==int(finish[4])
    measure=[*map(int,data[-3].split()[2:5]),int(data[-4].split()[3])]
    assert int(finish[7])>=measure[0]>=measure[1]>=measure[2]>=0
    print('Job',job,'raw pairs',total,data[-1])
    counts=[x+y for x,y in zip(counts,measure,strict=True)]
for key,part in sorted(pieces.items()):
    # Every physical lower row belongs to exactly one residue class.
    dimension=dims[key][1]
    assigned=bytearray(dimension)
    for start,(step,n,_) in part.items():
        assert not any(assigned[start::step])
        assigned[start::step]=bytes([1])*n
    assert all(assigned)
    step=len(part)
    assert sum(z[1] for z in part.values())==dims[key][1]
    qty=sum(z[2] for z in part.values())
    assert qty==expected[key]
    print('Verified',*key,'pieces',step,'pairs',qty)
assert set(pieces)=={k for k in expected if k[0]==32}
assert prior['allkeys'].isdisjoint(pieces)
allkeys=prior['allkeys']|set(pieces)
assert allkeys=={k for k in expected if k[0]>=32}
print('Upper population 32 groups',len(pieces),'pairs',sum(expected[k] for k in pieces))
print('Assembled, preliminary, packed survivors, placement',*counts)
print('Aggregate CPU seconds',round(cpu,3))
print('Combined full narrow groups',len(allkeys),'of',len(expected))
print('Combined raw pairs',sum(expected[k] for k in allkeys),'of',sum(expected.values()))
print('Outstanding upper H populations 28 through 31, without credit for width-specific work.')
print('No global interval.')
