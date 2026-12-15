"""Check one of the nine sets of groups offline, or audit all nine logs."""
from pathlib import Path
import hashlib,runpy,time,sys,ast,resource
import numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
base=Path(__file__).resolve().parent
src=base/'search.py'
sha=hashlib.sha256(src.read_bytes()).hexdigest()
lines=(base/'census.txt').read_text().splitlines()[:-1]
sizes={}
for line in lines:
    key=tuple(map(int,line.split()[:3]))
    assert key not in sizes
    sizes[key]=ast.literal_eval(line[line.index('['):line.index(']')+1])[2]
assert len(sizes)==195 and sum(sizes.values())==9542508073
loads=[0]*9
assignment={}
for key in sorted(sizes,key=lambda k:-sizes[k]):
    i=loads.index(min(loads))
    loads[i]+=sizes[key]
    assignment[key]=i
def search(i):
    assert 0<=i<9
    resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
    print('Width seven job',i,'SHA256',sha,flush=True)
    m=runpy.run_path(str(src))
    def generate():
        stats=np.zeros(12,np.int64)
        seen=set()
        for a,e,u,v in m['buckets']():
            k=(a,e,int(v[0,1]))
            assert k not in seen
            seen.add(k)
            if assignment[k]!=i:continue
            before=int(stats[3])
            yield from m['boards'](u,v,m['score'],m['families'],stats)
            count=int(stats[3])-before
            assert count==sizes[k]
            print('cut',*k,count,'cpu',round(time.process_time(),3),flush=True)
        assert seen==set(sizes) and stats[3]==stats[7]==loads[i] and stats[2]==stats[4]
    m['check_boards'](generate(),'narrow',None)
    print('Completed',i,'pairs',loads[i],'cpu',round(time.process_time(),3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
def audit():
    seen=set();cpu=0;totals=np.zeros(4,np.int64)
    for i in range(9):
        lines=(base/f'job{i}.txt').read_text().splitlines()
        assert lines[0]==f'Width seven job {i} SHA256 {sha}'
        assert lines[-1].startswith(f'Completed {i} pairs {loads[i]} cpu ')
        cpu+=float(lines[-1].split()[5])
        assert lines[-2].startswith('narrow done ') and lines[-3].startswith('narrow after branching ')
        totals[:3]+=list(map(int,lines[-2].split()[2:5]))
        totals[3]+=int(lines[-3].split()[3])
        for line in lines:
            if not line.startswith('cut '):continue
            k=tuple(map(int,line.split()[1:4]))
            assert k not in seen and assignment[k]==i and int(line.split()[4])==sizes[k]
            seen.add(k)
        print(lines[-1])
    assert seen==set(sizes)
    print('Connected width seven only. All',len(seen),'groups,',sum(loads),'raw pairs.')
    print('Assembled, preliminary, late, placement',*totals)
    print('Aggregate CPU seconds',round(cpu,3))
if sys.argv[1]=='audit':audit()
else:search(int(sys.argv[1]))
