"""Compare every completed square-screen batch and test changed decisions by exact placement."""
from pathlib import Path
import hashlib, os, resource, runpy, sys, time
import numpy as np
assert __debug__ and (len(sys.argv)==1 or len(os.sched_getaffinity(0))==1)
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
old=v.parents[1]/'s100a-halves/candidate/run.py'
new=v.parent/'candidate/run.py'
cases=4

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run(job):
    assert 0<=job<cases
    print('Previous SHA256',digest(old))
    print('Revised SHA256',digest(new),flush=True)
    w,t=(p.read_text() for p in (old,new))
    assert w[w.index('def _make_square_boards'):w.index('def _build_seams')]==t[t.index('def _make_square_boards'):t.index('def _build_seams')]
    a,b=(runpy.run_path(str(p)) for p in (old,new))
    blocks=queued=seen=0
    pending=[]
    totals=np.zeros(5,np.int64)
    changes={label:hashlib.sha256() for label in ('removed','added')}
    def finish():
        nonlocal queued,blocks
        if blocks%cases==job:
            z=np.ascontiguousarray(np.concatenate(pending,axis=1))
            assert z.shape==(18,queued)
            x=a['word_late'](z)
            y=b['word_late'](z)
            rm=np.setdiff1d(x,y)
            add=np.setdiff1d(y,x)
            for label,ids in [('removed',rm),('added',add)]:
                for k in ids:
                    rows=z[:,k].tolist()
                    assert a['place'](rows) is None
                    changes[label].update(np.asarray([seen-queued+int(k)],dtype='<u8').tobytes())
                    changes[label].update(np.asarray(rows,dtype='<u2').tobytes())
            totals[:]+=(queued,len(x),len(y),len(rm),len(add))
            if blocks//cases%40==0:
                print('Batch',blocks,'totals',*totals,'CPU',round(time.process_time(),2),flush=True)
        pending.clear()
        queued=0
        blocks+=1
    for h in b['square_boards'](32768):
        count=h.shape[1]
        if blocks%cases==job and count:pending.append(h)
        queued+=count
        seen+=count
        if queued>=262144:finish()
    if queued:finish()
    assert seen==209637697
    for j,(label,d) in enumerate(changes.items()):
        print('Direct rejection',label,totals[3+j],'SHA256',d.hexdigest())
    print('Complete',job,'of',cases,'batches',blocks,'totals',*totals,'CPU',round(time.process_time(),3))

def audit():
    total=np.zeros(5,np.int64)
    sizes=set()
    for i in range(cases):
        rows=(v/f'square-diff-{i}.txt').read_text().splitlines()
        assert rows[:2]==['Previous SHA256 '+digest(old),'Revised SHA256 '+digest(new)]
        last=rows[-1].split()
        assert last[:5]==['Complete',str(i),'of',str(cases),'batches']
        sizes.add(int(last[5]))
        measured=np.array(last[7:12],np.int64)
        assert measured[1]-measured[2]==measured[3]-measured[4]
        for j,label in enumerate(('removed','added')):
            status=rows[-3+j].split()
            assert status[:5]==['Direct','rejection',label,str(measured[3+j]),'SHA256']
            assert len(bytes.fromhex(status[5]))==32
        total+=measured
    assert len(sizes)==1
    assert total[0]==209637697
    for k,p in enumerate((old,new),1):
        rows=(p.parents[1]/'validation/runner-progress.txt').read_text().splitlines()
        assert (p.parents[1]/'validation/runner.txt').read_text().splitlines()[1]=='run.py SHA256 '+digest(p)
        summary=next(row.split() for row in rows if row.startswith('square done '))
        assert int(summary[2])==total[0] and int(summary[4])==total[k]
    print('Compared',total[0],'layouts in',sizes.pop(),'batches')
    print('Packed survivors previous',total[1],'revision',total[2])
    print('Removed',total[3],'added',total[4],'direct placement successes 0')

if __name__=='__main__':
    if len(sys.argv)==1:audit()
    else:run(int(sys.argv[1]))
