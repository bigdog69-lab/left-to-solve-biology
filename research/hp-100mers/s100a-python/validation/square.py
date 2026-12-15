from pathlib import Path
import numpy as np, runpy, resource, time
program=runpy.run_path(str(Path(__file__).resolve().parent.parent/'candidate/run.py'))
count=0
start=time.monotonic()
phase=[]
for i,z in enumerate(program['square_boards'](8192)):
    assert z.dtype == np.uint16 and z.shape[0] == 18 and 0 < z.shape[1] <= 8192
    count += z.shape[1]
    if i%1000 == 0:
        assert not z[11:].any()
        h=z[:11]
        e=np.array([0x5555,0xaaaa]*6,dtype=np.uint16)[:11,None]
        ct=lambda v:np.bitwise_count(v).sum(0)
        assert (ct(h)==55).all()
        assert (ct(h & (h<<1))+ct(h[1:] & h[:-1])==88).all()
        diff=ct(h & e)
        assert ((diff==28)|(diff==27)).all()
        phase.append(int(np.sum(diff==28)))
        a,b,c,d=h<<1,h>>1,np.roll(h,1,axis=0),np.roll(h,-1,axis=0)
        c[0]=d[-1]=0
        x=~h&((a&b)|(c&d)|((a|b)&(c|d)))
        it=a&b&c&d&h
        assert (ct(x&e)>=np.where(diff==28,4,5)).all()
        assert (ct(x&~e)>=np.where(diff==28,5,4)).all()
        assert (ct(it&e)<=np.where(diff==28,13,14)).all()
        assert (ct(it&~e)<=np.where(diff==28,14,13)).all()
        if i%10000==0:print(count,time.monotonic()-start,time.process_time(),flush=True)
assert count==752646079
assert sum(phase)>0 and min(phase)<1000
print('checked',count,len(phase),sum(phase),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,time.monotonic()-start,time.process_time())
