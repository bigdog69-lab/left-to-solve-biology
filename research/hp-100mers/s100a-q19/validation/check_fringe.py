from pathlib import Path
import runpy, sys, hashlib
import numpy as np
if not __debug__:raise RuntimeError("Enable assertions")
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"candidate/run.py"
text=path.read_text()
print("SHA256",hashlib.sha256(text.encode()).hexdigest())
score=runpy.run_path(str(path))["score"]
def sub(x,y):
    global text
    assert text.count(x)==1
    text=text.replace(x,y)
sub('    h=h[:rows]<<2\n','    frame=np.empty((rows+2,h.shape[1]),np.uint16)\n    np.left_shift(h[:rows],2,out=frame[:rows])\n    frame[rows:]=0\n    h=frame\n')
sub('    prep[-1]=free[-1]\n    fringe=~(rigid[-1]&select(e[-1],de<=0,do<=0))\n','')
sub('    ns[-1]|=fringe\n    pp=nf(prep)\n    pp[-1]=65535\n','')
sub('    R=b&~must&pp&(yh|ns)\n','    R=b&~must&nf(prep)&(yh|ns)\n')
sub('        v=nf(z)\n        v[-1]|=a[-1]\n        w=exit(prep&v)\n        w[-1]|=z[-1]|(a[-1]<<1)|(a[-1]>>1)\n        return w\n','        return exit(prep&nf(z))\n')
sub('    middle=np.vstack((free&~taken,fringe,np.full_like(fringe,65535)))\n    blank=np.zeros_like(fringe)\n','    middle=free&~taken\n')
sub('        z=np.vstack((enter(a),a[-1],blank))\n','        z=enter(a)\n')
sub('        v=nf(z)\n        w=exit(prep&v[:-2])\n        w[-1]|=v[-2]\n        return w\n','        return exit(prep&nf(z))\n')
sub("mask[:len(h),ss]", "mask[:rows,ss]")
sub("_edge|_packrow[:,len(h)-1,1023]","_edge|_packrow[:,rows-1,1023]")

env={"__name__":"explicit"}
exec(compile(text,path,"exec"),env)
reference=env["score"]
rng=np.random.default_rng(211971)
total=passing=assigned=0
for depth in range(1,11):
    for odd in (True,False):
        for shared in (True,False):
            n=1024
            h=np.zeros((10,n),np.uint16)
            h[:depth]=rng.integers(0,1024,(depth,n),np.uint16)
            a,b,x,i=rng.integers(0,1024,(4,n),np.uint16)
            limits=rng.integers(0,6,(4,n),np.int8)
            hot=rng.choice([False,True],size=n)
            args=(h,a&b,a|b,x,i,limits,True,odd,shared,hot)
            u,c=score(*args)
            j,d=reference(*args)
            assert np.array_equal(u,j) and np.array_equal(c,d),(depth,odd,shared)
            total+=n
            passing+=int(u.sum())
            assigned+=int((u&hot).sum())
print("Matching decisions and all charges",total,"permitted",passing,"permitted with Q19 search",assigned)
