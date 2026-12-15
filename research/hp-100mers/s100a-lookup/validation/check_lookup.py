"""Compare the Q19 packer and role propagation with the earlier half-scoring algorithm."""
import hashlib,sys
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError('Keep assertions enabled')
root=Path(__file__).resolve().parents[2]
a,b=map(Path,sys.argv[1:]) if len(sys.argv)>1 else (root/'s100a-q19/candidate/run.py',Path(__file__).resolve().parents[1]/'candidate/run.py')
def section(s,start,end):
    i=s.index(start)
    return s[i:s.index(end,i)]

def run(p):
    code=p.read_text()
    if p==a:
        # Keep the new necessary conditions fixed. Change only the way
        # masks are gathered and the role and path checks implemented.
        ref=b.read_text()
        path='        sweep(19,7,-1)\n        sweep(19,100,1)\n'
        assert code.count(path)==1
        code=code.replace(path,section(ref,'        # The 20 target positions','        sweep(100,7,-1)'))
        i=code.index('def score(h,lo,up')
        j=ref.index('def score(h,lo,up')
        code=ref[:j]+code[i:]
        code=code.replace(section(code,'    # local color zero','    if len(ss):\n        def pack'),section(ref,'    # local color zero','    if len(ss):\n        indexes='))
        print('Reference scorer with revised endpoint and distance tests')
    else:
        print('Candidate scorer')
    print('SHA256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
    marker='        o=np.full(len(ss),100,np.int8)'
    assert code.count(marker)==1
    code=code.replace(marker,'        observe(at,fx,live,masks,outside,oc,ec)\n'+marker)
    obs=[]
    def observe(at,fx,live,masks,outside,oc,ec):
        h=hashlib.sha256()
        for a in (at,fx,live,*masks[7:],*outside[7:],oc,ec):
            h.update(np.asarray(a).tobytes())
        obs.append((len(at),live.sum(),h.digest()))
    g=dict(__name__='validate',observe=observe)
    exec(compile(code,str(p),'exec'),g)
    return g['score'],obs
old,x=run(a)
new,y=run(b)
rng=np.random.default_rng(120005)
total=accepted=0
for height in range(1,11):
    for odd in (True,False):
        for shared in (True,False):
            for active in (True,False):
                n=1024
                h=np.zeros((10,n),np.uint16)
                h[:height]=rng.integers(0,1024,(height,n),np.uint16)
                lower,upper,q,i=rng.integers(0,1024,(4,n),np.uint16)
                cost=rng.integers(0,7,(4,n),np.int8)
                hot=None if active else rng.choice([False,True],n)
                args=h,lower&upper,lower|upper,q,i,cost,True,odd,shared,hot
                ok,ca=old(*args)
                keep,cb=new(*args)
                assert np.array_equal(keep,ok) and np.array_equal(ca,cb), (height,odd,shared,active)
                assert x==y, (height,odd,shared,active)
                total+=n
                accepted+=ok.sum()
print('Equal decisions and score vectors',total,'accepted',accepted)
print('Equal branch sites, eligibility, domains, exterior flags and costs',sum(z[0] for z in x),'live',sum(z[1] for z in x))
