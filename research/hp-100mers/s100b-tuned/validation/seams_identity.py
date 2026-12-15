"""From s100b-tuned: python3 -I validation/seams_identity.py <previous run.py> <new run.py>."""
from pathlib import Path
import numpy as np
import hashlib,sys,time,resource,gc
def evaluate(path):
    code=Path(path).read_text()
    code=code[code.index('def _build_seams'):].split('def expand(l)')[0]
    assert code.count('    idx,U=costs(V)')==1
    env=dict(np=np)
    def stamp(U):
        t=time.process_time()
        env['table_time']=t-start
        env['table_hash']=hashlib.sha256(U).hexdigest()
        env['hash_time']=time.process_time()-t
    env['stamp']=stamp
    exec(code.replace('    idx,U=costs(V)','    idx,U=costs(V)\n    stamp(U)'),env)
    start=time.process_time()
    st=env['SeamStore']()
    built=time.process_time()
    assert int(st.num.sum())==77585146
    digest=hashlib.sha256(st.num)
    for (a,e,n),parts in sorted(st.part.items()):
        digest.update(bytes([a,e,n]))
        for code,tail in parts:
            digest.update(len(code).to_bytes(4,'little'))
            digest.update(code)
            if tail is not None:digest.update(tail.tobytes())
    result=env['table_hash'],digest.hexdigest()
    print('table %.3f s build %.3f s peak %d KiB records %d' % (env['table_time'],built-start-env['hash_time'],resource.getrusage(0).ru_maxrss,int(st.num.sum())),flush=True)
    print(*result,flush=True)
    return result
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Keep assertions enabled')
    assert len(sys.argv)>=3
    base=evaluate(sys.argv[1])
    for path in sys.argv[2:]:
        gc.collect()
        assert evaluate(path)==base
    print('Same complete cost table and all stored half-layout records.')
