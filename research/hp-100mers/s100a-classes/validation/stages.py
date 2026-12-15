"""Count admissions to packed propagation on the two fixed regression samples."""
from pathlib import Path
from collections import Counter
import runpy, hashlib, sys
import numpy as np

if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
root=v.parents[1]
rebuild=runpy.run_path(str(root/'s100a-frontier/validation/regression.py'))
hashes=[x.split()[-1] for x in (root/'s100a-frontier/validation/regression.txt').read_text().splitlines() if x.startswith('Rows ')]
def trace(src):
    raw=src.read_text()
    text=raw[raw.index('def _checkerboard_screen'):]
    def insert(point,line):
        nonlocal text
        assert text.count(point)==1
        text=text.replace(point,point+'\n'+line)
    insert('    def run(a,b,s):','        counts["inputs"]+=len(a)')
    insert('        ids=np.flatnonzero(ok)','        counts["initial"]+=len(ids)')
    insert('        # Continue with all surviving placements in both directions.',
           '        counts["sweep"]+=len(ids)')
    insert('            # Tight Q supports reserve both H neighbors when their degree is two.',
           '            if repeat==0:counts["pass"]+=int(np.count_nonzero(ok))')
    counts=Counter()
    m={'counts':counts,'__name__':'instrumented'}
    exec(raw[:raw.index('def _checkerboard_screen')]+text,m)
    return m,counts
a=root/'s100a-lookup/candidate/run.py'
b=v.parent/'candidate/run.py'
assert len(sys.argv) in (1,3)
for label,src in [('Previous',a),('Revised',b)]:
    print(label,'SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
for i,case in enumerate(('square','narrow')):
    h=np.load(sys.argv[i+1]) if len(sys.argv)>1 else rebuild[case]()
    sha=hashlib.sha256(h.tobytes()).hexdigest()
    assert sha==hashes[i]
    print(case,'sample',h.shape[1],sha)
    for label,src in [('Previous',a),('Revised',b)]:
        m,ct=trace(src)
        def survivors(mm):
            return np.concatenate([j+mm['word_late'](h[:,j:j+262144].copy()) for j in range(0,h.shape[1],262144)])
        idx=survivors(m)
        assert np.array_equal(idx,survivors(runpy.run_path(str(src))))
        assert h.shape[1]>=ct['inputs']>=ct['initial']>=ct['sweep']>=ct['pass']
        print(label,'packed inputs',ct['inputs'],'initial',ct['initial'],'sweep',ct['sweep'],'after first role checks',ct['pass'],'all survivors including fallback',len(idx))
        if src==a:
            start=ct['sweep']
            assert start==ct['initial']
        else:
            print('Sweep admissions reduced',start-ct['sweep'],'by',round(100*(start-ct['sweep'])/start,2),'percent')
            print('Excluded by five-endpoint check',ct['initial']-ct['sweep'])
