"""Small exhaustive checks for the endpoint, flank and omission rules."""
import numpy as np
from pathlib import Path
from hashlib import sha256
from itertools import product, combinations
import runpy

if not __debug__:raise RuntimeError("Enable assertions")
p=Path(__file__).resolve().parents[1]/'candidate/run.py'
m=runpy.run_path(str(p))
print('SHA256',sha256(p.read_bytes()).hexdigest())
s=' '+m['S100A']
assert s[10:17]=='HPPPPPH'
assert s[16:19]==s[88:91]=='HHH' and s[99:]=='HH'
qs=[i for i in range(2,100) if s[i-1:i+2]=='HPH']
assert [j for j in qs if j%2]==[19,25,55,87]
flanks=[j+i for j in qs for i in (-1,1)]
assert len(set(flanks))==len(flanks)
print('Q positions',*qs,'distinct flanks',len(flanks))
cells=list(product(range(10),repeat=2))
# Include the two-column padding used inside score().
def labels(z):
    x,y=z
    return {i for i,a in enumerate(m['_sep']) if int(a[y,0])&(1<<(x+2))}
def dist(a,b):return abs(a[0]-b[0])+abs(a[1]-b[1])
distinct=0
for a in cells:
    assert len(labels(a))==3 and len(m['_sep'])==6
    for b in cells:
        if dist(a,b) in (2,4,6):
            assert labels(b)-labels(a)
            distinct+=1
print('Distinct ordered local endpoint pairs within six steps',distinct)
def bit(a):return 1<<((a[0]+11*a[1])//2)
checked=0
for k in range(2):
    for a,b in combinations([z for z in cells if sum(z)%2==k],2):
        expected=sum(bit(c) for c in cells if dist(a,c)==dist(b,c)==1)
        actual=m['_two'](np.array([bit(a)|bit(b)],np.uint64),k)&m['_all'][k^1]
        assert int(actual[0])==expected
        checked+=1
print('Pairs of locked sites checked against common neighbors',checked)
# A half contains at most 50 odd cells. M counts omitted odd X sites.
checked=0
for local in range(2):
    for M in range(51):
        for T in range(min(50,M+local)+1):
            for low in range(M+1):
                cost=max(low,T-1)
                charge=2*cost+int(T>cost)
                assert cost<=M and charge<=2*M+local
                assert charge>>1==cost
                checked+=1
print('Omission bounds checked',checked)
print('Local rule checks passed.')
