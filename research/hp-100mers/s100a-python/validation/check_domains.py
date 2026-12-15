"""Known valid S100a H boards in every orientation that fits and two horizontal origins."""
import gzip,runpy
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent
def positives(path):
    seq='PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH'
    h=np.array([i for i,s in enumerate(seq) if s=='H'])
    assert h.size==55
    d={'U':1j,'D':-1j,'L':-1,'R':1}
    z=np.array([[0j]+[d[m]for m in line.split()[1]] for line in gzip.open(path,'rt')])
    assert z.shape==(22788,100)
    z=z.cumsum(1)
    assert (np.diff(np.sort(z,axis=1))!=0).all()
    z=z[:,h]
    seen=[]
    for sign in [1,-1]:
        a=z.real.astype('i')*sign
        for sign2 in [1,-1]:
            b=z.imag.astype('i')*sign2
            for x,y in [(a,b),(b,a)]:
                u=x-x.min(1)[:,None]
                v=y-y.min(1)[:,None]
                for shift in range(2):
                    choose=(u.max(1)+shift<11)&(v.max(1)<18)
                    rows=np.zeros((choose.sum(),18),np.uint16)
                    np.bitwise_or.at(rows,(np.arange(len(rows))[:,None],v[choose]),1<<(u[choose]+shift))
                    seen.append(rows)
    return np.unique(np.concatenate(seen),axis=0).T.copy()
def check(m,b):
    for rows in [b,b[:11,~b[11:].any(0)]]:
        for f in ['preliminary','late']:
            k=m[f](rows)
            print(f,len(k),'/',rows.shape[1],flush=True)
            if len(k)!=rows.shape[1]:
                bad=np.flatnonzero(~np.isin(np.arange(rows.shape[1]),k))
                print('FAIL',rows[:,bad[:4]].T)
            assert np.array_equal(k,np.arange(rows.shape[1]))
