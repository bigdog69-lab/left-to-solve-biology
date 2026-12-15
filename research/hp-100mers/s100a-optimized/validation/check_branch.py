"""Test domain preservation for every position in 22,788 S100a walks."""
from pathlib import Path
import gzip
import numpy as np

def check(source,corpus):
    assert __debug__
    env=dict(__name__='for_testing')
    needle='    return late\n'
    s=source.read_text()
    assert s.count(needle)==1
    exec(compile(s.replace(needle,'    return locals()\n'),str(source),'exec'),env)
    a=env['late']
    seq=' PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH'
    assert len(seq)==101
    d={'U':1j,'D':-1j,'L':-1,'R':1}
    z=np.array([[0j,0j]+[d[m]for m in line.split()[1]] for line in gzip.open(corpus,'rt')]).cumsum(1)
    ii=np.array([i for i,t in enumerate(seq) if t=='H'])
    q=[i for i in range(8,100) if seq[i-1:i+2]=='HPH']
    assert len(ii)==55 and len(q)==9
    u=z.real.astype(np.int32)
    v=z.imag.astype(np.int32)
    swap=np.ptp(u[:,ii],axis=1)>np.ptp(v[:,ii],axis=1)
    x0,y0=np.where(swap[:,None],v,u),np.where(swap[:,None],u,v)
    x0-=x0[:,ii].min(1)[:,None]
    y0-=y0[:,ii].min(1)[:,None]
    fits=(x0[:,ii].max(1)<11)&(y0[:,ii].max(1)<18)
    x0,y0=x0[fits],y0[fits]
    checked=0
    for h in (11,13,15,18):
        eligible=np.flatnonzero(y0[:,ii].max(1)<h)
        for off in range(0,len(eligible),4096):
            j=eligible[off:off+4096]
            checked+=len(j)
            x=x0[j]+2
            y=y0[j]
            b=np.arange(len(j))
            H=np.zeros((h,len(j)),np.uint16)
            np.bitwise_or.at(H,(y[:,ii],b[:,None]),1<<(x[:,ii]-2))
            ids,masks=a['_lf_roles'](H)
            assert np.array_equal(ids,b)
            hmask,O,req=masks[:3]
            dom=a['_lf_domains'](masks)
            x=np.where(x<2,x%2,np.where(x>=13,13+(x-13)%2,x))
            t=len(hmask)
            y=np.where(y<0,t-2+y%2,np.where(y>=h,h+(y-h)%2,y))
            trueq=np.zeros_like(hmask)
            np.bitwise_or.at(trueq,(y[:,q],b[:,None]),1<<x[:,q])
            def retain():
                assert not (req&~trueq).any()
                for i in range(7,101):
                    assert (dom[7+(i-7)%47][y[:,i],b]&(1<<x[:,i])).all(), i
            retain()
            assert np.array_equal(a['_lf_arc'](masks,True),b)
            for _ in range(4):
                ok,req,N,ban=a['_lf_pass'](dom,hmask,O,req)
                assert ok.all()
                retain()
                assert a['_lf_unique'](dom,hmask,O,req,N,ban).all()
                retain()
            dom=a['_lf_domains'](masks)
            req=masks[2]
            for pos,rounds in ((25,2),(38,2),(19,2),(87,3)):
                slot=7+(pos-7)%47
                phase=O if pos%2 else ~O
                opts=np.ascontiguousarray((dom[slot]&phase).T,dtype="<u2")
                sites=np.unpackbits(opts.view(np.uint8),axis=1,bitorder="little")
                assert sites[b,16*y[:,pos]+x[:,pos]].all()
                fix=np.zeros_like(hmask)
                fix[y[:,pos],b]=1<<x[:,pos]
                req=req|fix
                for i in range(7,54):
                    dom[i]&=~fix
                dom[slot]=(dom[slot]&~phase)|fix
                retain()
                for _ in range(rounds):
                    ok,req,N,ban=a['_lf_pass'](dom,hmask,O,req)
                    assert ok.all()
                    retain()
                    assert a['_lf_unique'](dom,hmask,O,req,N,ban).all()
                    retain()
        print('height' ,h,'walks',len(eligible))
    print('Unique input walks fitting the frame',len(x0),'total projections',checked)
    assert len(x0)>1000
