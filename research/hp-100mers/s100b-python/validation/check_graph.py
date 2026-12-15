"""Graph control loaded by verify.py."""
import numpy as np,random
from collections import Counter
def reverse(y):return int(f'{y:010b}'[::-1],2)
def chk(rng):
    n=rng.randrange(5,13)
    st=np.zeros(n,np.int32)
    deg=np.zeros(n,np.uint16)
    paths=np.zeros(n,np.int64)
    paths[1]=1
    edges=[]; labels=[]
    for i in range(2,n):
        st[i]=len(edges)
        deg[i]=rng.randint(1,3)
        for j in range(deg[i]):
            c=i-1 if not j or i==n-1 else rng.randint(1,i-1)
            edges.append(c)
            labels.append(rng.randrange(1,1024)+rng.randrange(2)*1024)
            paths[i]+=paths[c]
    actual=Counter()
    def generate(i,f=0,word=()):
        if i==1:
            actual[word]+=1
            return
        for j in range(st[i],st[i]+deg[i]):
            y=labels[j]&1023
            if f:y=reverse(y)
            generate(edges[j],f^(labels[j]>>10),word+(y,))
    generate(n-1)
    pa,sa,pg,sg=bridge((st,deg,paths,None,None,None,np.array(edges,np.int32),np.array(labels,np.uint16)))
    junction=np.flatnonzero((pa>0)&(sa>0))
    rng.shuffle(junction)
    p,flip,lp=halves(pg,junction,pa[junction].astype(np.int32),True)
    s,_,ls=halves(sg,junction,sa[junction].astype(np.int32),False)
    a=b=0
    check=Counter()
    for j in junction:
        for u in range(a,a+pa[j]):
            for v in range(b,b+sa[j]):
                seq=(*p[:lp[u],u][::-1],*s[:ls[v],v])
                if flip[u]:seq=tuple(map(reverse,seq))
                check[seq]+=1
        a+=pa[j];b+=sa[j]
    assert actual==check
    return sum(check.values())
rng=random.Random(91706)
print('paths tested',sum(chk(rng) for _ in range(100)))
