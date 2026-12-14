"""Independent set-cover search on directions for a given conflict graph."""
from terminal import invert

def maximal(G):
    """All maximal independent sets by disjoint row masks."""
    V=(1<<len(G))-1
    def f(i,S,closed):
        if closed==V:
            yield S
            return
        if i==len(G): return
        yield from f(i+1,S,closed)
        if not (closed>>i)&1:
            yield from f(i+1,S|(1<<i),closed|G[i]|(1<<i))
    yield from f(0,0,0)

def possible(G,k,stats,finish=invert):
    n=len(G)
    reqs=[]
    Z=range(k,n)
    forced=[0]*n
    for p in range(k):
        can=[s for s in Z if G[p]!=G[s] and not G[p]&~G[s]]
        if not can:return False
        if len(can)==1:
            forced[can[0]]|=1<<p
    witnesses={s:[] for s in Z}
    selected=[]

    for T in maximal(G):
        opts=[]
        for i,N in enumerate(G):
            if T>>i&1: continue
            if N.bit_count()==3 and N&((1<<k)-1): continue
            if (N & ~T).bit_count()<2:continue
            if forced[i]&~T:continue
            opts.append((i,N&T))
        if not opts: return False
        for i,g in opts:
            if i>=k:witnesses[i].append((i,g,T))
        reqs.append([(i,g,None) for i,g in opts])
    if any(not w for w in witnesses.values()):return False
    reqs.sort(key=len)
    reqs=sorted(witnesses.values(),key=len)+reqs
    ancestors=[sum(1<<p for p in range(k) if p!=i and not G[p]&~G[i] and (G[p]!=G[i] or i<k)) for i in range(n)]
    raw=[sum(1<<j for j in range(n) if (G[i]>>j)&1 and not forced[j]&G[i]) for i in range(n)]
    D=[0]*n
    V=range(n)
    def rec(pos):
        stats[0]+=1
        if pos==len(reqs):
            return finish(G,k,D,ancestors,raw,selected,stats)
        row=reqs[pos]
        for i,t,T in row:
            if T is None and t&D[i]==t:return rec(pos+1)
        for i,t,T in row:
            if any((G[i]&W) and (G[i]&W)&~(t|D[i])==0 and i!=s for s,W in selected):continue
            if T is not None and any(G[j]&T and G[j]&T&~D[j]==0 and j!=i for j in V):continue
            u=t|D[i]
            if (G[i]&~u).bit_count()<2:continue
            if not ancestors[i] and (raw[i]&~u).bit_count()<2:continue
            # No directed 2-cycle or 3-cycle in D
            out=0
            for j in V:
                if u>>j&1:out|=D[j]
            if out>>i&1:continue
            if any((out>>j&1) and (D[j]>>i&1) for j in V):continue
            old=D[i]
            D[i]=u
            if T is not None:selected.append((i,T))
            if rec(pos+1):return True
            if T is not None:selected.pop()
            D[i]=old
        return False
    return rec(0)

if __name__=="__main__":
    import m3
    from cover import surviving
    for n,m in ((9,3),(10,3),(10,4),(11,3)):
        s=[0,0]
        r=0
        c=0
        for G,d in m3.columns(n,m):
            c+=1
            if possible(G,n-m,s,invert if m==3 else surviving):
                r+=1
                print(G,flush=True)
        print(n,m,c,r,s,flush=True)
        assert r==0
