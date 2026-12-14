"""Four-sink cross-check. Branch on permissible changes destroying a local cycle."""
from closedwalk import active

def surviving(G,k,D,ancestors,raw,selected,stats):
    n=len(G)
    V=range(n)
    Z=range(k,n)
    def fits(i,t):
        N=G[i]
        if t and N.bit_count()==3 and N&((1<<k)-1): return False
        if (N&~t).bit_count()<2 or not ancestors[i] and (raw[i]&~t).bit_count()<2:return False
        if any((N&W) and not (N&W)&~t and i!=s for s,W in selected):return False
        around=0
        for j in V:
            if t>>j&1:around|=D[j]
        if around>>i&1 or any((around>>j&1) and (D[j]>>i&1) for j in V):return False
        R=D.copy();R[i]=t
        return all(any(T>>p&1 and G[p]!=G[s] and not G[p]&~G[s] and not G[p]&R[s] and
                        not any(R[p]>>j&1 and R[j]>>s&1 for j in V) for s,T in selected) for p in range(k))

    def rec():
        stats[1]+=1
        can=[0]*n
        for i in V:
            if not fits(i,D[i]):return False
            for j in V:
                if ((G[i]&~D[i])>>j)&1 and fits(i,D[i]|(1<<j)):can[i]|=1<<j
        for j in V:
            if not any(d>>j&1 for d in D):
                for i in V:
                    if can[i]>>j&1:
                        D[i]|=1<<j
                        if rec():return True
                        D[i]^=1<<j
                return False
        P=[sum(1<<p for p in range(k) if p!=i and not G[p]&~G[i] and (G[p]!=G[i] or p<i<k) and not G[p]&D[i]) for i in V]
        B=[G[i]&~D[i] for i in V]
        links=[sorted([(G[j>>1]&can[i] if P[i]>>(j>>1)&1 else (1<<(j>>1))&can[i],j>>1,j&1,m) for j,m in active(n,P[i],B[i])]) for i in V]
        best=None
        def go(i,seen,par,m,options):
            nonlocal best
            for targets,j,sg,a in links[i]:
                if not m&a or j<start or seen>>j&1:continue
                nxt=options+[(i,p) for p in V if targets>>p&1]
                if best is not None and len(nxt)>=len(best): continue
                if j==start:
                    if par^sg:best=nxt
                    if best==[]:return
                else:
                    go(j,seen|(1<<j),par^sg,m&a,nxt)
                    if best==[]:return
        for start in V:
            go(start,0,0,-1,[])
            if best==[]:return False
        if best is None:return True
        for i,j in best:
            D[i]|=1<<j
            if rec():return True
            D[i]^=1<<j
        return False
    return rec()
