"""Exhaust all remaining directed relation choices using no cycle-deletion branching."""
from closedwalk import negative

def invert(G,k,D,ancestors,raw,selected,stats):
    n=len(G)
    V=range(n)
    rows=[]
    for i,N in enumerate(G):
        options=[]
        t=N
        while True:
            if not D[i]&~t and (N&~t).bit_count()>=2:
                if not (t and N.bit_count()==3 and N&((1<<k)-1)) and (ancestors[i] or (raw[i]&~t).bit_count()>=2):
                    if not any((N&W) and not (N&W)&~t and i!=s for s,W in selected):
                        options.append(t)
            if not t:break
            t=(t-1)&N
        rows.append(options)
    labels=sorted(V,key=lambda i:len(rows[i]))
    # Start from the lower bounds, extend one row at a time.
    R=D.copy()
    def rec(idx):
        if idx==n:
            if any(not any(o>>j&1 for o in R) for j in V): return False
            P=[sum(1<<p for p in range(k)
                    if p!=i and not G[p]&~G[i] and (G[p]!=G[i] or p<i<k)
                    and not G[p]&R[i]) for i in V]
            B=[G[i]&~R[i] for i in V]
            stats[1]+=1
            return not negative(P,B)
        i=labels[idx]
        for t in rows[i]:
            R[i]=t
            around=0
            for j in V:
                if t>>j&1:around|=R[j]
            if around>>i&1:continue
            if any((around>>j&1) and (R[j]>>i&1) for j in V):continue
            if not all(any(T>>p&1 and G[p]!=G[s] and not G[p]&~G[s] and not G[p]&R[s] and
                        not any(R[p]>>j&1 and R[j]>>s&1 for j in V) for s,T in selected) for p in range(k)):continue
            if rec(idx+1):return True
        R[i]=D[i]
        return False
    return rec(0)
