"""Independent generator for three sinks at n = 9 to 11 and four sinks at n = 10.
Use only Python, without candidate imports. The assignment-first search deliberately
bypasses the candidate's forcing, lookup and packing logic.
"""
from itertools import combinations, product, permutations, combinations_with_replacement as cmb

def mask(vs): return sum(2**i for i in vs)

def relabel(b,p): return mask(p[v] for v in range(len(p)) if b>>v&1)

def sink_graphs(m):
    V=range(m)
    reps={}
    edges=list(combinations(V,2))
    for e in range((m+1)//2,len(edges)+1):
        for pairs in combinations(edges,e):
            G=[0]*m
            for a,b in pairs:
                G[a]+=2**b
                G[b]+=2**a
            if not all(G): continue
            images={}
            for p in permutations(V):
                y=[0]*m
                for i,b in enumerate(G): y[p[i]]=relabel(b,p)
                images.setdefault(tuple(reversed(y)),[]).append(p)
            best=min(images)
            if tuple(reversed(G))==best: reps[tuple(G)]=images[best]
    yield from reps.items()

def columns(n,m=3):
    k=n-m
    Z=range(m)
    X=range(k)
    for G,syms in sink_graphs(m):
        desc={q:[z for z in Z if not q&~G[z]] for q in range(1,2**m)}
        for Q in cmb([q for q in desc if desc[q]],k):
            if any(sorted((relabel(q,p) for q in Q), reverse=True)<list(reversed(Q)) for p in syms): continue
            Zrows=tuple((G[z]<<k)+mask(i for i in X if Q[i]>>z&1) for z in Z)
            if any(row.bit_count()<3 or row.bit_count()==3 and row&((1<<k)-1) for row in Zrows): continue
            # Enumerate assignments to sinks, then all graphs consistent with each
            # assignment. A graph may arise from many assignments.
            pairs=list(combinations(X,2))
            done=set()
            for assign in product(*(desc[q] for q in Q)):
                edges=tuple((i,j) for i,j in pairs if Q[i]>>assign[j]&1 and Q[j]>>assign[i]&1)
                if edges in done: continue
                done.add(edges)
            observed=set()
            for edges in done:
                budget=[q.bit_count()-3 for q in Q]
                H=[0]*k
                for i,j in edges:
                    H[i]+=2**j
                    H[j]+=2**i
                    budget[i]+=1
                    budget[j]+=1
                if min(budget)<0: continue
                def gen(d):
                    if d<len(edges):
                        i,j=edges[d]
                        yield from gen(d+1)
                        if budget[i] and budget[j]:
                            budget[i]-=1
                            budget[j]-=1
                            H[i]-=2**j
                            H[j]-=2**i
                            yield from gen(d+1)
                            H[i]+=2**j
                            H[j]+=2**i
                            budget[i]+=1
                            budget[j]+=1
                        return
                    # Local label convention of the candidate only for comparing columns
                    for j in range(k-1):
                        if Q[j]==Q[j+1] and H[j]&~(2**(j+1)) > H[j+1]&~(2**j): return
                    if tuple(H) in observed:return
                    observed.add(tuple(H))
                    N=tuple((q<<k)+h for q,h in zip(Q,H))
                    # Derive all possible descendant masks from full neighborhoods.
                    ds=tuple(mask(z for z,S in enumerate(Zrows) if row!=S and not row&~S) for row in N)
                    if not all(ds): return
                    for z,S in enumerate(Zrows):
                        for i in X:
                            if ds[i]==2**z: S&=~N[i]
                        if not S: return
                    yield N+Zrows, ds
                yield from gen(0)

if __name__=='__main__':
    import time
    for n in (9,10,11):
        t=time.perf_counter()
        c=list(columns(n))
        print(n,len(c),len(set(c)),time.perf_counter()-t,flush=True)
