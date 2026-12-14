"""Focused differential checks on candidate #4000. See AUDIT.md for scope."""
import sys, hashlib, runpy, random
from pathlib import Path
from types import SimpleNamespace
from collections import Counter
from itertools import combinations,product
sys.path.insert(0,str(Path(__file__).resolve().parent))
import m3, oriented, closedwalk, cover

assert __debug__
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/work/run.py')
digest=hashlib.sha256(src.read_bytes()).hexdigest()
assert digest=='6d8f5cd8d6f7194e73911a80dd7a8bcc17765408bfa6a1b47d6a16486bf33770'
c=SimpleNamespace(**{k:v for k,v in runpy.run_path(str(src)).items() if not k.startswith('_')})
np=c.np
print("SHA-256",digest,"NumPy",np.__version__)

def check_sets():
    count=0
    for n in range(1,6):
        edges=list(combinations(range(n),2))
        for x in range(1<<len(edges)):
            G=[0]*n
            for k,(i,j) in enumerate(edges):
                if x>>k&1:
                    G[i]+=1<<j
                    G[j]+=1<<i
            # Brute-force maximality from the defining condition.
            expected=[s for s in range(1<<n)
                      if all(bool(s>>i&1)==(G[i]&s==0) for i in range(n))]
            assert sorted(c.mis(G,2**n-1))==sorted(oriented.maximal(G))==expected
            count+=1
    print("All simple labeled graphs on 1–5 vertices, maximal independent sets:",count)


def check_cycles():
    n=3
    found=0
    for entries in product((0,1,-1),repeat=n*n):
        P=[sum(1<<j for j in range(n) if entries[n*i+j]==1) for i in range(n)]
        B=[sum(1<<j for j in range(n) if entries[n*i+j]==-1) for i in range(n)]
        walk=c.getcycle(B,P)
        assert bool(walk)==closedwalk.negative(P,B)
        if walk is not None:
            sides=[set(),set()]
            parity=0
            for t,(i,j) in enumerate(walk):
                assert j==walk[t-1][0]
                assert (P[i]|B[i])>>j&1
                parity^=B[i]>>j&1
                for p in range(n):
                    if p!=j and (P[i]|B[i])>>p&1:
                        sides[B[i]>>p&1].add(p)
            assert parity and not sides[0].intersection(sides[1])
            assert len(set(i for i,j in walk))==len(walk)
            found+=1
    print("Signed three-variable AND maps, including loops:",3**9,"local negative cycle present:",found)


def ruet(p):
    # Original positive and negative input sets, incidence from the construction.
    P=[set() for _ in range(12)]
    B=[set() for _ in range(12)]
    for i in range(4):
        P[p[4+i]].add(p[i])
        P[p[8+i]].update((p[i],p[4+i]))
        B[p[i]].update((p[(i-1)%4+8],p[(i-2)%4],p[(i-2)%4+4]))
    L=[P[i]|{i} for i in range(12)] # P is already transitively closed
    atk=[{j for j in range(12) if any(B[z]&L[i] for z in L[j])} for i in range(12)]
    G=[atk[i]|{j for j in range(12) if i in atk[j]} for i in range(12)]
    assert all(i not in G[i] for i in range(12))
    D=[{j for j in atk[i] if i not in atk[j] and all(j not in G[z] for z in P[i])} for i in range(12)]
    d=[sum(1<<(s-8) for s in range(8,12) if i in L[s]) for i in range(8)]
    return tuple(map(m3.mask,G)),tuple(d),tuple(map(m3.mask,D))


def runbatch(triples,initial):
    A,B,D=zip(*triples)
    mat=lambda x,d:np.array(x,dtype=d).T.copy()
    progress,*pieces=c.advance(mat(A,np.uint16),mat(B,np.uint8),None if initial else mat(D,np.uint16),3 if initial else 2)
    out=[]
    for part in pieces:
        if part is not None:
            out.extend(zip(*(list(map(tuple,x.T.tolist())) for x in part)))
    return out

def check_batch():
    r=random.Random(20000)
    def randomize():
        p=[j for z in (0,4,8) for j in r.sample(range(z,z+4),4)]
        return ruet(p)
    g,d,D=ruet(list(range(12)))
    assert tuple(c.ruet())==g
    assert oriented.possible(g,8,[0,0])
    assert oriented.possible(g,8,[0,0],cover.surviving)
    print("Independent set-cover search retained Ruet with both terminal checks.")
    active={}
    while len(active)<67:
        g,d,D=randomize()
        active[g,d]=D
    for initial in (True,False):
        for width in ([67] if initial else [67,1025]):
            good=list(active)
            tests=[]
            expected=Counter()
            seeds={}
            for g,d in good:
                D=active[g,d]
                seed=tuple(0 if initial else mask&r.randrange(4096) for mask in D)
                seeds[g,d]=seed
                tests.append((g,d,seed))
                expected.update(runbatch([(g,d,seed)],initial))
            while len(tests)<width:
                # Force both directions of one conflict, which must be rejected.
                g,d,_=randomize()
                j=(g[0]&-g[0]).bit_length()-1
                seed=[0]*12
                seed[0]=1<<j
                seed[j]=1
                tests.append((g,d,tuple(seed)))
            r.shuffle(tests)
            results=runbatch(tests,initial)
            assert Counter(results)==expected
            retained=set()
            for g,d,seed in results:
                if all(a&~b==0 for a,b in zip(seed,active[g,d])):
                    assert all(a&~b==0 for a,b in zip(seeds[g,d],seed))
                    assert c.solve(g,8,[0]*4,list(seed))
                    retained.add((g,d))
            assert retained==set(active)
            print("Ruet relabeling check","initial" if initial else "seeded","width",width,"retained",len(retained))


def check_generator():
    import hashlib
    for n in (9,10,11):
        candidate=[]
        for N,d in c.batches(n,3,38000):
            candidate.extend(zip(map(tuple,N.T.tolist()),map(tuple,d.T.tolist())))
        independent=[]
        stats=[0,0]
        for g,d in m3.columns(n):
            independent.append((g,d))
            assert not oriented.possible(g,n-3,stats)
        assert Counter(candidate)==Counter(independent)
        sha=hashlib.sha256(repr(sorted(independent)).encode()).hexdigest()
        print("Three sinks, n =",n,"identical columns =",len(independent),"set-cover calls and full directions tested =",stats,"no survivor. Sorted column digest =",sha)

def check_splits():
    rnd=random.Random(97131)
    groups=[]
    for N,d in c.batches(10,4,38000):
        groups.extend(zip(map(tuple,N.T.tolist()),map(tuple,d.T.tolist())))
    assert len(groups)==40902
    stats=[0,0]
    independent=list(m3.columns(10,4))
    assert Counter(groups)==Counter(independent)
    for g,d in independent:
        assert not oriented.possible(g,6,stats,cover.surviving)
    sha=hashlib.sha256(repr(sorted(independent)).encode()).hexdigest()
    print("Four sinks, n = 10, identical columns =",len(independent),"set-cover and cycle-completion calls =",stats,"no survivor. Sorted column digest =",sha)
    first=[(g,d,(0,)*10) for g,d in groups]
    for stage in range(3):
        reference=runbatch(first,stage==0)
        keyed=Counter((g,d) for g,d,v in reference)
        targets=[u for u in first if keyed[(u[0],u[1])]>=2]
        chosen=rnd.sample(targets,min(70,len(targets)))+rnd.sample(first,31)
        rnd.shuffle(chosen)
        alone=Counter(item for triple in chosen for item in runbatch([triple],stage==0))
        together=Counter(runbatch(chosen,stage==0))
        assert together==alone
        print("Four sinks, n = 10, stage",stage,"mixed lanes",len(chosen),"branches",sum(alone.values()),"isolated and combined agree")
        first=reference

check_splits()
check_sets()
check_cycles()
check_batch()
check_generator()
