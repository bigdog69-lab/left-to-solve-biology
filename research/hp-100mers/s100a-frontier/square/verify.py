"""Compare the matching increments in the 11-column implementation with a direct matching oracle."""
from pathlib import Path
import functools,random,sys,textwrap
if not __debug__:raise RuntimeError("Keep assertions enabled.")
import numpy as np

s=(Path(__file__).resolve().parent/'run.py').read_text()
section=s[s.index('def _make_square_boards'):s.index('def _make_square_preliminary')]
src=section[section.index('            from functools import cache'):section.index('            for l in range(11):')]
exec(textwrap.dedent(src))
env={'np':np}
exec(textwrap.dedent(section[section.index('        def interval'):section.index('        def expand')]),env)
def actual(rows):
    occupied={(i,c) for i,x in enumerate(rows) for c in range(11) if x>>c&1}
    graph=[[],[]]
    for i,x in enumerate(rows):
        for c in range(11):
            if (i,c) in occupied:continue
            nbrs=tuple((j,b) for j,b in ((i-1,c),(i+1,c),(i,c-1),(i,c+1)) if (j,b) in occupied)
            if len(nbrs)>=2:
                assert len(nbrs)==2
                graph[(i+c)&1].append(nbrs)
    def maximum(edges):
        # Direct bipartite matching, with blank rows skipped.
        index={j:k for k,j in enumerate(i for i,x in enumerate(rows) if x)}
        adj={}
        for u,v in edges:
            assert abs(index[u[0]]-index[v[0]])==1
            if index[u[0]]&1:u,v=v,u
            adj.setdefault(u,[]).append(v)
        mates={}
        def visit(u,seen):
            for v in adj[u]:
                if v in seen:continue
                seen.add(v)
                if v not in mates or visit(mates[v],seen):
                    mates[v]=u
                    return True
            return False
        return sum(visit(u,set()) for u in adj)
    return tuple(map(maximum,graph))
def increments(rows):
    total=[0,0]
    f=(0,)
    prev=rows[0]
    for j,y in enumerate(rows[1:],1):
        if y==0:continue
        a,b,f=match(f,prev,y,not rows[j-1])
        total[(j-1)%2]+=a
        total[j%2]+=b
        prev=y
    return tuple(total)
def small(rows):
    global checked
    expected=small_matching(rows)
    result=increments(rows)
    assert result==expected,(rows,expected,result)
    checked+=1
checked=0
small_matching=functools.lru_cache(maxsize=65536)(actual)
# Each nonempty row and column of the occupied core is an interval.
# Exhaust all connected 5 x 5 cores and candidate markings passing the perimeter conditions.
def check_small():
    path=Path(sys.argv[1])
    src=path.read_text()
    # Select the same orientation as the square search, including exactly one blank row if S=1.
    old='assert any(valid(x, (even,q-even), S, D) for x in profiles(rows))'
    assert src.count(old)==1
    src=src.replace(old,'small(next(x for x in profiles(rows) if valid(x, (even,q-even), S, D)))')
    env={'small':small}
    exec(src,env)
    return env['square_controls']()
def check_graph(straight):
    st,edges,seeds=env['grid'](straight)
    origin,target,_,_,_,_,a,b=edges
    start=np.searchsorted(origin,np.arange(st.shape[1]+1))
    rows=[0 if p==-1 else env['interval'](l,r) for l,r,_,p in st.T.tolist()]
    rng=random.Random(9218)
    nblank=ndisjoint=nsampled=0
    for _ in range(8192):
        seed,single=rng.choice(seeds[10])
        i=seed[0]
        word=single.copy()
        score=[0,0]
        for t in range(10):
            k=rng.randrange(int(start[i]),int(start[i+1]))
            i=int(target[k])
            y=rows[i]
            if not y:nblank+=1
            if y and word[-1] and not y&word[-1]:ndisjoint+=1
            word.append(y)
            score[t%2]+=int(a[k])
            score[(t+1)%2]+=int(b[k])
        expected=actual(word)
        assert tuple(score)==expected,(word,score,expected)
        nsampled+=1
    assert nblank>100 if straight else ndisjoint>100
    print('Straight graph' if straight else 'Ordinary graph',nsampled,'row paths,',nblank,'blank rows,',ndisjoint,'diagonal steps checked')
if __name__=='__main__':
    check_graph(False)
    check_graph(True)
    print('5 by 5 geometry controls',check_small(),'matching comparisons',checked)
