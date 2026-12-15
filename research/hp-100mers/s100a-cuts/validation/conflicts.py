"""Exhaustively test the omission inequalities on small multigraphs.

A two-neighbor X site is an edge joining its H neighbors. Individual
edges may be distinct sites with identical endpoints. A choice of sites
for Q must be a matching. These tests include arbitrary matching sizes,
all simple graphs on six vertices and pairs of parallel edge slots on four.
"""
from itertools import combinations
if not __debug__:
    raise RuntimeError('Keep assertions enabled')

def check(n, copies):
    edges=[(1<<i)|(1<<j) for i,j in combinations(range(n),2) for _ in range(copies)]
    valid=[]
    def visit(start, matching, vertices):
        valid.append((matching,vertices))
        for k in range(start,len(edges)):
            if not vertices&edges[k]:
                visit(k+1,matching|(1<<k),vertices|edges[k])
    visit(0,0,0)
    cases=0
    for graph in range(1<<len(edges)):
        vertices=conflict=0
        for k,e in enumerate(edges):
            if graph>>k&1:
                conflict|=vertices&e
                vertices|=e
        c=conflict.bit_count()
        singles=doubles=paired=0
        for k,e in enumerate(edges):
            if graph>>k&1 and conflict&e:
                singles|=1<<k
                if conflict&e==e:
                    doubles|=1<<k
                    paired|=e
        isolated=(conflict&~paired).bit_count()
        for matching,occupied in valid:
            if matching&~graph:continue
            cases+=1
            skipped=graph^matching
            m=skipped.bit_count()
            assert 2*m>=c+isolated
            assert m+doubles.bit_count()>=c
            if 2*m-c<2:assert not skipped&~singles
            if 2*m-c==0:assert not skipped&~doubles
            if m<=1:assert not conflict&~occupied
    print('Vertices',n,'edge slots per pair',copies,'graphs',1<<len(edges),'cases',cases)
check(6,1)
check(4,2)
