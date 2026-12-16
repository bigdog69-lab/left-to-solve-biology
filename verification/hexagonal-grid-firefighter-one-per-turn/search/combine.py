#!/usr/bin/env python3
"""Collect all depth-10 partitions, counting the common trunk only once."""
import pathlib, re, sys
cap, nj = map(int, sys.argv[1:3])
folder = pathlib.Path(sys.argv[3])
parts=[]
for j in range(nj):
    *lines, end = (folder / f"{j}.txt").read_text().splitlines()
    m = re.fullmatch(r'job (\d+) of (\d+) prefixes (\d+) closed budget (\d+) width 1 extra 0 visits (\d+) improved 0',end)
    assert m and tuple(map(int,[m[1],m[2],m[4]]))==(j,nj,cap)
    entries=[tuple(map(int,l.split())) for l in lines]
    assert all(t==i and n>=k and r==0 for i,(t,n,k,r) in enumerate(entries))
    assert sum(a[1] for a in entries)==int(m[5]) and entries[-1][2]==0
    if j==0: expected,first=int(m[3]),entries[:10]
    assert expected==int(m[3]) and first==entries[:10]
    parts.append(entries)
print(f'Cap {cap}. All {nj} partitions over {expected} symmetry representatives at depth 10 checked.')
print('Depth       Visited       Retained')
total=left=0
for t in range(max(map(len,parts))):
    data=[p[t] for p in (parts if t>=10 else parts[:1]) if t<len(p)]
    visited,retained=map(sum,zip(*[(p[1],p[2]) for p in data]))
    total+=visited;left+=retained
    print(f'{t:5} {visited:13} {retained:14}')
print(f'Total {total:13} {left:14}')
