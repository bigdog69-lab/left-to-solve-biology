"""Collect the 12 runs of ./both 180 1 -1 sym, with the common trunk counted once."""
from pathlib import Path
import re
parts=[]
for j in range(12):
    *lines,last=Path(f'both180/{j}.txt').read_text().splitlines()
    match=re.fullmatch(r'job (\d+) of 12 prefixes (\d+) closed budget 180 width 1 extra -1 visits (\d+) improved 0',last)
    assert match and int(match[1])==j
    rows=[list(map(int,row.split())) for row in lines]
    assert all(t==i and a>=b>=d and a>=c>=d for i,(t,a,b,c,d) in enumerate(rows))
    assert sum(row[1] for row in rows)==int(match[3]) and rows[-1][2]==0
    if j==0: expected=match[2]
    else: assert match[2]==expected and rows[:10]==parts[0][:10]
    parts.append(rows)
print(f'{expected} symmetry representatives at depth 10.')
out=[]
for t in range(max(map(len,parts))):
    data=[p[t][1:] for p in (parts if t>=10 else parts[:1]) if t<len(p)]
    out.append(list(map(sum,zip(*data))))
print('depth     exceptional visits     retained     ordinary visits    retained')
for i,row in enumerate(out): print(i,*row)
print('Totals',*map(sum,zip(*out)))
