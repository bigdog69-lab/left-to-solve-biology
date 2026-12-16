# A finite obstruction for one firefighter on the honeycomb

**Claim for independent review.** If a legal strategy contains the fire, its final burned set has at least 201 distinct neighbors outside it. In particular there is no containment through turn 200. This computer-assisted lower bound leaves the all-time question open. It has no Lean verdict.

The argument uses thatoneguy006's deadline and normalization observations from desk notes 1722 and 1732, the six directed fans of [TheBeems, PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), and the width identity and C search of [npnelson, desk note 4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md). The latter work gives a 161-guard lower bound and tests a relaxation with an exceptional turn. The primary calculation uses the ordinary one-per-turn rule throughout. The computation adds a per-axis test to the width account and replaces the enumeration of closing orders by a relaxation on just 64 subsets. A separate calculation below extends the exceptional-turn test up to 180 boundary guards.

## Finite search space

Represent vertices by integer triples summing to zero or one. Add a unit coordinate vector at sum zero and subtract one at sum one. Start the fire at the origin. Let $C$ be a hypothetical connected finite final burn and let $G=\partial C$ be the vertices outside it adjacent to it. Call these guards. Each guard $g$ must be protected by
$$
d(g)=1+\min_{x\in C,\, x\sim g}\operatorname{dist}_C(0,x).
$$
Conversely, scheduling guards in deadline order works if the number due through each turn $t$ is at most $t$. This follows by induction on the spread inside $C$. Advance placements are included in this accounting.

Suppose $|G|\le K$. For each coordinate, its attained levels form an interval by connectivity. Each level is a two-way infinite path in the honeycomb. On each occupied level, the vertices just past the two extremes are distinct guards. Hence the span $s_i=\max_C x_i-\min_C x_i$ satisfies $2(s_i+1)\le K$ separately for each $i$.

We also use $3+\sum_i s_i\le K$. On a level, each interval of the burn contributes two outgoing edges. Each outgoing edge is counted on two levels. Thus the edge boundary equals $3+\sum_i s_i$ plus the number of finite gaps over all levels. A guard with $j$ burned neighbors contributes $\binom{j}{2}$ distinct length-one gaps, one for each pair of its burned neighbors. Since $\binom{j}{2}\ge j-1$, subtracting the excess edge multiplicities proves the bound.

The level bounds and the fixed origin give finitely many choices at a fixed cap. Choose one with minimum guard count and then lexicographically least cumulative deadline counts from turn one. A guard due at $d$ has a unique neighbor reached at $d-1$, and any other burned neighbor is reached at $d+3$ or later. To see this, if two neighbors are reached by $d+1$, admit the guard with burn label $d$, delete its third neighbor if it lies inside with a later label, and keep the origin component. Adjacent retained labels differ by at most one, so old sites cannot burn earlier. There is at most one new or accelerated obligation at $d+1$ or later, replacing one at $d$. A discarded component cannot touch the retained component except through the deletion. This contradicts the choice. Parity gives the stated gap. The same exchange applied to the later of two adjacent guards, keeping the earlier one protected, rules out adjacency.

At stage $t$ the prefix consists of the burns so far, the wave at time $t$ and the guards due by $t$. The next candidates are unknown neighbors of that wave. Join candidates sharing an unknown neighbor. Each component must be either all guards or all burns. Indeed a mixed pair forces its common neighbor to burn by $t+2$ by guard independence, contradicting the gap. A candidate guard needs exactly one burned neighbor and no known guard neighbor. The recursion tries every subset of eligible components within the cumulative budget, burning the rest. Symmetry removes duplicate histories only under permutations of coordinates preserving all previous guard batches. In each orbit of the new batch keep the one containing the least vertex in every nonempty symmetric difference with its images.

## Future growth

For each signed axis $j$, start at all current wave vertices attaining the greatest signed coordinate $h_j$ in that wave. For positive $i$ permit the steps $+e_i$ and $-e_k$ for $k\ne i$, subject to parity. For negative $i$ reverse the signs. Let $U_j$ be the distinct first targets that are still unknown. Omit empty families. Let $\delta_j=1$ when there are two permitted first directions, and zero otherwise.

Continue from $U_j$ by all permitted paths, stopping a branch at the first guard. Every reached unguarded site burns by the nominal time, even if a faster route exists. In a finite burn there is a first relative depth $d\ge1$ with no survivors. Each reached guard is due by $t+d$. Signed height $\pm(2x_i-\sum x_k)$ increases by one per step, so layers are disjoint. At a splitting step, the union of two distinct translates of a finite nonempty layer has at least one more point than that layer. At other steps the size is preserved before guard hits. There are
$$
q_j(d)=\left\lfloor (d-\delta_j)/2\right\rfloor
$$
splitting steps after depth one through closure. Hence the number of distinct guards hit is at least $|U_j|+q_j(d)$. Bound the old hits above by $b_j$, the number of known guards in the union of the forward coordinate orthants from $U_j$. In a positive family each orthant allows only increases at $i$ and decreases elsewhere, with weak inequalities. Reverse them for negative families.

A survivor at depth $d-1$ has advanced the signed coordinate by $q_j(d)$, using a seed when $d=1$. If $H_j$ is the previous maximum over **all** burns through $t$, then at least
$$
u_j(d)=\max(0,q_j(d)-(H_j-h_j))
$$
additional levels are occupied on that side. Distinct signed sides add in the total width account. Independently, a fan on axis $i$ requires $2(s_i(t)+u_j(d)+1)\le K$, where $s_i(t)$ is the span already attained. This second test ignores any *additional* widening on the opposite side.

Two opposite signs of the same axis cannot meet. For a positive family at $i$ from $p$ and a negative one at $j\ne i$ from $q$, extremality gives $p_i\ge q_i$ and $p_j\ge q_j$. An intersection requires the same inequality on the third coordinate. Equal sums force $p=q$, uniquely fixed by both extrema. A shared guard can occur only on their common alternating ray, at most once, and only if the first ray step is unknown. Record one possible overlap in that case. Two positive families can meet only at the first negative step from a common maximizing seed, since each must preserve the other's maximum. That seed uniquely minimizes the remaining coordinate, and the shared guard closes this third, negative family at depth one. Reverse for two negative families. In a nondecreasing order of closure depths put the single-choice first steps first at depth-one ties. Thus each same-sign shared hit is already charged by opposite-sign overlaps through that third family. This is the shared-hit argument of PR 346.

## A subset recurrence

For each subset $S$ of the at most six families store three separate lower bounds. They are the cost $c_S$ in distinct guards through those closures including existing guards, the last relative closure depth $l_S$, and the width account $w_S$. Start at the known guard count, 1 and $3+\sum s_i(t)$, respectively.

For a possible next family $j$ let $a$ be its number of recorded overlaps with $S$, and set
$$
L=c_S+|U_j|-\delta_j-b_j-a.
$$
At actual closure depth $d$, at least $L+\lfloor(d+\delta_j)/2\rfloor$ guards are due by $t+d$. Hence $d\ge 2(L-t)-1+\delta_j$. The transition to $S\cup\{j\}$ uses
$$
l'=\max(l_S,2(L-t)-1+\delta_j),\qquad
c'=\max(c_S,L+\lfloor(l'+\delta_j)/2\rfloor),\qquad
w'=w_S+u_j(l').
$$
Drop the transition if cost, total width or the per-axis test exceeds the cap. Take the **separate minima** of $l',c',w'$ over surviving transitions to the same subset. These minima need not come from a common order. They are valid lower bounds by induction since each formula is monotone in all three input bounds and the overlap deduction depends only on $S$ and $j$. A real containment would induce a surviving transition at every stage. Reject a prefix only if its full subset is unreachable.

## Reproduction

Use the pinned [npnelson Markdown source](https://raw.githubusercontent.com/npnelson/left-to-solve-biology/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) as `np.md`. Save the two blocks below as `replay.py` and `combine.py`. The patch checks the SHA-256 of both the original and modified C source. Keep assertions enabled and use the indicated width and deadline switches throughout. The result cache is local to one fixed parameter set. Its hash only chooses a slot. Reuse requires exact equality of the time, guard count, width and full list of fan records. A collision can therefore only reduce efficiency.

```sh
python3 replay.py
gcc -std=c11 -O3 -Wall -Wextra -march=native branch.c -o branch
mkdir -p test200
export JOBS=24
seq 0 23 | xargs -n1 -P6 bash -c 'JOB=$0 ./branch 200 1 0 sym > test200/$0.txt'
python3 combine.py 200 24 test200
```

For a single process use `JOBS=1 JOB=0 ./branch 200 1 0 sym`. Parallel processes all replay the first ten levels identically, then divide the canonical depth-ten prefixes by ordinal modulo the number of jobs. The collector checks all job indices and totals, counting the shared earlier levels once. Visits include symmetry multiplicities. A reached empty wave or depth limit fails the run. The last depth in the output is where pruning finishes, independent of the hypothetical final time. The finite array bounds allow even the rejected depth limit and the three extra local adjacency steps without wraparound. The visit totals use 64-bit signed counters. The only wrapping arithmetic is unsigned indexing of the cache, and the layer marking array is cleared before its counter would overflow.

For a smaller check, at cap 125 an uncached run without symmetry and the cached symmetry run agreed at every depth, counting 1,655,042 visits. At cap 160 the cached and uncached symmetry runs also agreed at every depth, with 68,155,537 visits. To disable caching replace the call `if(!fits(f,t,bound,mode))` with `if(!fitdp(f,t,bound,mode))`. Omit the final argument `sym` to disable symmetry. The depth-ten partition size in the last line is measured before applying the symmetry multiplicities, so it changes when symmetry is disabled.

At cap 200 the ordinary per-depth counts of jobs 0 through 3 of the 24 jobs were also reproduced inside the exceptional-turn program described below. An uncached GNU C++17 build replayed all 24 jobs. Every per-depth count in every partition matched. These replays share the prefix generator and budget logic with the primary run, so a common implementation error could survive both checks.

### Observed counts

```text
Cap 200. All 24 partitions over 19057 symmetry representatives at depth 10 checked.
Depth       Visited       Retained
    0             1              1
    1             4              4
    2            13             13
    3            49             49
    4           130            130
    5           391            391
    6          1186           1186
    7          4111           4042
    8         13936          12142
    9         43936          32071
   10        114133          72796
   11        278848         155799
   12        605649         303273
   13       1222257         578340
   14       2246016        1038537
   15       4085199        1864185
   16       6861405        3125139
   17      11285346        5271258
   18      17642064        8354454
   19      27310722       13051776
   20      39739938       19554405
   21      58678698       28115550
   22      80031045       39256602
   23     111177531       51401097
   24     139387653       66976458
   25     182326320       82628874
   26     216927648      100316670
   27     264970458      115753824
   28     296437218      130139166
   29     334921116      141637176
   30     355227432      145294878
   31     363523596      146404566
   32     363829632      132754032
   33     316596630      114727374
   34     285913740       84686244
   35     185420268       54047436
   36     138873936       28222698
   37      57463968       13448034
   38      34880868        4987710
   39       9239436        1647348
   40       4316862         429204
   41        712380          94872
   42        253554          16662
   43         25770           2010
   44          5454            264
   45           540              6
   46            18              0
Total    3912597105     1536408746
```

### replay.py

```python
"""Apply the subset recurrence to the C block of npnelson's pinned note."""
from pathlib import Path
from hashlib import sha256
s=Path("np.md").read_text(encoding="utf-8").split("\n~~~c\n")[1].split("\n~~~")[0]+"\n"
assert sha256(s.encode()).hexdigest()=="e43dab96e3477c21582b2c159994b9f0f1274f932953b74094797e9ccbbc9149"
s=s.replace("DEP=66, SIDE=160","DEP=101, SIDE=224")
s=s.replace("int coord[CELLS][3], assigned[CELLS], mark[CELLS], tick;",
    "int coord[CELLS][3], assigned[CELLS]; static unsigned int mark[CELLS], tick;")
s=s.replace("assert(tick<INT32_MAX);",
    "if(tick == UINT32_MAX){ memset(mark,0,sizeof(mark)); tick=0; }")
s=s.replace("int base, split, slack, share;","int base, split, slack, share, sides;")
s=s.replace("f->lo[j]-top[j],0};","f->lo[j]-top[j],0,f->lo[j]+f->lo[(j+3)%6]};")
s=s[:s.index("// At an exceptional")]+r"""
static int jobs,job;
static long long serial;
static int mincost[64], mindepth[64], minwidth[64];
static int fitdp(const Frame *f,int t,int cap,int width_mode){
    if(f->width>cap || f->guards.n>cap)return 0;
    const int M=1<<f->count;
    mincost[0]=f->guards.n;
    mindepth[0]=1;
    minwidth[0]=f->width;
    for(int mask=1;mask<M;++mask){
        int dmin=100000,cmin=100000,wmin=100000;
        for(int rem=mask;rem;rem&=rem-1){
            int j=__builtin_ctz(rem), prev=mask^(1<<j);
            if(mincost[prev]>cap)continue;
            Fan a=f->fan[j];
            int L=mincost[prev]+a.base-__builtin_popcount((unsigned)(a.share&prev));
            int depth=mx(mindepth[prev],2*(L-t)-1+a.split);
            int cost=mx(mincost[prev], L+(depth+a.split)/2);
            int dw=mx(0,(depth-a.split)/2-a.slack);
            int width=minwidth[prev]+dw;
            if(cost>cap || (width_mode && (width>cap || 2*(a.sides+dw+1)>cap)))continue;
            if(depth<dmin)dmin=depth;
            if(cost<cmin)cmin=cost;
            if(width<wmin)wmin=width;
        }
        mincost[mask]=cmin; mindepth[mask]=dmin; minwidth[mask]=wmin;
    }
    return mincost[M-1]<=cap;
}
typedef struct {int t,g,w,n,result; Fan a[6];} Record;
#define NCACHE (1u<<17)
static Record cache[NCACHE];
static int fits(const Frame *f,int t,int cap,int width_mode){
    unsigned int h=314159u+f->count+37u*f->guards.n+139u*f->width;
    for(int j=0;j<f->count;j++){
        Fan a=f->fan[j];
        h=65599u*h+a.base+101u*a.split+202u*a.slack+1009u*a.sides+7919u*a.share;
    }
    h=h*2654435761u;
    Record *r=cache+(h>>(32-17));
    if(r->w==f->width && r->g==f->guards.n && r->n==f->count && r->t==t+1 &&
        !memcmp(r->a,f->fan,f->count*sizeof(Fan)))return r->result;
    r->w=f->width; r->g=f->guards.n; r->n=f->count; r->t=t+1;
    memcpy(r->a,f->fan,f->count*sizeof(Fan));
    return r->result=fitdp(f,t,cap,width_mode);
}

"""+s[s.index("static void fans("):]
s=s.replace("    int mult=6/", "    if(t==10 && serial++%jobs!=job)return;\n    int mult=6/")
s=s.replace("    symmetry=argc==5;", """    symmetry=argc==5;
    jobs=getenv("JOBS")?atoi(getenv("JOBS")):1; job=getenv("JOB")?atoi(getenv("JOB")):0;
    assert(job>=0 && job<jobs);""")
s=s.replace("assert(10<=bound","assert(extra==0);assert(10<=bound")
s=s.replace('printf("closed budget',
    'printf("job %d of %d prefixes %lld ",job,jobs,serial); printf("closed budget')
assert sha256(s.encode()).hexdigest()=="d4bcf81f41eafc88f5aae4f5109cc47a6f2b3721002f52693ba64111ce8bb96d"
Path("branch.c").write_bytes(s.encode())
```

### combine.py

```python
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
```

## An enclosure bound and a second replay

For a legal play, let $P_t$ be the least boundary size of a finite connected enclosure of the sites burned through $t$, avoiding all guards exposed through $t$. An exposed guard is one adjacent to a site burned through $t-1$. The waves in the enclosure through time $t$ are the actual waves by induction. Indeed every old guard encountered by that time is excluded and all actual burns are included. Thus its deadlines meet the ordinary budget through $t$.

The 200-guard exclusion implies $P_t\ge t+2$ for $0\le t\le199$. Otherwise the enclosure's at most $t+1$ guards satisfy all deadlines since turns after $t$ have at least that much capacity.

We also obtain $P_t\ge t+3$ for $0\le t\le178$ by testing the exceptional-turn relaxation of npnelson. For this second test assume a connected region with $k\le180$ boundary guards satisfies the ordinary cumulative budget only through turn $k-2$. At turn $k-1$ it can require one extra guard. This relaxation still allows the same minimizing and normalization argument because reducing $k$ only shortens the required horizon, and for fixed $k$ the exchanges never increase any cumulative count. Ruling it out proves the stronger enclosure bound, since $P_t\le t+2$ would give such a region with $k\le t+2\le180$.

For a subset transition write $d_0=2(L-t)-1+\delta_j$. If the actual depth $d$ is below $d_0$, our count lower bound already exceeds $t+d$. This is possible only at $t+d=k-1$ and with $d\ge d_0-2$, by replacing the budget in the same inequality by $t+d+1$. Thus test both exceptional depths $d_0-2,d_0-1$, subject to $d\ge l_S$ and the cap $k=t+d+1$. All $k$ guards must already have been counted. At this fixed depth we check the total width and per-axis tests, and greedily append remaining families that could require no new guards. Specifically, subtract from each family's $|U|+q(d)-b$ its number of potential overlaps with the processed subset. If the result is nonpositive the family can be appended in the relaxation. This can only help other families. Actual later depths are at least $d$, so a valid continuation must pass. Any such exceptional completion keeps the prefix alive. A violation in the actual play that the relaxed count fails to detect is harmless, since the ordinary lower-bound recurrence still holds whenever $d\ge d_0$.

Before generating the next wave we need $t+1\le k-2$. If the current width account is at most $t+2$, we repeat the full test with the cap reduced to $t+2$, bypassing the cache. Any survivor stops the program as unresolved. Thus progressing to another wave is safe. The coupled program also tracks the ordinary test on the same search tree, counting a node toward the ordinary run only if all its predecessors passed the ordinary test.

After the ordinary replay, save the next two Python blocks as `special.py` and `combine_extra.py`. To repeat the second calculation use

```sh
python3 special.py
gcc -std=c11 -O3 -Wall -Wextra -march=native both.c -o both
mkdir -p both180
export JOBS=12
seq 0 11 | xargs -n1 -P4 bash -c 'JOB=$0 ./both 180 1 -1 sym > both180/$0.txt'
python3 combine_extra.py
```

### Second calculation

```text
15502 symmetry representatives at depth 10.
depth     exceptional visits     retained     ordinary visits    retained
0 1 1 1 1
1 4 4 4 4
2 13 13 13 13
3 49 49 49 49
4 130 130 130 130
5 391 391 391 391
6 1186 1186 1186 1186
7 4111 3844 4111 3844
8 13339 10603 13339 10603
9 38743 25927 38743 25927
10 92878 53202 92878 53202
11 202770 104136 202770 104136
12 390939 192453 390939 192453
13 735654 351615 735654 351603
14 1259175 614007 1259139 614001
15 2161392 1050270 2161344 1050114
16 3409644 1658466 3409314 1658352
17 5274630 2570811 5274294 2564793
18 7612242 3815484 7589466 3801108
19 11163171 5495676 11105775 5417013
20 15257049 7546767 15020487 7401744
21 20931225 10076796 20474772 9602700
22 26699994 12955164 25407474 12246324
23 34836750 15885510 32553624 14636730
24 40502958 18814614 37412466 17074020
25 49341168 21454212 44086398 19140006
26 53054940 23403570 47735040 20268018
27 60131976 24509772 50864406 20973498
28 58854594 23883390 51595254 19745184
29 60172368 21799902 47377488 17822460
30 51249924 17785116 43932972 13785522
31 42904488 12269202 30297264 9021948
32 27982968 6708564 23079240 4810086
33 15809712 3051570 9740232 2264760
34 6940908 1212996 5863728 822504
35 2727258 361128 1505352 250872
36 794514 95820 658854 60624
37 206190 18060 98568 11286
38 38382 2724 30624 1578
39 5718 354 2268 132
40 834 18 384 18
41 42 0 42 0
Totals 600804422 237783517 520016477 205788937
```

### special.py

```python
from pathlib import Path
s=Path('branch.c').read_text()
s=s.replace('static long long visits[DEP]', 'static long long comp[DEP],secondary[DEP]; static int prior[DEP];\nstatic long long visits[DEP]')
s=s.replace('static int fitdp(', '''// If any deadline exceeds the ordinary budget, all guards are spent.
// Each remaining family must then add no further distinct guard.
static int done_exception(const Frame *f,int m,int d,int width,int cap) {
    if(width>cap)return 0;
    int rem=((1<<f->count)-1)^m;
    for(int z=rem;z;z&=z-1){
        Fan a=f->fan[__builtin_ctz(z)];
        int dw=mx(0,(d-a.split)/2-a.slack);
        width+=dw;
        if(width>cap || 2*(a.sides+dw+1)>cap ||
             a.base+(d+a.split)/2>__builtin_popcount((unsigned)a.share))return 0;
    }
    while(rem){
        int old=rem;
        for(int z=rem;z;z&=z-1){
            int j=__builtin_ctz(z);
            Fan a=f->fan[j];
            if(a.base+(d+a.split)/2<=__builtin_popcount((unsigned)(a.share & ~rem)))
                rem &= ~(1<<j);
        }
        if(old==rem)return 0;
    }
    return 1;
}
static int fitdp(''')
s=s.replace('    mincost[0]=','    int exceptional=0;\n    mincost[0]=')
s=s.replace('            int depth=mx(mindepth[prev],2*(L-t)-1+a.split);','''            int d0=2*(L-t)-1+a.split;
            if(!exceptional && d0>mindepth[prev] && t+d0-1<=cap){
                for(int d=mx(d0-2,mindepth[prev]);d<d0;d++){
                    int K=t+d+1;
                    if(K>cap || mincost[prev]>K)continue;
                    int add=mx(0,(d-a.split)/2-a.slack);
                    if(2*(a.sides+1+add)>K)continue;
                    if(done_exception(f,mask,d,minwidth[prev]+add,K))exceptional=2;
                }
            }
            int depth=mx(mindepth[prev],d0);''')
s=s.replace('    return mincost[M-1]<=cap;', '    return (mincost[M-1]<=cap)|exceptional;')
i=s.index('    if(!fits(f,t,bound,mode))')
j=s.index('    f->pool.n=',i)
s=s[:i]+'''    int ok=fits(f,t,bound,mode);
    if(prior[t])comp[t]+=mult;
    if(!ok)return;
    kept[t]+=mult;
    prior[t+1]=prior[t] && (ok&1);
    if(prior[t+1])secondary[t]+=mult;
    if(f->width<=t+2 && fitdp(f,t,t+2,mode)){
        printf("unresolved exceptional turn at %d\\n",t);
        exit(3);
    }
'''+s[j:]
s=s.replace('    search(0);','    prior[0]=1; search(0);')
s=s.replace('        printf("%d %lld %lld %lld\\n",t,visits[t],kept[t],rejected[t]);','''        printf("%d %lld %lld %lld %lld\\n",t,visits[t],kept[t],comp[t],secondary[t]);''')
s=s.replace('    assert(extra==0);','    assert(extra==-1 && mode==1);')
Path('both.c').write_text(s)
```

### combine_extra.py

```python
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
```
