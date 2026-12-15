# The disconnected cases at both record thresholds

This is an independent Python replay of the geometric reduction. It also verifies both published walks. Every numerical result below can be checked by running `python3 -I verify_splits.py`. The program needs only Python 3.10 or newer. On this machine it completed in under 20 seconds with a 2 GiB virtual-memory cap.

## Half-perimeter

Let H denote the set of H sites. Mark a P between two consecutive chain H neighbors as Q, and put K = H ∪ Q. For a finite set S of square-lattice cells write p(S) for half its number of exposed sides. Then p(S) = 2|S| − e(S), where e(S) is its number of internal undirected edges. Each sequence has 39 bonded HH edges. Thus p(H) is 71 − C for S100a and 73 − C for S100b, with C the nonbonded contact count. A strict improvement in either sequence requires p(H) ≤ 22.

Each Q has at least two H neighbors. Inside any connected component of K, adding its Q sites to its H portion cannot increase p. Components are defined by side adjacency, so the half-perimeters of the H portions add to p(H). The H and K bounding boxes coincide for each component because a Q on an extreme row or column must have an H neighbor in that same line. An H-free line inside a connected component contains a Q with H neighbors in both transverse directions. Thus H-free rows never occur consecutively.

Any finite set of half-perimeter p has area at most floor(p²/4). For a connected set, each occupied row and column contributes at least one run. The sum of bounding-box dimensions is at most p, which gives the area inequality. For a union, sum over components and use the square of the sum.

## Cutting off one component

Every consecutive block of H or Q lies entirely in one component. Both sequences have 64 marked sites and their shortest block has size two. If K is disconnected, choose a component of minimum half-perimeter d. Then 3 ≤ d ≤ 11. Its complement within K has H half-perimeter at most t = 22 − d. The script enumerates every proper, nonempty block subset and identifies equivalent summaries by H count, Q count and required boundary H count. An H is required on the boundary when its bonded neighbors include P in the original sequence. It retains exactly 93 summaries satisfying the area inequalities, counted over both sequences and all d.

Translate the remaining component boxes to consecutive disjoint x intervals and consecutive disjoint y intervals in the same order. Distinct boxes have no side adjacency. Each H retains its degree and each Q remains a candidate. Extra candidate sites only relax this stage. After exchanging axes if necessary the resulting width is at most floor(t/2), and the packing still has no consecutive H-free rows.

## Suffix optimization

For an H mask y following x, charge the horizontal runs of y and the newly appearing vertical positions y minus x. This counts each run in both directions once. After k occupied cells in the last row, d remaining cost units and j further nonempty rows allow no more than d − j new vertical runs. The resulting maximum area bound justifies the early exit in `feasible`.

A candidate X is a non-H cell with at least two adjacent H sites. The current row has three known neighboring directions. An X with two known H neighbors is credited immediately. The pending mask records non-H cells with one known H neighbor and H cells with all three known neighbors occupied. Each next row completes any remaining X and four-neighbor interiors. No site is counted twice. The terminal row needs no further credits.

For each requested candidate count from zero through nine, `costs` computes the minimum number of additional interiors by considering every admissible next row. Taking the minimum of the added interiors and residual cost across those choices implements induction on the remaining rows. The sentinel 64 exceeds the H count. Reflection in a fixed strip preserves the recurrence and only changes the coordinate frame for cache lookups. A state with n H, q Q and b required boundary H needs at least q candidates and at most n − b interiors. Only three summaries survive this test. The remaining sets are connected in each. Indeed, in the two t = 19 cases the unique two-site block has been removed, so a further split has area at most 4 + 56 = 60, less than the required 62. In the t = 18 case a further split has area at most 2 + 56 = 58, less than 60. The respective minimum half-perimeters of a second component are four and three.

## Local obstructions in the three remaining sets

Every selected candidate of H-degree two must use both of its H neighbors along the chain. Neither sequence has an HPHPH substring, so no H bonds to two Q. Each H adjacent to two or more degree-two candidates needs an omitted candidate. Each omission can resolve at most two such conflicts. This excludes a layout if there are more than 2(|X| − q) conflicting H.

An H with exactly three H neighbors has only one possible neighboring P. If three or four such H share that possible site, at least one or two respectively must be H indices with no bonded P. These groups are disjoint. The required exceptions plus all four-neighbor interiors cannot exceed the number n − b of H indices with no bonded P. The finite masks use two guard columns. Centers outside the H box cannot have three H neighbors.

| Sequence | t | H | Q | Required boundary | Enumerated | Rejected by conflicts | Rejected by shared site |
|---|---:|---:|---:|---:|---:|---:|---:|
| S100a | 19 | 53 | 9 | 26 | 1,234,316 | 1,213,310 | 21,006 |
| S100a | 18 | 52 | 8 | 25 | 1,576 | 1,576 | 0 |
| S100b | 19 | 54 | 8 | 28 | 288 | 288 | 0 |

The enumeration uses the same suffix recurrence and expands all qualifying transitions in the original orientation. It follows that every record improvement in either sequence requires a connected K. This statement alone leaves the connected case open.
