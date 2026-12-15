# S100a at 49 contacts in boxes of width at most ten

This is a source review of the original width-ten search and a set of positive controls. It does not certify completion of a scan. The files reviewed are in [the pinned benchmark package](https://github.com/bigdog69-lab/left-to-solve-biology/tree/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers). The arguments here refer to the version of each file identified at the end.

## Scope of the remaining case

Let H be the 55 sites occupied by H residues. The 39 H–H chain edges are always present, so the half-perimeter of H is twice its size minus its number of internal edges, or 71 − C for C contacts. Thus a fold scoring 49 has half-perimeter 22.

Mark the nine singleton P sites between H residues as Q. Adding Q to H gives K. Each Q has at least two H neighbors. This preserves the bounding box and cannot increase the half-perimeter. The separate [disconnected-set argument](https://github.com/bigdog69-lab/left-to-solve-biology/blob/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers/docs/disconnected.md) leaves only connected K. A connected set occupies every row and column of its box. Its half-perimeter is the sum of the numbers of horizontal and vertical runs, so its width w and height n satisfy w + n ≤ 22. Choose w ≤ n. The possibility w = 11 requires an 11 × 11 box, covered separately in both phases. The present scanner also skips p(H) < 22, which relies on the previous S100a budget-21 scan.

An internal H-free row contains Q because K is connected. Since each Q in such a row needs two H neighbors, both adjacent rows contain H. No two consecutive rows are H-free. The endpoints of the row list contain H. The number of nonempty rows plus the number of nonempty blocks of rows is at most p(H), since each new block starts a vertical run. Thus n ≤ 21.

## Row generation in narrow.cpp

Use the arguments `1 22` with the default width ten. The cost of a new H row y following x is its horizontal run count plus the population of y outside x. Each run is charged exactly once. If k cells in the previous row are occupied and the remaining budget is d, any continuation with j nonempty rows uses at least j units for horizontal runs. At most d − j new vertical runs can start, so every future row contains at most min(10, k + d − j) cells. Maximizing j times this bound gives the `area` cutoff. It is monotone in k and d. This justifies stopping a list sorted by decreasing new-row population or increasing cost when even the upper bound cannot reach the requested H count.

When y enters, its horizontal neighbors and predecessors determine the non-H cells with at least two known H neighbors. These cells are counted in `ready`. The frontier t retains a non-H cell with exactly one known neighbor or an H with all three known neighbors occupied by H. At the next step, given previous row x and next row y, the extra Q candidates are `t & ~x & y`, and the newly confirmed H interiors are `t & x & y`. These are the only cases whose status can change. Every actual Q is in the box. The uncolored recursion minimizes interiors subject to a lower bound on Q candidates. The impossible value 63 exceeds the total H count. A budget too small for this minimum cannot produce a fold.

Odd sequence positions include 28 H, four Q and 13 H with no P chain neighbor. Even positions include 27 H, five Q and 14 H with no P chain neighbor. Every H interior is in the latter type of H on its own color. The colored recursion enforces these H counts, Q lower bounds and interior upper bounds. An update to the previous row uses the opposite column parity from an update to the current row. A step to the next row swaps colors. A horizontal reflection across the ten columns swaps them again. The bit on each graph edge records that reflection. A terminal edge with no H remaining is admitted only when residual Q requirements have already passed the zero-H feasibility test.

For this build, there are 33,354 frontier states and the largest uncolored index is 2,109,203, below 2²². It is allocated last at the root. The five fields packed below it use 5, 3, 3, 4 and 4 bits respectively. This produces a positive key of at most 41 bits, leaving 23 bits for the result in the cache. Larger results are left uncached. The cache compares the full key. The node interning table checks every row, reflection bit and child identifier in a proposed match. Overwriting an entry can cause recomputation. It cannot identify different continuation lists. At most 1,024 outgoing rows are possible at a node. The row and quota bounds keep the array indices within range.

## Phase, symmetry and skipping in scan49.cpp

Normalize each orientation at its top and left H extrema. The generator assigns the 28 odd-index H sites to the class x + y even. For w < 10, horizontal translations by zero and one both fit. Exactly one places the odd indices in that class. Choose the lexicographically smallest normalized list of row integers among its horizontal and vertical reflections and their product. It passes the first-row comparisons and every tie comparison. For a square of side less than ten, take the minimum over all eight symmetries. Its first row is also no larger than the left column read from the top as the low bit. The extra transpose test is therefore safe.

If w = 10 there is only offset zero. Horizontal reflection changes phase, so one of the two orientations has the required phase. When n is odd, vertical reflection preserves phase. When n is even, rotation by 180 degrees preserves phase. Choose the smaller top row in that pair. These are precisely the two comparisons used by the full-width branch.

For each continuation node, `bounds` computes the union and intersection of its suffix column masks and the maximum suffix height. The children precede the parent. A reflected child contributes its reflected masks. Combining these bounds with the actual prefix and cumulative reflection gives an upper mask `may` and a lower mask `must`. A valid offset requires one of the first two columns in `may`. The span of `must` cannot exceed the maximum possible height because w ≤ n. Rejections on these grounds account for the entire suffix path count. The other branches descend through every outgoing edge. The graph contains layouts with p(H) ≤ 22. The explicit row-cost recomputation at a leaf selects the p(H) = 22 layer after canonicalization.

## General Q geometry in exactA.h

The earlier [11 × 11 filter review](https://github.com/bigdog69-lab/left-to-solve-biology/blob/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers/docs/wide-filters.md) gives a sequence-by-sequence justification for tests 5–26 and the domain table. In a narrower box K need not fill its row and column spans. The general filter removes the restrictions that all Q candidates have degree two, that Q must be isolated, and that straight gaps force Q. The following argument covers the changes from `exact.h`.

* X contains all non-H sites with at least two H neighbors, or the proposed nine Q at a fixed-set leaf. The mask E denotes odd **sequence** indices. I contains H interiors, B contains the remaining H and R contains H of H-degree three. A plain H has no P chain neighbor, including H100. Subtracting the interiors from the two plain quotas leaves `sa` and `sb` boundary allowances.
* Each R has only one possible non-H neighbor. Group the R sites by this neighbor. In a group of k, at most two R sites can bond to the common cell. At least max(0, k − 2) must be plain. These groups are disjoint on R. Charging one for a triple and two for a quadruple on the opposite color gives precisely `da` and `db`. A negative balance is impossible.
* With zero balance on a color, every group on that color must realize the minimum plain charge. Its common cell must then bond to min(k, 2) of its R sites. An H of degree at most two cannot use the cell as Q if k ≥ 2, or as ordinary P if k ≥ 1. Ordinary P can have only one H chain neighbor. These are the exclusions in `qlow` and `plow`. R itself remains eligible to bond to Q. Hence N contains all ten odd and eight even Q-bonded H.
* Only X sites of H-degree **two** belong to F. If such a site is chosen, both its H neighbors must bond to it. The sequence has no Q–H–Q. Each H adjacent to at least two F therefore needs an omission on the opposite color. Omitting one F resolves at most two such conflicts. Test 3 uses that upper bound. The same reasoning rejects a fixed nine-site set if two of its degree-two Q share an H. A Q of higher degree need not bond to every adjacent H.
* An X color with exactly its quota is forced. The H adjacent to a forced F must be Q-bonded. If N has exactly its quota on a color, it too consists of compulsory Q-bonded sites on that color. These facts justify `must`. The remaining masks cover the actual roles. U covers H7, H86 and H97, each needing both Q and an ordinary P that touches another ordinary P. The P role covers H10, H16, H27, H32, H33, H36, H65, H77, H83 and H90. Lower-degree members need the more restrictive ordinary-P neighbor allowed by `plow`. Plain H and this P role both exclude `must`. The sequence support checks from test 5 onward are unchanged.
* The relaxed domain checks represent H in columns 2 through 11 and use 32 cyclic rows. Keep these columns, map columns at most 1 to 0 or 1 of matching parity and columns at least 12 to 12 or 13 of matching parity. This preserves grid edges and all immediate neighbors of H. Every Q lies inside the H box. An internal ordinary-P stretch has at most eleven sites and therefore can extend at most six rows beyond either side of the box before returning to H. The unused rows prevent a projected exterior site from aliasing H or Q. Repetitions on a projected long P stretch are allowed. Distinct-neighbor checks at H and Q retain their true neighbors. The four explicit bridge sites in the later filter are all immediate H neighbors.
* A singleton domain requires its site. An obligatory site supported at only one index requires that index. These removals preserve every real assignment. The union of the nine Q domains thus contains all actual Q. If the surplus exceeds five the filter accepts immediately. Otherwise `allq` enumerates omissions from nonmandatory sites, in increasing bit order within each color. Omitting the complement of the actual Q is among these choices. At that leaf the degree-two conflict test passes and `initial` reruns the same necessary tests with the true nine-site set.

## Placement and positive controls

The unchanged `m6new.h` role and domain tests use only sequence constraints, the plain budgets and forced degree-two sites. Equal-size domain unions reserve their sites. The branching loop tries all bits of the selected domain until success and returns the parent's masks on success. It cannot restrict subsequent placement to the first successful child. The 68 retained sites consist of 55 H, nine Q and four explicit bridge P. In `v6.h` their domain lookups use row y modulo 32 and column x + 2. Starts, unit neighbors, avoidance of occupied sites, Manhattan distance bounds and the plain quotas all preserve the actual assignment. The lists of starting H positions cannot exceed 55 sites. The number of candidate Q sites cannot exceed 22 because each touches at least two of the 44 boundary edges. Both fit the 56-entry lists. With those sites fixed, the backward gap search tries every unoccupied neighbor capable of reaching the other endpoint in time. Its 37 × 46 grid with margin 12 accommodates the longest eleven-site gap. See also the prior [placement review](https://github.com/bigdog69-lab/left-to-solve-biology/blob/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers/docs/placement.md).

Run from the benchmark root on an AVX-512 capable host with assertions enabled.

```bash
g++ -O3 -march=native -std=c++17 round2/controls.cpp -o round2/controls
gzip -dc tests/walk.txt.gz | round2/controls
```

The harness checks self-avoidance, recomputes contacts, tries all eight orientations that fit the strip and offsets zero and one when available, and checks preservation of the true nine Q sites both before and after fixing them. It also checks all 68 real placements against the final domain, role, start, distance and budget restrictions, and calls the gap solver with those 68 sites fixed. This isolates the support tests from the cost of unrestricted depth-first search.

| Control | Observed |
|---|---:|
| Input walks | 22,788 |
| Eligible orientation and offset cases | 154,060 |
| Distinct H masks | 24,600 |
| Cases containing a Q of H-degree at least three | 54,752 |
| Cases containing side-adjacent Q | 143,940 |
| Cases entering the exact Q subset search | 145,064 |
| Maximum recomputed score in tested cases | 48 |
| Failed assertions | 0 |

These controls exercise geometry that the square-case filter would exclude. They cannot by themselves exclude a 49-contact fold.

## Replay accounting

For the original generator and scanner, use `-DAFILT` on the scanner, keep assertions enabled and leave `BF_RECORD` undefined. On the reviewed build `dag1-22-10` has SHA-256 `e074fbc433adaf621f0cc2ecff660a70a0a18c0b5bda761d08a8b9a3c9f4c19b`. Its root represents 446,006,231,418 paths including smaller perimeters. Removing the prior budget-21 total of 11,812,478,024 gives 434,193,753,394 paths at p(H) = 22 before symmetry tests.

The original scanner splits at fewer than 20,000,000 suffix paths and shuffles the resulting 2,797,363 jobs with seed 1987. A full replay must account for all 446,006,231,418 paths, including subtrees skipped by a necessary bound, and have zero successful placements. For a sharded run retain the same graph bytes and job numbering across all shards. Rebuilding with a different library can change equal-population row order. The two optional scanner arguments denote a zero-based half-open interval. Record the actual endpoints externally, require successful process exit, check each final completed count against its interval length, verify disjoint contiguous coverage from zero to 2,797,363, and sum the path counts. A partial OpenMP progress count does not identify a completed prefix. A full one-process run additionally checks the global sum internally. A shard checks only its per-job path sums. Silence on standard output alone cannot certify completion.

### Independent interval check

The companion reader `round2/audit_shards.cpp` reconstructs job sizes directly from the graph without running the scanner or its filters. It visits the ordered child lists only until reaching the job boundary and independently repeats the seeded shuffle on job sizes. It checks the expected sum for **each** completed interval, disjointness, coverage, zero recorded successful placements and the global total. Use complete logs with both standard output and standard error captured. The filenames should end in `-start-end.log` with integer endpoints.

```bash
g++ -std=c++17 -O2 round2/audit_shards.cpp -o round2/audit_shards
round2/audit_shards round2/logs/fast-*.log
```

Pass only logs of the width-ten budget-22 scan. Status 0 indicates complete accounting, 2 indicates gaps and 1 indicates an error such as a truncated log, overlapping interval or path mismatch. This check cannot establish which program generated a log or whether a filter is sound.

## Source identifiers

| File | SHA-256 |
|---|---|
| `followup/narrow.cpp` | `d4274ca0a9feace2b2ddd0e65370393f58fc0fbc7399838dd6af5284f3f7d88f` |
| `followup/scan49.cpp` | `a4778ca6d0a90188b387d3141f9f9aac43278a28000004f74986ff95a9d9ad9c` |
| `followup/exactA.h` | `5ce8e7bdfa948ffc2f892ddbbdd1a69bb8b5a571ec995bf6a8e9759508eeaa93` |
| `ref/extra/exact.h` | `65991f8c74516c07363979f902d753a745840cb4404b07e483db9f55b4dd47bd` |
| `ref/extra/m6new.h` | `ad1d6d43c9a6406ddfca8b487bce5dc4536ebb6a8b2fa8f913b24ca9772ddb10` |
| `ref/extra/v6.h` | `2765729eb5aa35ba15a6af9acb8e96ba6e0d45e63469e0d805668a1d45a5deca` |
| `tests/walk.txt.gz` | `66af3a3d748b778280e70f0112bc11584b3124e7f31f84ad005884428dca0e74` |
