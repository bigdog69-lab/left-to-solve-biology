# Supplement for the S100a 11 × 11 case

This supplements the S100a filter audit. It assumes the H sites span eleven rows by eleven columns, their half-perimeter is at most 22, and K, the union of H with the nine actual Q centers, is side-connected. Disconnected K needs separate treatment. The claim here is that the additional rejection tests preserve every possible walk, up to the enumerated symmetries.

## Equality in the perimeter bound

Each Q has at least two H neighbors. Adding all Q changes half-perimeter by the sum over Q of two minus H-degree, minus the number of Q–Q side contacts. Every term is nonpositive. Connected K spans at least eleven rows and eleven columns, so the sum of its row and column run counts is at least 22. Equality follows throughout. Every K row and column is an interval, every Q has H-degree two, no Q sites touch, and the two H neighbors of each Q are its two chain neighbors.

A site outside K can have at most one K neighbor on each axis. Thus the set X of non-H sites with at least two H neighbors consists only of degree-two sites. No member of X can border an actual Q. An omitted X next to Q would have three K neighbors. A member of X between opposite H sites must be Q because K fills the interval. Such a straight Q is alone on its transverse K line. Two Q cannot share an H neighbor since the sequence has no QHQ. These facts justify the initial X reductions in `aw4.cpp` and `exact.h`.

## Row and symmetry tests

A gap inside an H row must consist of a single straight Q. Two gaps cannot be adjacent, be separated by one H, or have a K site in their column on another row. This gives the gap tests of `wide2.cpp` and the `seen` and `voidcol` tests of `aw4.cpp`. In a column, separation of two H by a missing H requires a vertical straight Q and therefore a wholly H-free intermediate row. Such a row is exactly one Q in K. The two bordering H rows overlap in precisely its column. Consecutive nonempty H rows must have H spans at distance at most one. Connectivity gives a K edge between those rows. If the edge uses a Q, it has a horizontal H neighbor since its own row is H-nonempty.

With `WIDTH=11`, both root color choices are needed. The two starts in `wide2.cpp` allocate 28 or 27 H to the first row's even-column checkerboard class, with Q quotas and interior budgets exchanged accordingly. Advancing one row swaps colors while reflection in eleven columns preserves them. The second root uses third argument 2 and the corresponding scanner uses `PHASE2` in its environment. In an odd square all eight square symmetries preserve checkerboard phase. The lexicographically least row vector in each orbit passes the top-row comparisons against the other sides, their reversals and all tie tests.

The continuation length masks collect possible suffix lengths through eleven. The corresponding potential column masks OR the new row with the reflected or unreflected child mask according to the edge. They therefore overestimate the columns achievable by any such continuation. Both outer columns are necessary. The unrestricted suffix union, intersection and maximum height bound any individual continuation in the same direction. At positive prefix length the first H row is nonempty. For a canonical prefix the first row fits width eleven and is no larger than its reversal, so the computed minimum possible width is at most eleven.

## Roles, masks and chain support

Use the sequence roles in the main audit. The preliminary `aw4.cpp` masks cover plain H, 7/86/97 in `low`, 56/57 in `d`, 9/26/37 in `np`, and all remaining Q-bonded H in `l`. Every ordinary-P-only H is next to another regular H, an np site or a plain H. Centers 8, 87, 98 border low. Every Q except 8 borders l, and 19 and 44 each border two l sites.

In `exact.h` the mask E denotes odd indices. The boundary budget and forced degree-two rules apply as in the main audit. When the remaining plain budget vanishes, a candidate touching two degree-three H on that color must bond to both and hence is Q. Its H neighbors cannot support another Q. If N has exactly the required ten odd or eight even sites, all its sites on that color are Q-bonded. The earlier copy `qlow` can enlarge N without excluding a true assignment.

The table `kind` matches all 100 sequence positions. Values −1, 0, 1, 2, 3 and 4 mean ordinary P, plain H including H100, Q, H with Q and H neighbors, ordinary-P-only H, and H with Q and ordinary P neighbors, respectively. The following supports explain the indexed refinements. A mask named H followed by a Q index denotes the Q itself.

| Tests | Required support |
|---|---|
| 5–9 | H17 and H89 are odd plain H between P-role and N-role sites. At least 2 − sa of them are interior. Their P-role neighbors are 16 and 90. Every Q except 8 borders L. Q19 and Q87 have an N neighbor next to one of the two middle sites. |
| 10–14 | Follow 83–90, then six ordinary P to 97–99. P85 is allowed by plow. Follow 7–10, five ordinary P to 16–19, then 25–27, four ordinary P to 32–33 and two to 36–38. H56 and H57 are adjacent D sites supported by Q55 and Q58 respectively. |
| 15–25 | Reversing these support checks preserves each indicated index. Every union needs at least as many sites as its distinct indices. The mask H43 covers both H43 and H45 next to Q44. Thus lnO covers 39, 43, 45, 59, 99 and lnE covers 18, 20, 24, 54, 88. |
| 26 | Three plain H connect 20 to 24 and three connect 39 to 43. |

## Exterior paths and exact Q branching

Long ordinary P runs may leave the 16-column mask. Preserve columns 2 through 12, project every column at most 1 to 0 or 1 of matching parity, and every column at least 13 to 13 or 14 of matching parity. Reduce rows modulo 32. This maps each lattice step to a valid mask step and fixes the one-cell fringe of H up to row indexing. These runs have at most eleven internal sites. The 21 unused rows therefore keep every projected exterior cell outside H and forced Q. Ordinary P sites may repeat in the relaxed walk tests. Distinct-neighbor tests are applied only at H or Q centers, whose actual neighbors stay distinct. This justifies `step`, the full forward and backward support scans, and the additional long-gap tests of `m6new.h`.

The occupancy checks in `exact.h` use only H and Q indices. An obligatory site with one supporting domain forces that index. Singleton domains consume their positions. The resulting Q union contains every actual Q. Above five surplus candidates the filter accepts immediately. Otherwise `allq` removes the exact surplus of each color from nonmandatory sites. The least-bit operation selects one bit from the first nonzero lane. Each recursion visits the remaining choices in increasing order on one color before proceeding to the other. The actual nine-site set is therefore among the leaves. Its H neighbors are disjoint and rerunning the tests with that set preserves the actual assignment.

In `m6new.h`, equal-size unions reserve all their sites for the corresponding indices. The 18 Q-bonded H and 10 ordinary-P-only H are disjoint. The nine Q and four explicit bridge sites require 13 distinct sites. The branch on a selected nonsingleton domain tries every bit. On success the returned masks are the parent's domains, so the first successful child cannot erase another valid choice. In `v6.h` the domain lookup uses row y modulo 32 and bit x + 2. The 68 retained indices all fit the one-cell fringe.

## Checks and limits

A positive-control harness verified that `m6new.h` retained all 68 true indexed sites for one representative of each of 51,772 distinct translated or oriented H boards. These controls do not exercise the tight 11 × 11 premise of `exact.h`. The tighter tests above rest on the perimeter equality argument. This review does not certify that both scans completed or that the underlying general row generator is exhaustive.

| Reviewed file | SHA-256 |
|---|---|
| `exact.h` | `65991f8c74516c07363979f902d753a745840cb4404b07e483db9f55b4dd47bd` |
| `aw4.cpp` | `6e3571e14207a671fbda4a35005b0ec76f39ead1f0228366de60a3487a12cbba` |
| `wide2.cpp` | `7c02eeda60c2f8ace1f19ebaa9164a420de69da56fbb9db4a42c9726d7023bb3` |
| `m6new.h` | `ad1d6d43c9a6406ddfca8b487bce5dc4536ebb6a8b2fa8f913b24ca9772ddb10` |
| `v6.h` | `2765729eb5aa35ba15a6af9acb8e96ba6e0d45e63469e0d805668a1d45a5deca` |
