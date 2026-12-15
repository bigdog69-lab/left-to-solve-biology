# Review of the S100 row graphs and scanners

I found no unsound exclusion in the frozen row generators or in their
corresponding scanner geometry, symmetry and path accounting. This review
covers the generators, serialized graphs and traversal up to the call to
the first sequence-specific filter. The headers implementing the filters
and chain placement need their own review. A successful graph check alone
does not prove absence of a fold.

## Scope and checks

The correspondence uses the following builds. Keep assertions enabled.
The three scanners read their thread count from the third argument.
For a full scan, omit the optional job interval. If splitting a run,
use disjoint intervals covering every job and the same executable with
the same input graph throughout. The files use native binary layout.

| Generator | Scanner, with T positive threads | Total paths | Graph entries including sentinels | Arcs | Max outdegree | Row range |
|---|---|---:|---:|---:|---:|---:|
| dag 1 21 | both 1 21 T, compiled with -DAFILT | 11,812,478,024 | 818,799 | 11,250,255 | 884 | 7–15 |
| dag 0 22 | fast 0 22 T | 179,308,362,334 | 2,209,979 | 51,629,392 | 994 | 7–17 |
| wide 0 22 | scanwide 0 22 T, both files compiled with -DWIDTH=11 | 98,939,939,182 | 1,115,792 | 16,229,185 | 282 | 6–17 |

I ran the independent reader in validate_graph.cpp on all three generated DAGs.
For every node it checked the offsets, strict topological ordering,
unique row per outgoing arc, reflection-bit bounds, exact sum of child
multiplicities using a 128-bit accumulator, consistent H population and
checkerboard split across every child, nonempty last row, no consecutive
empty rows, and length bounds. Each root also has nonempty first row,
the required H population and 28 H on its first checkerboard phase.
These checks validate the encoded graphs and counts. They do not alone
validate the generator's coverage, which is addressed below.

## Row recurrence and memoization

Row masks use the least significant bit for the first column. Starting at
the zero row, the transition to y costs the run count of y plus the
population of y outside the preceding row x. This counts each horizontal
and vertical run once. Over a complete layout, the sum is p(H). No
initial empty row is permitted. There is no terminal empty row. A real
connected K has no adjacent H-free rows, since a Q in a row devoid of H
must have H immediately above and below. The zero transition has zero
cost, but the next row is nonempty, so there is no recursion cycle. Each
nonempty row pays one plus an extra unit when following a zero row,
including the first. Hence all generated paths have at most P−1 rows
even in the relaxed search, which fits the 24-element work array.

With k H in the current row and d units left, j future nonempty rows
consume at least j horizontal runs. Every such row contains at most
min(W,k+d−j) sites. The maximum future area over j is monotone in k and d.
This justifies both early exits in each(), including the one relying on
descending order of popcount within a cost group.

The pending mask t is the disjoint union of H which have three known H
neighbors and non-H which have exactly one. In the next row y,
t & x & y contributes completed interiors. The other part t & ~x & y
contributes new candidate sites in row x. Non-H sites of y with at least
two known H neighbors are counted immediately as ready and never enter
the pending mask. At termination, no further candidate or interior can
be completed. No X is outside the H box. The table minimizes further
interiors at each requested candidate threshold. Its 63 sentinel exceeds
all possible interior counts, and every addition and minimum is promoted
to int before storage. Rejecting a suffix whose minimum exceeds the sum
of the remaining color allowances is safe.

The row reflection canonicalizes only the next pending state. The stored
row is still in the parent's frame and the reflection bit applies to the
child. In the colored recursion h counts the remaining H whose checkerboard
color agrees with even columns of the incoming row. Late charges use
the opposite parity. Moving down a row swaps phases, and reflection swaps
them a second time exactly for an even strip width. The child capacities
and h update follow that rule. At zero remaining H the incoming edge
has already enforced a zero residual H count and zero total candidate
deficit through the terminal suffix test. The initial phase uses H counts
28/27 for A or 28/28 for B, Q counts 4/5 or 4/4 and interior limits
13/14 or 13/13.

All reachable uncolored state triples have a unique table id. The
root is allocated last. The observed maxima were 1,168,505, 1,980,755,
and 417,325 in table order, all below 2²¹ as asserted. The colored fields
use 5, 3, 3, 4, 4 bits and have respective maxima 28, 5, 5, 14, 14.
Together with the uncolored id this gives a key of at most 40 bits.
The stored result consumes the remaining 24 bits. A result that does not
fit is left uncached. Empty words cannot match because the ids are
positive. Lookup tests the full key. Hash collisions, probe limits and
replacement can cause recomputation, but no wrong hit. The interning
table also compares the complete ordered arc lists including reflection
bits and child ids before reuse. In particular, the hash and path count
alone never establish equivalence. Overwriting a hash slot cannot remove
any node from the actual vectors.

The observed uncolored pair counts were 33,354 for width ten and 7,749
for width eleven. The flattened indices and the observed arc indices
fit signed 32-bit arithmetic. A transition uses at most one arc per row,
and at most 2W cost units, within the allocated arrays. All serialized
path counts fit signed 64 bits as independently checked.

## Symmetry and subtree pruning

A real connected K can be turned so the H box width w is at most its
height n. K has the same extremes as H, so w+n ≤ P. For B the two
checkerboard phases have equal capacities. Left-aligning and selecting
the lexicographically least normalized board under horizontal and vertical
reflections therefore preserves an admitted orientation. For A with
w < 10, every normalized reflection admits a horizontal offset 0 or 1
placing its majority H color on the required phase. The comparisons
normalize by that offset. For A with w = 10, horizontal reflection
can first supply the correct phase. Vertical reflection alone preserves
it when n is odd. When n is even, vertical and horizontal reflection
together preserve it. The two first-row tests in this case therefore
always keep at least one of the admissible orientations. Ties are safe.

For B, sub.all and sub.any are respectively the intersection and union
of occupied-column masks over complete suffixes, computed in the local
frame by child-first traversal. sub.height is a maximum. The accumulated
reflection flag applies to those suffix masks and to each next row before
the child reflection bit is toggled. A canonical board is left aligned,
so its width is at least the bit length of must and at most the bit
length of may. The minimum width admitting the top row under horizontal
reflection is minw, computed by exhaustive testing starting at the top
row's bit length. Hence the extra lower bound and the maximum-height
test are safe. The first row is nonzero before these tests, so the
leading-zero primitives have nonzero arguments. Jobs partition a tree
of prefixes. A pruned subtree contributes its exact precomputed path
count to accounting, with per-job and full-run assertions.

## Width eleven

The extra B branch is needed only for an 11 by 11 box. Then p(K) must be
22, since the row and column run lower bound is 22 and p(K) ≤ p(H) ≤ 22.
Equality forces every K row and column to be an interval. Adding all Q
to H changes p by the negative sum of their excess H degrees over two
and the negative number of Q-Q edges. Each Q therefore has precisely
two H neighbors and no Q neighbor.

Every internal horizontal H gap is consequently one Q with H on both
sides. The two H must be its chain neighbors. Adjacent gaps are
impossible, and gaps at distance two would force QHQ, absent from B.
A horizontal gap permits no K in the same column immediately above or
below. Since that K column is an interval it permits no other K anywhere
in the column. These are the generator's gap tests and the scanner's
void-column test. The vertical analogue implies any internal vertical
gap is a single Q alone in its K row. Therefore H occupancy in a column
is consecutive after skipping H-free rows. This proves the scanner's
seen/prev test even when it skips a zero row.

The suffix-length mask is computed by shifting each child's attainable
lengths by one and unioning. Dropping lengths above 11 cannot hurt an
exact target of 11. A full-width box must be able to attain both extreme
columns, as tested using the union of possible suffix columns. The
width-ten B branch separately covers every narrower orientation.

## Reviewed source hashes

```
9c3daa6b85ae6136e1142cbf1bfa913f5ee4553ceca456f3f55ffb891526edc1  dag.cpp
898d294e886b51c8a2198d743c2d1f79f8ecead08d33f1fa25911c7fbd22ed4f  wide.cpp
ff68f0e8ce5bf6fd7762c6670232e8e1e5fa3dd2b340b4d3fac30dea844342c4  scanwide.cpp
4a0bb8de1ca67ca76755cbed6597caeba3ac3c1fb4f004a3e0422b2968209f3e  fast.cpp
521e43167da95ac3449e3ee95bbddf2aa191f0d9f9f02d04e516f4a944c19db3  both.cpp
```
