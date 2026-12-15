# S100b on the square lattice

**Development candidate for the certified computation track.** The target interval [50,50] is for the maximum number of nonbonded H–H contacts. It corresponds to a minimum energy of −50. The search includes all 100 monomers. It does not establish an optimum for S100a or S85.

The current implementation exceeds the normal project budget of 600 seconds on one CPU with 2 GiB memory. A local timed trial expired with no result. The parallel development check divides the narrow branch into 144 disjoint parts. The interval in `claim.json` is the claim to reproduce. No project certification is claimed.

## Running the candidate

Use `python3 -I run.py` with assertions enabled, Python 3.12 and NumPy. No file besides the program is needed. There are no downloads, saved search tables, compilation steps, native helpers or worker processes. Local development used NumPy 2.3.5. The project pins 2.2.6. All numerical decisions use integer operations. Floating-point logarithms only group work for throughput. Group order has no effect on the cases covered.

A successful run prints the witness moves, stage counts and the final line `{"interval": ["50", "50"]}`. The program reaches that line only after all generators have been exhausted without finding an improvement. A candidate improvement aborts the computation with its board and walk. A timeout or any unsuccessful exit provides no interval. The graph digest is a diagnostic of arrays reconstructed from the input. It is never consulted to decide the result.

## Problem and credit

The benchmark is [hp-2d-square-benchmark-100mers](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers). The known scores are due to prior work, including [Lesh, Mitzenmacher and Whitesides](https://www.cs.mcgill.ca/~sue/papers/hp-model.pdf). Credit for the explicit walk string and earlier perimeter and row arguments goes to mrcoven94 in [#472](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/472) and [#564](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/564). The Python implementation and internal checks here were developed with OpenAI Codex.

## Outline

The score check expands 99 unit moves, checks that all 100 positions are distinct and counts unordered nonconsecutive H pairs at lattice distance one. The supplied walk attains 50. It remains to exclude 51 or more. The proof splits the marked set into disconnected and connected cases. For a connected set, use the shorter side as width. A box of width at most ten goes to `narrow_boards`. The sole wider possibility is an 11 × 11 square, handled by `square_boards`.

Each generator admits extra layouts, as it need only preserve a representative of every possible improvement. Whole-layout filters and an exact placement search test the remaining candidates. An orientation reduction always retains at least one representative because the two checkerboard colors have equal quotas and a reflected or rotated walk realizes the same contact count.

## Disconnected marked sets

For a finite set B of square-lattice cells let p(B) be half the number of exposed edges. It equals twice the population less the number of internal undirected edges. Write H for the H sites, and Q for the singleton P sites with an H immediately before and after in the sequence. S100b has 56 H, eight Q and 39 bonded HH pairs. If C counts nonbonded HH contacts, p(H) = 112 − 39 − C = 73 − C. An improvement implies p(H) ≤ 22.

Within each component of the union K of H and Q, adding Q to its H portion cannot increase the half-perimeter. Each Q has at least two H neighbors and lies in the H box. Every extreme row or column containing Q contains H as well. No two successive rows in a component's box can be devoid of H, since each Q in an H-free row needs H directly above and below. A connected component of half-perimeter d has bounding dimensions of sum at most d because each occupied line contributes at least one run. Thus its area is at most floor(d²/4). This area bound remains true for a union by summing over components and bounding the sum of squares by the square of the sum.

Each consecutive chain block of H and Q belongs wholly to one component. The shortest block has size two. If K is disconnected, select a component of minimum half-perimeter d. We have 3 ≤ d ≤ 11. The remaining components together have H half-perimeter at most t = 22 − d. `splits` tries every nonempty proper block subset. Its summaries count H, Q and H whose sequence positions require a bonded P. These last sites must be on the H boundary. Both selected and remaining sets must fit the corresponding area bounds, leaving 54 cases over all d.

Place the remaining component boxes in consecutive disjoint horizontal intervals and consecutive disjoint vertical intervals in the same order. No two boxes have adjacent sites. This preserves H degrees and Q candidacy. It may add other candidate sites, which only relaxes the test. After swapping axes if necessary the total width is at most floor(t/2), and there are no consecutive H-free rows.

The recurrence `strip` uses the row costs, pending neighbors and area bound explained for the narrow branch below. It minimizes the future count of surrounded H subject to each remaining demand for non-H cells with at least two H neighbors, ignoring color. A set with n H, q Q and b required boundary H needs at least q candidates and at most n − b surrounded H. Only one residual summary survives. It has t = 19, n = 54, q = 8 and b = 28. The two-site block has been removed. A further split could cover at most 4 + 56 = 60 of the 62 required sites since each remaining block has at least three sites and hence component half-perimeter at least four.

The search enumerates 288 qualifying row layouts for this residual case. A candidate with exactly two H neighbors must use both of them if chosen as a Q. No H can bond to two Q because the sequence contains no HPHPH. Consequently every H touching two or more degree-two candidates needs an omitted candidate, and an omission can resolve at most two conflicts. In each of the 288 layouts there are more than twice as many conflicts as omissions available. The disconnected case is exhausted.

## S100b connected layouts of width at most ten

The Python generator `narrow_boards` constructs row paths and yields
batches of H layouts that pass necessary tests. A column of a batch is
one layout, stored as 17 unsigned 16-bit row masks with bit zero at the
left and zero rows after the end. The other parts of the proof address
the disconnected case, the 11 × 11 square, the full-board tests and
placement of the chain. A row-path count by itself does not prove an
upper bound on the number of contacts.

### Reduction and row state

Let H be the set of 56 hydrophobic sites. Let Q consist of the eight
single P sites flanked by H in the sequence. An improvement over 50
contacts has at least 39 + 51 grid edges inside H, counting the 39 bonded
HH pairs. Its half-perimeter, twice the size of H minus its internal edge
count, is at most 22. Equivalently the half-perimeter counts the total
number of horizontal and vertical runs of H.

Each Q has at least two H neighbors. Adding all Q cannot increase the
half-perimeter or extend the H box. In the case considered here, H ∪ Q
is connected. Each row and column of its box is occupied, so the sum of
the dimensions is at most 22. Orient the shorter dimension horizontally.
This leaves the branch of width at most ten and the separate square
branch. An H-free row inside the box must contain a Q with an H directly
above and below. Consecutive H-free rows are impossible.

The initial row is the empty mask. A move from row x to row y pays the
number of runs in y plus the number of sites of y absent in x. This
charges each run once. Consecutive empty masks, including an empty first
row, are forbidden. The path ends immediately when its H population is
exhausted. Starting from a row with k H and remaining budget d, any
continuation with j further nonempty rows pays at least j for horizontal
runs. Every future row then has at most min(10, k + d − j) H. The
maximum of j times this quantity over 0 ≤ j ≤ d bounds future area.
The `order` routine sorts rows by their cost plus the least residual
budget satisfying this bound. A value of 77 excludes a forbidden move
or a row exceeding the remaining population. Such sorted costs fit in
eight bits since neither summand exceeds 77.

Call a non-H square with at least two H neighbors an X site. Call an H
with four H neighbors an interior. The row state stores the current H
mask x and a pending mask t. In t, an H has three known H neighbors and
an empty site has one. On appending y the intersections with y finish
the pending interiors and X sites. An empty site of y with at least two
known H neighbors is charged immediately and cannot be pending. No
further site can become an interior or an X after the final row.

A state and its horizontal reflection are represented by the smaller
pair of masks. An outgoing arc records the unreflected choice y in its
parent frame and a bit indicating whether its child was reflected.
The uncolored state also records the remaining population n and budget
d. A nonempty move decreases n. A zero move preserves n and d but
switches the current row from nonempty to empty. This gives an acyclic
order. The uncolored pass computes the minimum number of additional
interiors for every requested lower bound from zero through eight on
additional X sites. An impossible entry starts at 63. Each path can
charge at most 56 interiors, so even a sentinel plus all subsequent
charges fits in an unsigned byte.

The colored pass starts with 28 H, at least four X and at most 13
interiors per color. These counts follow from the checkerboard balance
of the sequence, the Q positions and the H with no bonded P. The latter
include the terminal H. The stored H count h refers to the color of the
even columns of the incoming row. Charges completed on the preceding row
use the opposite convention. After advancing, colors swap unless a
reflection in the even-width strip cancels that swap. Each remaining
horizontal run can change the H color difference by at most one, giving
the necessary inequality |2h − n| ≤ d. The total interior allowance must
also cover the uncolored lower bound at the sum of the two outstanding
X requirements. At a terminal move these tests force zero H remaining
of both colors and both X requirements met.

### Exact state matching and shared suffixes

The bucket number is 64n + 2d + [x is nonempty]. Its order is strict
on transitions. Inside a bucket the state index, h, two X requirements
and two interior allowances use 16, 5, 3, 3, 4 and 4 bits. Their maxima
are respectively 33,353, 28, 4, 4, 13 and 13. The forward pass retains
every reachable packed key by exact equality. The reverse pass repeats
the transitions, verifies each child key in the sorted collection, maps
an exhausted population to terminal 1 and deletes continuations with no
path to terminal. Index 0 denotes failure.

At a given bucket, `unique_lists` uses a fingerprint to suggest pairs
of identical nonempty continuation lists. It checks length and every
position of each candidate pair. An entry packs the complete child
index above the 11 bits of row and reflection. Only adjacent entries in
fingerprint order whose entire lists agree are grouped. This is sound
by transitivity. A hash collision can cost an opportunity for sharing.
It cannot merge unequal lists. The multiplications used for fingerprints
are deliberately modulo 2⁶⁴. Induction from the terminal identifies
the language of each node with its exact set of continuations, including
reflection. Distinct prefixes entering a shared node retain their
multiplicities. Every labeled path still determines the same row masks
in the original frame.

The implementation checks capacity before writing a node or arc range.
The graph is in child-first order. Each path count sums its children's
counts, with a maximum-operand times maximum-degree check before signed
64-bit reduction. Direct reconstruction on the tested NumPy build gave
the following diagnostics. The number of shared nodes can depend on
how equal fingerprints are ordered.

| Quantity | Value |
|---|---:|
| Reachable uncolored states | 1,980,755 |
| Uncolored transitions | 67,530,299 |
| Minimum interiors at eight required X | 19 |
| Nonterminal colored keys before deleting dead suffixes | 25,875,197 |
| Graph entries including failure and terminal | 2,354,272 |
| Arcs | 52,824,701 |
| Root row paths | 179,308,362,334 |
| Maximum path length | 17 |

### Cutting each path exactly once

Write P(v) for the number of root-to-v prefixes and S(v) for the number
of v-to-terminal suffixes. Prefix counts propagate in reverse topological
order, using indexed accumulation for repeated destinations. The routine
groups neighboring indices in levels whose largest child is below the
level. Each count is complete before it propagates. Every live node has
at least one continuation, so a prefix count cannot exceed the root
path count.

Mark u → v exactly when v is nonterminal and P(u) ≤ S(v). Along any
path P is nondecreasing and S nonincreasing. Once an unmarked arc occurs
all subsequent arcs are unmarked. An arc into the terminal is always
unmarked. Every root arc is marked here since there is no one-row path.
Thus each path has one vertex where the marked prefix ends and the
unmarked suffix starts. Every path into that vertex ending in a marked
arc can be paired with every path out of it starting in an unmarked
arc. No additional compatibility test is needed because a shared node
has exactly the same continuation lists in its local frame.

Let pa(v) and sa(v) count these two families respectively. The backward
graph reverses just the marked arcs. The forward graph keeps just the
unmarked arcs. The sums over marked incoming and unmarked outgoing arcs
respectively give pa(v) and sa(v). The generator checks that the sum of
pa(v) × sa(v) equals the full root path count. There were 2,114,968
vertices with both factors positive. The observed maxima 31,950 and
32,758 and even the product of these maxima times the entire vertex
count fit signed 64-bit arithmetic.

At a cut, both halves start in that vertex's frame, with the row nearest
the cut first. In backward traversal the reflection bit is applied
*before* reading the row, since the row is stored in parent coordinates.
Forward traversal reads the row *before* applying the bit. The final
backward flag f converts the common frame to root coordinates. A half
may have an empty first row. Its final row cannot be empty since it
is a top or bottom row of the complete path. Both half lengths are at
least one and at most 16. Breadth-first expansion preserves grouping by
vertex. Each finished half occupies the next slot in its group. The
filled totals are checked against pa and sa.

### Additive half tests

Each half is tested using the intersection and union of all possible
first rows on the other side of that cut. An intersection is a lower
bound on occupancy and a union an upper bound. Define N as H touching X
and D as N touching another N. The Q sites at sequence positions
17, 20, 23, 60, 63, 80 and 83 lie in QHHQ segments and need a D neighbor.
Q20 needs two. Thus the count A of X touching D
is at least seven and the count M of X touching two D is at least one.

Let I count interiors and let Y be the squares with at least three H
neighbors. W counts H outside the union of interiors, neighbors of
interiors, D and N outside Y. By the sequence, each such H is H4 or H5,
is itself plain (no bonded P), or is bonded to a plain H outside I.
There is one exception on each color and every remaining plain H can
serve at most two neighbors. On color c with opposite color d, the
first charge is W(c) + I(c) + 2I(d) ≤ 40. For the second charge, each H
of H-degree three has just one non-H neighbor. At any empty square with
three or four such H neighbors, at least one or two of those H must be
plain. These groups are disjoint. Adding the corresponding charges on
color c to I(c) must give at most 13.

The code computes upper bounds on X, N, D, A and M. In particular an
X on the opposite first row cannot lie in the intersection and needs
at least one H neighbor among this side's first row and its two
possible horizontal neighbors. Only one further vertical neighbor is
available. Using the opposite occupancy union for N or D there can
only enlarge the upper bounds. The intersection supplies lower bounds
on I and Y. The union supplies upper bounds on interiors and their
neighbors. Excluding those upper masks, the upper D mask, and upper N
outside lower Y gives a subset of W. The lower Y outside the upper
interiors, restricted to H, gives a subset of degree-three H. Ignoring
cross-cut neighbors in this last charge also weakens it safely. The
two rows at the cut have opposite checkerboard phases, so the suffix
swaps its two color charges before combining.

### Packed comparisons and geometric tests

The 61 low bits of an unsigned 64-bit integer hold twelve independent
fields. In each field the sum of a prefix and suffix term must set its
highest bit. The following table gives the terms. Use a separate field
for each color where indicated. All subtractions refer to the displayed
integer values before packing.

| Field | Bits | Prefix term | Suffix term | Required sum | Maximum sum |
|---|---:|---|---|---:|---:|
| A | 4 | min(A,7) + 1 | min(A,7) | 8 | 15 |
| M | 2 | min(M,1) | min(M,1) + 1 | 2 | 3 |
| First charge, each color | 7 | 41 − min(charge,41) | 63 − min(charge,41) | 64 | 104 |
| Second charge, each color | 5 | 14 − min(charge,14) | 15 − min(charge,14) | 16 | 29 |
| Bottom row | 11 | 1024 − t | min(b,rev10(b)) | 1024 | 2046 |
| Left edge, f = 0 | 2 | 1 + [f ≠ 0 or prefix reaches bit 0] | [suffix reaches bit 0] | 2 | 3 |
| Left edge, f = 1 | 2 | 1 + [f = 0 or prefix reaches bit 9] | [suffix reaches bit 9] | 2 | 3 |
| Width, f = 0 | 5 | 16 − [f = 0] × need | suffix bit length | 16 | 26 |
| Width, f = 1 | 5 | 16 − [f = 1] × need | reversed suffix bit length | 16 | 26 |
| Box size | 6 | 26 − prefix width − prefix length | 28 − suffix length | 32 | 54 |

Here t is the top row in root coordinates and b is the bottom row in
cut coordinates. A canonical t must be at most the bottom row and its
reflection in the true box. The two full-strip values b and rev10(b)
are those two masks in some order, with one possibly shifted left by
10 minus the true width. Comparing to their minimum is necessary. The
two edge tests require the root's column zero. The prefix width is the
bit length of all its occupied columns in the root frame. Let m be the
least width accommodating t with t no larger than its reflection, or
11 if impossible. Set need to zero when the prefix width already reaches
m, otherwise to m. The suffix must then supply at least need columns
as measured by bit length in root coordinates. The box test uses the
prefix width as a lower bound on the true width.

No field sum can carry into its neighbor, even if maxima in the opposite
half are taken independently in each field. A half failing against that
componentwise maximum has no valid partner. Compacting such halves
therefore preserves all feasible pairs. The remaining rectangular
products are evaluated in blocks. Padding with a zero prefix fails A
and padding with a zero suffix fails M. Binning by approximate size
affects iteration order only.

### Exact symmetry and assembly

The full pair test computes the true width w after applying f and
requires left alignment, height at least w and width plus height at
most 22. It keeps a lexicographically least row tuple among its
horizontal, vertical and combined reflections. First-row ties are
resolved by successive rows, retaining complete ties. A horizontal
reflection reverses exactly w bits of each mask. All transformations
preserve the sequence constraints and equal checkerboard quotas. At
least one normalized image is retained. Square boxes in this branch
may retain additional transposed images.

For a prefix of length l, reversing its 17 stored rows and taking the
17-entry window at offset 17 − l yields the top l rows followed by
zeros. In a separate 33-entry array the suffix starts at index 16. A
window at offset 16 − l puts its first row immediately after the
prefix. Both windows are in bounds. The maximum path length proves
that no suffix is lost. The bitwise union of these disjoint windows,
using the same root reflection for both halves, is the emitted layout.

### Checking a split replay

The self-contained generator builds the graph and both arc directions
from scratch. A local timing and validation harness may instead build
these arrays once, make them read-only and share them across workers.
The inputs to the join are pa, sa and the two directed graphs. Each
graph supplies the starting offset, degree, destination and row label
arrays plus the terminal index for its direction.

Let J be the increasing list of indices for which both pa and sa are
positive. Worker i of k takes J[i::k] **before** sorting for batching.
The k residue classes are disjoint and cover J. Every cut has its entire
set of halves in the same worker. Thus the opposite-side unions,
intersections and per-field maxima are unchanged by the split. Extra empty rows at the outer edge have at most one H neighbor. They add no X, interiors or degree-three charges, so different padding to batch height cannot alter these tests. The
expected raw path count of a worker is the dot product of pa and sa on
its indices. Check every worker finished, every index from zero through
k − 1 appeared once, every worker consumed its entire generator, and
the raw counts summed to 179,308,362,334. For a 144-way split this
requires indices 0 through 143. The same later filters and exact
placement tests must be applied to every emitted board. A split run
does not measure the elapsed time of the single-process submission.

The development runs of the forward and reverse stages separately
reported peak resident memory of 917 and 929 MiB. A single-process run
from initialization through the first 16,384 boards, before the final
join compaction and assembly optimizations, reached 1,372 MiB. Actual
peak memory can vary with allocator, machine and downstream checks.
The reverse pass reserves larger arrays with NumPy empty and writes
only the used portions. The edge and node limits are checked, and the
uncolored tables and colored keys are released before building the
two directed graphs. The join processes groups of up to 200,000
combined half paths, comparing at most 500,000 padded pairs per block
under the measured dimensions. It does not store billions of layouts.

## S100b in the 11 × 11 square

This case assumes the separate connected-core reduction. Let H be the 56 H sites, Q the eight singleton P sites flanked by H, and K their union. The S100b sequence has 39 bonded HH pairs. Its 28 H of each checkerboard color include 13 per color with no bonded P, counting the terminal H. There are four Q of each color and no QHQ subsequence.

### Equality at the perimeter bound

For a finite set A write p(A) for its half-perimeter, equal both to twice the population minus the number of internal grid edges and to the total number of runs over all rows and columns. An improvement has p(H) ≤ 22. Each Q has at least its two bonded H neighbors, so p(K) ≤ p(H), with equality only when each Q touches exactly two H and no two Q touch. The two H neighbors put Q inside the H box. Connected K spans every row and column, so an 11 × 11 box forces p(K) = p(H) = 22. Every K row and column is an interval. Consecutive K rows overlap, as do consecutive K columns. All H neighbors of any Q are its bonded flanks, so no H touches two Q.

Call a non-H site with at least two H neighbors an X. It has exactly two. Outside K, opposite H neighbors would force it into K by the interval property. Inside K the assertion holds for every Q. Write X also for the count of these sites. Let S count the Q with opposite H neighbors. Let D count 2 × 2 windows containing just two diagonally opposite H, with the other two sites arbitrary non-H.

Each D window has exactly one Q. Without a Q its two K rows would be disjoint, as each interval stops at the missing corner on its side. Two Q would share an H. Both vacant H corners are X sites and each is unique to its D window because its two H neighbors determine the window. Thus X ≥ 8 + D. If c₁ and c₃ count windows with one and three H respectively, the X sites with perpendicular H neighbors give

    c₃ = X − S − 2D.

The 64 K sites have 64 − 11 vertical edges. Each overlap of consecutive rows of size t contributes t − 1 full K windows. Hence there are 53 − 10 = 43 full K windows. Only a Q with perpendicular H neighbors can belong to a full K window. It belongs to exactly one unless it is in a D window. A full K window has at most one Q since adjacent Q are impossible and diagonal Q would share their H flanks. The number f of full H windows is therefore 43 − (8 − S − D) = 35 + S + D.

There are 112 − 22 = 90 internal H edges. Sum over all 2 × 2 windows the number of H minus twice the number of internal H edges in the window, plus four for a full window. A site is counted four times and an edge twice. Comparing the sum by window type gives

    c₁ + 2D − c₃ = 4(56 − 90 + f) = 4(1 + S + D).

Let I count the H surrounded on four sides by H. These must have no bonded P, so I ≤ 26. The excess E of exposed H sides over the number of boundary H satisfies E = 44 − (56 − I) ≤ 14. Let T count H with exactly two opposite H neighbors, J the H without any H neighbors. Pairs of consecutive exposed sides at one H count c₁ + 2D. At a boundary H with d exposed sides such pairs contribute d − 1, except that opposite exposed sides contribute one less, and an isolated H contributes one more. Hence

    E = c₁ + 2D + T − J = 4 + X + 2D + 3S + T − J.

Each isolated H needs a Q neighbor by connectivity. That Q must be straight or in a D window since any full square around the Q would give this H an H neighbor. No Q serves two isolated H since that would be an entire three-site component of K. Thus J ≤ S + D. Combining inequalities gives

    14 ≥ E ≥ 12 + 2(S + D).

So S + D ≤ 1, with J = 1 whenever S + D = 1. The argument so far also applies to rectangular boxes of width plus height 22 because the full K window count is then 64 − width − (height − 1) = 43.

### The three initializations

Every Q except a straight Q or a Q in a D window can be bypassed between its two flanks via the opposite H in its full window. Thus if S + D = 0 the H set is connected. If S + D = 1, removing the unique isolated H and its Q leaves connected H after bypassing the remaining Q. In a K interval a Q strictly between its ends must be straight because its two neighbors in that interval cannot be Q. Each straight Q is alone in its perpendicular K line, by its degree and the interval property.

Use coordinates 0 through 10 with row 0 at the top. Reflections and rotations preserve feasibility.

- Mode 0 has S = D = 0. H rows and columns are intervals and consecutive rows overlap.
- Mode 1 has D = 1. In the absence of straight Q the isolated H is alone in both its H row and H column. The connected remainder must be entirely on one side of each. Place the isolated H at (0,0). Its diagonal partner is at (1,1), so the next row starts at 1. Column 0 has already been reached. The two X sites (1,0) and (0,1) count toward the same color quota.
- Mode 2 has S = 1. Rotate to make the straight Q vertical. Its row has no H. The isolated H has no others in its row, and the connected remainder lies beyond the empty row. Put the isolated H at (x,0), with x ≤ 5 by reflection. Row 1 is empty and row 2 contains x. The X site (x,1) counts toward the color opposite to (x,0).

The remaining nonempty H rows in each initialization are overlapping intervals, and their columns have no gaps. In mode 2 the initial x already occurs in the starting interval of the remainder. In mode 1 the singleton column cannot recur. Every case must reach both extreme columns.

### Python row graph

`square_boards` uses NumPy arrays and Python integers. Each output column contains one board as eleven uint16 row masks followed by six zero masks for compatibility with the general scanner. The low bit is column 0. Exhausting the generator checks the counts below. Sequence tests and full placement are separate stages.

In a sequence of overlapping intervals [l,r], the left endpoint cannot increase before it reaches 0. Otherwise column l disappears and would have to reappear en route to 0. After reaching 0 the endpoint cannot decrease because any column reintroduced that way was already visited. The right endpoint obeys the mirrored rule. The profile in `grid` consists of the interval, two flags for extremes reached and the subset of the interval with H above and on both sides. Intersecting this subset with the next row counts the interiors just determined. No final-row interior is possible.

For a transition from [l,r] in row y to [L,R] below it, L < l gives an X at (l−1,y), L > l one at (L−1,y+1). The right endpoint contributes (r+1,y) if R > r and (R+1,y+1) if R < r. These are exactly the vacant corners of three-H windows at this transition. Along with the special initial X sites they account for all X of a genuine layout. Even and odd counters refer to colors relative to (0,y), and switch on advancing a row.

The first pass in `dag` lower-bounds the additional interiors for a given height, profile, remaining X requirement from 0 to 8 and remaining H count from 0 to 56. It takes the minimum over next intervals, adding the newly determined interiors and reducing the X requirement. It ignores color. At zero rows the only successful state has no H or X requirement left and both extremes reached. Impossible costs can be capped at 63 since at most 26 interiors can be used. Column 57 in the cost table always stores this sentinel. A transition into a negative population reads the sentinel in this pass and is explicitly rejected in the colored pass.

The colored pass starts with an allowance of 13 interiors and a requirement of four X per color, less the special X credits. It keeps the difference d of accumulated H counts relative to the current row's color convention. A next row of even-column count minus odd-column count δ changes this difference to δ − d. Each subsequent interval can correct the difference by at most one. The lower bound from the first pass discards transitions that would exceed the combined interior allowance. At the bottom the remaining H count, d and remaining X requirements must vanish and both extremes must have been reached.

Each height is handled separately. The packed state uses 10 bits for one of 956 profiles, 6 bits for the remaining H count, 5 bits for d + 11, 4 bits for each interior allowance and 3 bits for each X requirement. The ranges 0–955, 0–56, 0–22, 0–13 and 0–4 fit respectively. NumPy's unique operation therefore merges only identical continuation states. The initial states of all three modes are included at their respective depths, retaining every initial row choice when two have equal continuation states. A reverse sweep drops edges to dead states. Every retained parent–child occurrence is stored, including the specific terminal profile on the final edge.

The helper `expand` enumerates every index in each supplied range, retaining the index of its source range. The traversal builds the last four rows grouped by state using this operation. At height one the terminal rows are already grouped by source. At higher levels each edge prepends its destination row to every continuation of its destination state. The last four rows have 16,826,934 total continuations across the state lists. Each seven-row prefix is joined to its own complete list. Batches only limit the intermediate array sizes. Integer indices into these tables fit signed 32 bits, and the cumulative lengths used to split the joins into batches use platform integers on the 64-bit runner.

Only mode 0 uses further symmetry. Choose an image minimizing the top row as a nonnegative binary integer with bit x for column x. Reflection requires l + r ≤ 10 there. Each extreme column and its reversal must have highest set bit at least r. Thus each extreme column first appears by row 10 − r and last appears no earlier than row r. The traversal uses these necessary bounds while expanding prefixes. The join compares the top mask with both orientations of the bottom and the two extreme columns. Ties may survive.

| Mode | Boards emitted |
|---|---:|
| 0, connected | 203,065,455 |
| 1, diagonal | 1,580,472 |
| 2, straight | 14,376,600 |
| **Total** | **219,022,527** |

These totals agree with a separate C++ implementation of the same geometry. The coverage argument comes from the geometry and graph construction. Counts alone do not imply that a fold is impossible.

## Preliminary layout and half-board tests

The input is a uint16 matrix with one layout per column. Each entry encodes one H row in the low 11 bits. Empty rows may occur anywhere. Full-board role tests add two exterior rows and columns on every side. The earlier operations that only need H and candidate Q sites do not need padding. A site with two H neighbors belongs to the H bounding rectangle.

Write X for the non-H sites with at least two H neighbors, Y for sites with at least three H neighbors, and I for H sites with four H neighbors. A singleton P between H residues is a Q and lies in X. Each color needs four Q. An H adjacent along the chain to Q lies in N = H ∩ near(X). The eight H in QHHQ runs each have a partner in N and therefore lie in D = N ∩ near(N). Q17, Q20, Q23, Q60, Q63, Q80 and Q83 each touch D. Thus A = X ∩ near(D) has at least seven sites. Q20 also needs two distinct neighbors in D, giving the M test.

There are 13 plain H per color, meaning H without a chain bond to P. Every site of I is plain. Write W for the H outside I, near(I), D and N ∖ Y. Here “outside” excludes the union of those four sets. By direct enumeration each such H must be H4 or H5, itself plain or bonded to a plain H outside I. Indeed H59, H84 and H87 each touch two P including one Q and thus lie in N ∖ Y. The other positions except the eight D positions and H4 and H5 are plain or touch a plain H. Since a plain H can serve at most two chain neighbors, for each color c with opposite color d,

    |W_c| + |I_c| + 2 |I_d| ≤ 40.

Each degree-three H has exactly one non-H neighbor and belongs to R = (H ∩ Y) ∖ I. At a non-H site with three or four adjacent R, at least one or two of these R, respectively, must be plain. These charges are disjoint because an R has only one non-H neighbor. Denote by T and K the non-H sites with at least three and with four R neighbors. The second cost bound is

    |I_c| + |T_d| + |K_d| ≤ 13.

The full-board boundary test also uses F = X ∖ Y. Every F assigned as Q must use both its neighbors. No H flanks two Q, so each H touching two or more F must touch an unused F. Each unused F can cover at most two such H. This implies

    |H_c ∩ two(F)| ≤ 2 (|X_d| − 4).

This proves preliminary(). The preliminary counts are on subsets of H or X. For these boards there are at most 56 H and 22 X, so the signed eight-bit arithmetic and doubled color budgets fit. The unused early() variant is not called.

### Applying bounds to two halves

Each side is ordered with the seam at row zero. Let inside and possible be the intersection and union of the opposite first rows allowed by the generator. For a single opposite row use that same row for both masks. In each half, count_half_A returns upper bounds on A and M and lower bounds on both costs by color.

For X on this side, use possible for the missing neighbor of the seam row. For X on the opposite seam row, a site cannot be in inside and needs at least one neighbor among the horizontal neighbors of possible and this side's seam row, since only one further vertical neighbor remains. This gives the upper mask x0. Consequently n contains all actual N on this side. Substituting possible as an upper bound on N and D in the opposite row gives upper bounds on D, A and M.

Use inside to compute lower bounds on I and Y. Use possible for the upper bound hi on I. An opposite seam interior site must itself be possible and have both horizontal neighbors possible and a neighbor on this side. This gives i0. Excluding hi, near(hi), d and n outside the lower Y mask from H gives a subset of actual W. Combining its count with the lower I counts only reduces the first cost. Similarly rigid is a subset of R because it uses lower Y and excludes upper I. Ignoring R across the seam only lowers the counts of T and K, so the second cost is also a lower bound.

Neighboring seam rows have opposite colors. Combine the first side's even color with the second side's odd color and conversely. Require the A counts to sum to at least seven, the M counts to at least one, and the two costs to at most 40 and 13 respectively on both colors. A pair forbidden by any of these inequalities has no valid assignment.

## S100b role and walk checks in Python

The function `late(rows)` returns column indices of layouts still needing exact placement. Each input column consists of 17 unshifted unsigned 16-bit row masks with bit 0 at the left and at most 11 occupied columns. Zero-pad shorter layouts at the bottom. The function processes at most 65,536 layouts at once. All mask arithmetic uses unsigned 16-bit words. Counts and differences use signed 16-bit arithmetic, with at most 320 set bits in a board.

### Geometry

Each H shifts right two places. Rows 0 through 16 and columns 2 through 12 form the rectangle. The working grid has 20 cyclic rows and 16 columns. For a walk extending farther, map columns below 2 to 0 or 1 of matching parity and columns above 12 to 13 or 14 of matching parity. Map rows below 0 to 18 or 19 of matching parity and rows above 16 to 17 or 18 of matching parity. Every step projects to a step and every exterior point remains exterior. The projection preserves parity and is injective on the rectangle together with its one-cell fringe. Only more remote sites can cause repetitions in the projected walk.

The four-neighbor expansion is `near`. The functions `two` and `_lf_degree` test neighbor counts at least two, three or four. The test `pair(a,b)` requires distinct neighbors supporting masks a and b respectively. It suffices to test that each mask has a neighbor and their union has at least two. The function `step(a,b)` finds points that could reach a in three steps through b twice.

### Roles in the 100-site sequence

Call a P flanked by H on both sides in the chain a Q and call other P ordinary. Each Q has two distinct H chain neighbors. No H has two Q chain neighbors. The following table uses one-based indices. The letter P in a mask name denotes an H role.

| Mask | H role | Indices |
|---|---|---|
| D | between Q and another D | 18, 19, 21, 22, 61, 62, 81, 82 |
| U | between Q and ordinary P | 59, 84, 87 |
| L | between Q and plain H | 16, 24, 64, 79, 89 |
| P | between H and ordinary P | 4, 5, 8, 11, 14, 27, 36, 41, 44, 49, 74, 77, 91, 98 |
| plain | no bonded P | all remaining H, including terminal H100 |

N covers D, U and L. On each checkerboard color there are 28 H, comprising eight in N, seven in P and thirteen plain. Each color has four Q. E is the mask of one color. The phase specifying which color contains even sequence indices is left open initially.

### Boundary and forced Q constraints

The mask X contains all Q candidates, meaning non-H sites with at least two H neighbors. Such sites lie inside the H box. Y marks all sites with at least three H neighbors. The interior H set I, with four H neighbors, must be plain. Its complement among H is B. The remaining plain quotas on B are se and so.

Every H in R, the H with exactly three H neighbors, has one possible P neighbor. Group the members of R according to that neighbor. A group of size k requires at least max(0,k−2) plain members since only two H can bond to a P. These disjoint charges subtract one per triple and another per quadruple from the opposite-color plain quota, giving de and do. Negative quotas are impossible.

If a quota becomes zero, all groups on that color attain their minimum. Thus groups of size at least two must be served by Q bonded to two R, giving the required positions qs. They cannot bond to a lower-degree H. At any non-H position shared with even one R of a saturated color, an ordinary P cannot bond to a lower-degree H, since it has at most one H chain neighbor.

A color with exactly four X forces all four Q. Such a Q of H-degree two must use both H neighbors, so these H, in must, cannot serve the plain or P role. Extending req with qs without recomputing must only weakens the exclusion. All ordinary P lie in free, excluding H and req. Every ordinary P has another ordinary P neighbor, so belongs to prep. The subset lo respects the extra restriction for ordinary P bonded to lower-degree H.

These conditions give the mask N for H flanking Q. A D must neighbor another D and hence an N. A U must have H-degree at most two and touch lo. Thus D and U cover their roles. The mask A of X neighboring D contains at least Q17, Q20, Q23, Q60, Q63, Q80 and Q83, four of them odd. Q20 has two D neighbors, giving M. G covers H59 and H84, since each of these U is bonded to a Q in A that cannot be in qs. H84 can reach H87 through two lo positions. The bridge test imposes this reachability and the parity required by the four odd members of A.

### Accounting for boundary H

The set W contains boundary H outside D and U and away from I. Every such H is H4 or H5, is itself plain, or bonds to a plain member of B. The latter follows from the roles of L and of every P except 4 and 5. On the E color, one exception is available and each opposite-color boundary plain H can serve at most two. Hence the E count in W is at most 1 + se + 2 so. A plain H serving two W must lie in twin, namely B with at least two W neighbors. Hence a second bound is 1 + se + so + the opposite-color twin count. The mask w0 also excludes R adjacent to triples, which includes all sites that can pay reserved charges. Its same-color direct plain allowance falls to de, leaving the opposite-color service term unchanged. Interchanging colors gives the other three tests.

### Short chain supports

When a remaining quota vanishes, the plain members of B on that color can only be in R near a triple. This and must give plain. The mask P uses prep, and lo when the H degree is at most two. Each plain H15, H78 and H90 must be adjacent to distinct P and N, hence belongs to mid. Their P neighbors H14, H77 and H91 belong to PM. Their N neighbors H16, H79 and H89 belong to J. H4 and H5 are adjacent members of P, hence both in PP. The other twelve P are in PU because they touch a plain H. Except for the three PM indices each remaining PU touches a plain H next to another plain H, hence lies in RU. The H-role tests follow by taking unions and counting these assignments.

| Q mask | Required distinct neighbors | Q indices supported |
|---|---|---|
| q17 | D and J | 17, 80 |
| q23 | D and L | 17, 23, 63, 80 |
| q60 | G and D | 60, 83 |
| q83 | bridge and D | 83 |
| q88 | U and J | 88 |
| M | D and D | 20 |

Their union qe, using q60 to cover q83, contains all eight Q. Each H bordering at least two degree-two candidates in qe needs at least one such candidate omitted. Each omission resolves at most two conflicts. This gives the two color tests on cf. H84 must still reach H87 through two lo after imposing their Q supports. H18 and H22 touch a supported Q17 or Q23, hence belong to df. Each of H19 and H21 lies in D next to df. Thus uw covers Q20.

### Propagation and distinct sites

The initial domains in `_lf_domains` use these roles and supports. Ordinary two-P bridges use prep and longer P stretches use free. Starting at index 4 omits the first three ordinary P and cannot exclude a true walk.

The short sweeps in `_lf_probe` cover 4–27, 59–64 and 74–91 in both directions. Every index in these stretches is an H, a Q or a P in a two-P bridge. All such sites are in the rectangle or its one-cell fringe. The projection is therefore injective on these stretches. The four incoming-direction masks always keep a true walk since they exclude only an immediate reversal. Every same-parity group needs at least as many distinct positions on the appropriate color as the group has members. The short sweeps use this condition on Q, D and N. Both possible parity phases are retained whenever they satisfy the tests.

The longer sweeps in `_lf_sweep` also allow reversals at exterior points. In the rectangle, all actual neighbors project to distinct neighbors, so a true walk still cannot reverse there. This proves by induction that sweeping from 4 to 100 and back retains every true assignment. The role unions in `_lf_bundles` repeat the distinct-position condition on Q, D, N, P, plain and P together with N.

The 74 indices in `_lf_unique` comprise all H, all Q and the ten P in two-P bridges. Their projections must be distinct. Every H and every required Q must occur in the domain union. If only one index supports such a required site, its domain can be restricted to that site. Two required sites forcing the same index are impossible. Empty domains are impossible, and singleton domains must be distinct. Each singleton reserves its position against all other checked indices. Longer ordinary P runs do not participate in these exclusions. Each operation preserves a true assignment, hence so do all five rounds of full sweeps and repeated distinct-site tests. Taking the union of surviving layouts across phases preserves coverage. A survivor still needs exact placement.

## From a surviving H board to an exact S100b walk

This argument covers `check_boards`, the handoff from `late`, and `place` in
`run.py`. It assumes the earlier board generators and necessary tests preserve
every possible improvement. Sequence positions below start at 1.

### Handoff

Each column is a complete H layout of 17 row masks, with bit 0 at the left.
For square layouts only the preliminary test drops six trailing zero rows.
`np.take` copies the original 17 rows of every selected column. Concatenation
preserves that order. Pending columns are processed at the batch threshold
and again at exhaustion if any remain.

In `late`, each local index from the role test gains its slice offset.
The resulting `positions` and the mask arrays are concatenated in the same
order. The parity test can duplicate an index. Subsequent masks and IDs
undergo the same selections, and `np.unique` retains each board for which
either phase survives. The inner slice offset maps these IDs back through
`positions`. The final search receives the original H masks and independently
tries both phases.

### Necessary conditions in the final search

A Q is a singleton P between H sites. The eight Q are at 17, 20, 23, 60,
63, 80, 83 and 88. A plain H has no chain P neighbor, including H100.
Alternation on the square grid gives each color 28 H, four Q and 13 plain H.
Each H surrounded by H must be plain, so only the remaining quota can be
spent on other plain H. Each Q lies in X, the non-H sites with at least two
H neighbors. When one color has only four X, all four are required. For a
required X of degree two both neighboring H must bond to that Q. No H in
this sequence bonds to two Q.

The role masks follow directly from immediate neighbors in the sequence.

| Sites | Reason for the mask |
| --- | --- |
| H4, H5 | Two adjacent H, each touching an ordinary P |
| H59, H84, H87 | Each touches both Q and another P and needs two free neighbors |
| H84–H87 | The intervening two P are adjacent and each touches one of these H |
| H15, H78, H90 | Plain H between a Q-adjacent H and an H touching ordinary P |
| Remaining plain H | Have a plain neighbor, with two required inside a plain run |
| H18–19, H21–22, H61–62, H81–82 | The central pair of a QHHQ block |

Every other H borders a plain run. An ordinary P next to H has a distinct
ordinary P neighbor, even at the start of the chain. All Q except Q88
participate in QHHQ, and Q20 touches two central-pair H. For Q23 and Q63
the common mask must offer at least two sites of their shared color.

### Exhaustion and verification

The 74 positions in `_PLAN` are 4–27, 36–49, 59–91 and 98–100. The search
tries every unused candidate in each mask. It checks adjacency to placed
chain neighbors. The additional distance test for a separation of r steps
allows every site at Manhattan distance at most r of the correct parity.
The radius-one test also enforces the second neighbor when both are placed.

`_finish` recursively places all remaining P at 1–3, 28–35, 50–58 and
92–97, backtracking across gaps. The longest internal gap has ten steps
between endpoints, so every internal P is within five steps of an H. The
free prefix extends at most three steps. Six cells of padding on each side
therefore suffice. The 23-by-29 grid has odd stride, so bit parity gives
checkerboard color. The adjacency table forbids crossing a row boundary.

A completed branch is rechecked for 100 distinct positions, 99 unit steps
and equality to the prescribed H board. Any such branch aborts the claimed
exclusion. A negative result requires exhaustive failure of both phases.
