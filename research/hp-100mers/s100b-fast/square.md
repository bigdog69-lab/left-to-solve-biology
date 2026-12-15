# S100b in the 11 × 11 square

This case uses [the connected-core reduction](../docs/disconnected.md). Let H be the 56 H sites, Q the eight singleton P sites flanked by H, and K their union. The S100b sequence has 39 bonded HH pairs. Its 28 H of each checkerboard color include 13 per color with no bonded P, counting the terminal H. There are four Q of each color and no QHQ subsequence.

## Equality at the perimeter bound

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

## The three initializations

Every Q except a straight Q or a Q in a D window can be bypassed between its two flanks via the opposite H in its full window. Thus if S + D = 0 the H set is connected. If S + D = 1, removing the unique isolated H and its Q leaves connected H after bypassing the remaining Q. In a K interval a Q strictly between its ends must be straight because its two neighbors in that interval cannot be Q. Each straight Q is alone in its perpendicular K line, by its degree and the interval property.

Use coordinates 0 through 10 with row 0 at the top. Reflections and rotations preserve feasibility.

- Mode 0 has S = D = 0. H rows and columns are intervals and consecutive rows overlap.
- Mode 1 has D = 1. In the absence of straight Q the isolated H is alone in both its H row and H column. The connected remainder must be entirely on one side of each. Place the isolated H at (0,0). Its diagonal partner is at (1,1), so the next row starts at 1. Column 0 has already been reached. The two X sites (1,0) and (0,1) count toward the same color quota.
- Mode 2 has S = 1. Rotate to make the straight Q vertical. Its row has no H. The isolated H has no others in its row, and the connected remainder lies beyond the empty row. Put the isolated H at (x,0), with x ≤ 5 by reflection. Row 1 is empty and row 2 contains x. The X site (x,1) counts toward the color opposite to (x,0).

The remaining nonempty H rows in each initialization are overlapping intervals, and their columns have no gaps. In mode 2 the initial x already occurs in the starting interval of the remainder. In mode 1 the singleton column cannot recur. Every case must reach both extreme columns.

## Row graph and pruning

In a sequence of overlapping intervals [l,r], the left endpoint cannot increase before it reaches 0. Otherwise column l disappears and would have to reappear en route to 0. After reaching 0 the endpoint cannot decrease because any column reintroduced that way was already visited. The right endpoint obeys the mirrored rule. The profile in `get` consists of the interval, two flags for extremes reached, and the subset of the interval with H above and on both sides. Intersecting this subset with the next row counts all newly determined interiors. No final-row interior is possible.

For a transition from [l,r] in row y to [L,R] below it, L < l gives an X at (l−1,y), L > l one at (L−1,y+1). The right endpoint contributes (r+1,y) if R > r and (R+1,y+1) if R < r. These are exactly the vacant corners of three-H windows at this transition. Along with the special initial X sites they account for all X of a genuine layout. Even and odd counters refer to colors relative to (0,y), and switch on advancing a row.

The first recursion, `cost`, lower-bounds the additional interiors for a given profile, remaining H count, remaining row count and minimum number of further X sites from 0 to 8. It takes the minimum over next intervals, adding the newly determined interiors and reducing the X requirement. It ignores color. At zero rows the only successful state has no H or X requirement left and both extremes reached. The value 63 suffices for impossible states since at most 26 interiors can be used.

The second recursion, `dag`, keeps an allowance of 13 interiors and a requirement of four X per color. It subtracts the special X credits at initialization. It also keeps the difference d of accumulated H counts relative to the current row's color convention. A next row of even-column count minus odd-column count δ changes this difference to δ − d. Each subsequent interval can correct the difference by at most one. End states require d = 0 and all H and X requirements met. The lower bound from `cost` discards transitions that already exceed the remaining combined interior allowance. The mixed-radix state key is injective in the asserted ranges. Hash collisions use linear probing and full key comparison. Each retained edge records its actual next row, and `run` expands all retained prefixes even when they reach a shared suffix.

Only mode 0 uses further symmetry. Choose an image minimizing the top row as a nonnegative binary integer with bit x for column x. Reflection requires l + r ≤ 10 there. Each extreme column and its reversal must have highest set bit at least r. Thus each extreme column first appears by row 10 − r and last appears no earlier than row r. The traversal uses these necessary bounds during generation, and `leaf` compares with all remaining images. Ties can be retained.

Every survivor goes through [the necessary conditions](v2.md) and then [full placement](../docs/placement.md). A found fold prints its move string and fails the program. The asserted cumulative counts are regression checks. The coverage argument comes from the reductions and recursions above.

| Through mode | Generated leaves | After symmetry | Full placement calls | Folds |
|---|---:|---:|---:|---:|
| 0 | 290,885,712 | 203,065,455 | 12,970 | 0 |
| 1 | 292,466,184 | 204,645,927 | 12,970 | 0 |
| 2 | 306,842,784 | 219,022,527 | 12,970 | 0 |
## Independent small-grid control

Compile `square_controls.cpp` with assertions enabled, for example by running `g++ -std=gnu++17 -O3 square_controls.cpp -o square_controls && ./square_controls`. The scalar control enumerates all 19,010 connected 5 × 5 cores with interval rows and columns spanning the box. It tries every subset of degree-two sites that can act as Q without adjacency or shared flanks. Two Q at grid distance two would share an H, since the intervening site on a straight segment lies in K, or consecutive interval rows must overlap at a common corner for a diagonal pair. This gives 349,477 marked sets.

The control independently checks the window identities, then checks that E ≤ 6 + |Q| forces one of the three cases. It tests all orientations until a compatible row profile is found, including the X count by endpoint changes. Modes 0, 1 and 2 occur 92,696, 704 and 1,252 times respectively under the excess bound. This checks the geometric argument on smaller grids without assuming any chain sequence.
