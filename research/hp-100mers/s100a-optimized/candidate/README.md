# S100a search and coverage argument

**Development code for the [Left to Solve square-lattice HP benchmark](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers).** The [full search](run.py) has not run to exhaustion. The [interval claim](../validation/claim49.json) describes the reduced programs [bound49.py](bound49.py) and [combined.py](combined.py). To reproduce the local project check, supply bound49.py as run.py. See the [test record](../README.md) for their results. The earlier [native replay](../../round2/README.md) is the source of the proposed 48-contact upper bound. External review is pending.

## Claim and thresholds

Use Python 3.12 with NumPy 2 and assertions enabled. Each search runs from a single file using no precomputed search data. An improvement found during the search stops the program. An interrupted or unsuccessful run gives no interval.

The walk is credited to mrcoven94 in [#472](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/472) and [#564](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/564). The program checks the walk's 100 distinct sites, unit steps and 48 nonconsecutive H–H contacts. For the 55 H sites there are 39 bonded H–H pairs. Half the number of exposed sides is therefore p = 2 × 55 − 39 − C = 71 − C, where C counts nonconsecutive contacts.

All three files check the [disconnected cases](../../docs/disconnected.md) for p ≤ 22. The 39 cases leave 1,235,892 possibilities in the geometric check, all excluded. In the connected case, adding the nine Q positions cannot increase p. Every occupied row and column contributes at least one run, and the shorter side w and longer side h satisfy w + h ≤ p. The two modes are as follows.

* The full search checks p ≤ 22, including an 11 × 11 square. It can report [48, 48] only on complete exhaustion.
* The smaller check seeks C ≥ 50 and hence needs p ≤ 21. This excludes the square and lowers the cut budget to 21. Geometric filters may still admit larger boxes, which adds work but loses no qualifying case. Exhaustion gives [48, 49] and leaves C = 49 open.

The following arguments describe the full search. For both reduced programs, use the smaller budget in the perimeter cut and omit the square. Only bound49.py omits the four-Q refinement. All filters remain necessary conditions for any surviving walk.

## Narrow S100a boards and the perimeter cut

The connected case uses the set H of 55 marked sites and the nine Q sites at single P positions between two H. A nonbonded H–H contact count of at least 49 requires the H half-perimeter p to be at most 22, since 39 of the adjacent pairs are chain edges. Each Q has at least two H neighbors, so Q is in the H bounding box. Orient the box with its shorter side horizontal. This section treats widths at most ten. Write X for the non-H sites with at least two H neighbors and I for the H sites with four H neighbors. Each Q is in X and every I site is occupied by an H with no P chain neighbor, called a plain H. The alternating colors of the grid correspond to odd and even chain positions in one of two orders.

| Chain indices | H | Q | Plain H |
|---|---:|---:|---:|
| Odd | 28 | 4 | 13 |
| Even | 27 | 5 | 14 |

The even plain H include the terminal position 100. Thus a necessary condition on either checkerboard phase is agreement with both tabulated H counts, a lower bound on each X count and an upper bound on each I count according to its row of this table.

### Row costs and cut

Write |x| for the population of a ten-bit row x, r(x) for its number of runs of ones and c(x) = |x| + r(x). Reading inward from an empty exterior, a transition from row x to y adds r(y) plus the population of y outside x. These contributions count all horizontal runs and the starts of all vertical runs, giving p. An empty H row within the box must contain Q by connectedness of H together with Q. A Q in such a row needs H both above and below. Consecutive empty H rows are therefore impossible, and the first and last H rows are nonempty.

A partial board with k sites in its last row and budget d left can add at most

$$
B(k,d) = \max_{0\le j\le d} j\min(10,k+d-j)
$$

sites. Any j future nonempty rows use at least j horizontal runs and allow at most d − j new vertical runs. Each future row uses only inherited columns and columns reached by such new runs.

Let P_i be the cost paid through row x_i, and define D_i = 2P_i − c(x_i). Across consecutive x and y the increase in D is r(x) + r(y) + |x △ y|, strictly positive. A ten-bit row has c at most 11. The numbers of occupied H rows and columns have product at least 55, so their sum, a lower bound on p, is at least 15. At a fixed row i the cost from the opposite end through i is p − P_i + c(x_i), since the horizontal runs of i and vertical runs through it are counted from both sides. In particular reversing the order replaces D_i by 2p − D_i. Consequently the first D is below p and the last exceeds p.

Cut after the last i with D_i ≤ p. Both halves have nonempty exterior rows, and each has between 1 and 54 H. Reading a half inward from its own exterior, each D is at most 22. For top and bottom costs u, v and their cut rows x and y, the exact reconstruction conditions are

$$
p=u+v-|x\cap y|\le22,\qquad 2u-c(x)\le p,\qquad 2v-c(y)<p.
$$

The subtraction combines vertical runs across the cut. Write A for the upper H population. When there is no row with D = p, reversing vertical order exchanges A and 55 − A. Otherwise that row is the last upper row in either orientation and the two upper populations sum to 55 + |x|. Choose A ≥ 28, with the stronger condition 2A ≥ 55 + |x| in the equality case. A detached half ending at D = 22 must be an upper half in this equality case. Dropping it from storage when 2A < 55 + |x| is safe. This does not suppress its children.

### Parent field reuse during the row search

The first step for a parent half computes its odd H count as its total minus its even H count. Compute also the mask of H sites with three known H neighbors and the mask of non-H sites with one known H neighbor. These two masks depend only on the previous rows. For each child row y, intersect each mask with y to get the newly confirmed I and X sites. The same occurrence index selects the stored counts and the two masks. Since the new row becomes local row zero, the older rows swap parity labels.

Within a block, let N be a parent's cumulative child count including that parent, L the length of its list, M its list's start address and b the total number of children before this block. The child's block index i corresponds to list offset i − (N − L − b). Adding M gives exactly the address computed by gathering the constant M − N + L + b for the parent and adding i. All subsequent indexed copies preserve order and multiplicity.

For remaining population n, cost d, and frontier state s, flattening the lookup of the state index gives (n(P+1)+d)S+s with budget P and S frontier states. Since n ≤ 55, P ≤ 22 and S < 65,536, the address fits in signed 32 bits. The compact index, including the zero sentinel, is at most 56 × 23 × 65,536. Its product with 19 plus 18 likewise fits in signed 32 bits. This covers both the padded continuation table and the ten-entry final cost table.

### Computing a bound for incomplete halves

For the most recent row keep both its H mask and a pending mask. A non-H site with at least two H neighbors among the two horizontal neighbors and the previous row contributes to X immediately. A non-H site with exactly one such neighbor contributes only if its facing site on the next row is H. An H site with all three such neighbors H contributes to I under the same condition. The two uncertain kinds of sites form the pending mask. Reflecting both masks together preserves all future uncolored costs. The smaller encoded pair represents both in the reachability and lower-bound tables.

For each reachable pair, n remaining H, d remaining cost and q additional required X from 0 through 9, let U be the least number of additional I over all possible row continuations meeting the remaining requirements. Reachability starts with both masks empty, n = 55 and d = 22. Each transition charges the new row, deducts its H population and checks the remaining area bound. For n = 0 the cost is zero for q = 0 and impossible otherwise. For n positive, minimize the new I count plus the child cost with q reduced by the new X count, floored at zero. For the vectorized minimum, columns zero through nine store identical costs at demand zero. Columns ten through eighteen store costs at demands one through nine. If a transition credits m new X, the ten consecutive entries starting at column nine minus min(m,9) contain exactly the child costs for all incoming demands after reduction. Values of 63 or greater denote impossibility. A finite I count is at most 55 and 63 plus 55 fits a byte. Each nonempty new row reduces n. An empty row preserves both n and d, so the reachability calculation processes nonempty current rows first within each bucket, and the reverse calculation processes empty current rows first.

### Both phases and compact storage

A half keeps the H, X and I counts according to the local checkerboard colors, with the low bit of the row nearest the cut on local color zero. Each appended row interchanges the colors of older rows. For local H counts E and A − E and I counts i and j, test both assignments.

* If local color zero represents odd chain indices, require E ≤ 28, A − E ≤ 27, i ≤ 13 and j ≤ 14.
* If local color zero represents even chain indices, require E ≤ 27, A − E ≤ 28, i ≤ 14 and j ≤ 13.

At least one assignment must remain viable. If the X counts are a and b, each assignment needs at least max(0,4 − a) + max(0,4 − b) further X. It needs one more exactly when the color that needs five has fewer than five. The implementation adds this extra unit only if every viable assignment needs it. With this minimum demand q, reject when i + j + U exceeds 27. This condition is necessary even if the two phases have different compatible continuations, since uncolored U relaxes both. The preordered next-row table includes every y with

$$
A\ge\max(0,55-|y|-B(|y|,22-u-\mathrm{cost}(x,y)))
$$

and D at most 22. Violations of the D bound receive an unreachable threshold of 57. A negative residual budget would also violate the D bound. Spent cost is at most 16 since 2u ≤ 22 + c(x). The row charge is at most 11. Construction processes at most 180,000 parent records per block, each with at most 1,024 candidate rows, within signed 32-bit prefix sums. Populations and deficits fit the 16-bit count fields.

Translate a board so column zero is occupied. Within its true width w, at least one horizontal reflection has lower exterior row t no greater than its own reflection. This implies t ≤ rev10(t) because rev10(t) is the true reflection shifted left by 10 − w bits. This choice does not change the vertical comparison. Both color assignments remain available. The generator first stores only halves whose outer row satisfies that ten-column comparison. The lower half uses the stored orientation. The upper half also restores reflected halves whenever the outer row is nonpalindromic, interchanging the local colors because the ten-column reflection swaps them. A palindromic outer row already allowed both orientations in the traversal.

Each stored record has a population, local even-site count and length through its bucket key. The first six cut-outward row masks occupy ten bits each within a 64-bit word. Any remaining masks follow separately. The generation asserts at most ten rows for every visited half. This is a checked size bound, never a condition for dropping a continuation. Loading a bucket recovers the population and even count from its key and recomputes the detached cost and both X and I counts directly from its rows. Facing sites across the cut can still increase X and I, handled when the halves are combined.

For an upper half of population A with E sites on local color zero, write H₀ for the total H count on that same color in the whole board. The lower half has population 55 − A, with 55 − A + E − H₀ on its own local color zero because the cut rows have opposite phases. The join considers H₀ = 27 and H₀ = 28.

## Joining narrow halves for S100a

Take a candidate improvement with a connected marked set K. The H half-perimeter p is at most 22. For each prefix ending in row x write u for the detached prefix half-perimeter, r(x) for its number of runs, and D = 2u − |x| − r(x). Reading consecutive rows x, y increases D by |x △ y| + r(x) + r(y), which is positive because adjacent empty rows are impossible. The first row has D at most 11, while p is at least 15 from the area of 55 H sites. The reverse D on the same row is 2p − D by double-counting the runs crossing that row. Thus the cut immediately after the last D ≤ p exists and is unique. With seam rows x, y and detached half-perimeters u, v the joint test is

    p = u + v − |x ∩ y| ≤ 22
    2u − |x| − r(x) ≤ p
    2v − |y| − r(y) < p.

### Phase and reflected layouts

Let A be the upper H count. Reversing vertically gives an upper count of 55 − A, plus |x| when D = p. Choose the larger count, retaining A ≥ 28 and, when D = p, also 2A ≥ 55 + |x|. A tie requires D = p and |x| = 2A − 55, hence 28 ≤ A ≤ 32. For a tie use the image with centroid at or above the vertical midpoint. If the upper and lower heights are h and k and the seam lies between rows −1 and 0, the test is 2 sum(y) ≤ 55(k − h − 1), summed over all H. Reversing vertically changes the sign of the displacement regardless of the new cut.

A square H box can be transposed to have no greater vertical than horizontal spread, where the spread of coordinate t is 55 sum(t²) − (sum t)². This condition is unchanged by translations and reflections. First choose the axes, then the vertical image, then a horizontal image minimizing the pair (bottom row, top row) lexicographically using integer row masks at the true width. Ties in the last two tests are retained. Occupied column zero fixes horizontal translation. The chosen bottom mask b is at most its ten-bit reversal, since that reversal is the true-width reversal shifted left by 10 − width.

Color zero in a half means that the sum of the column and the row counting from the seam is even. Lower local colors are reversed relative to upper colors. For each upper bucket of A sites with E of local color zero, the lower half has B = 55 − A sites. When its local zero population is F, the upper color zero count on the joined board is E + B − F. It must be 28 or 27. Both possibilities F = E + B − 28 and F = E + B − 27 are loaded. If the count is 28, upper color zero carries odd chain positions. Otherwise it carries even positions. This determines the phase without assuming that a reflection preserves colors.

### Count groups and slack

Let X comprise vacant sites with at least two H neighbors, and I the H sites with four H neighbors. A detached signature stores its half-perimeter, whether it reaches column zero, the seam mask, the mask of pending neighbors and both color counts of X and I. The pending mask contains an H with three known H neighbors or a non-H with one known H neighbor. Among these pending sites, exactly those facing an H in the opposite seam become additional I or X. At a seam, the X mask also contains the non-H sites outside the pending mask with a horizontal H neighbor. Such sites have at least two known H neighbors, and each non-H with two known H neighbors must have a horizontal H neighbor.

Group by half-perimeter, occupied edge and seam. Apply the exact cut, larger-count and column-zero tests to pairs of such groups. With the opposing seam known, correct the pending sites of each detached signature. In upper color order, the four byte fields of an adjusted signature are its X counts followed by 14 minus its I counts. Reject negative allowances by the high bits. A borrow remains detectable in the first negative field, since the X fields never overflow and counts of I are bounded by the 55 H sites. Within each matching group pair, equal adjusted words are grouped together.

Odd chain positions need at least four X and permit at most thirteen I. Even positions need five X and permit fourteen I. In the sum of the two adjusted words, the last two fields are 28 minus the respective total I counts. Thus the thresholds in low-to-high byte order are (4,5,15,14) when upper color zero is odd, and (5,4,14,15) otherwise. Adding 128 minus the threshold in each byte tests all four inequalities by high bits. X uses at least two exposed H sides, so its count is at most p ≤ 22. Both allowance sums are at most 28. There is no carry between fields. Subtracting the thresholds from a passing sum gives two unused X counts and two remaining plain H budgets. The latter count plain H outside I.

Each matched pair belongs to one of sixteen classes according to positivity of both X slacks and both remaining plain H budgets. A signature within a class can be reused. Take each slack maximum and each union of opposing H, non-H, X and I masks over all its partners in that class. Complementing the non-H union gives the intersection of the H masks. Thus each score call receives safe bounds for all its applicable pairs. The lower half receives reversed-color slacks and the opposite phase. Every participating signature and class points to its own consecutive range of selected layouts, using prefix sums. Concatenating these ranges within each adjusted group and class restores the two sides of each original Cartesian product, after filtering. Sorting, reuse of ranges, and removal of empty products preserve every surviving pair with its multiplicity.

### Assembly

The early reflection field constrains only the true width needed by the bottom mask. For a nonzero outer mask t, let m be the first width at which its reflection is at least t, with 11 indicating failure through width 10. Reflected values equal the ten-bit reversal shifted right by 10 minus the width. The reflection is nondecreasing with width, and equality can occur only at m. When the lower half already reaches its required width, the lower field costs zero. Otherwise it costs the number of failures at widths 5 through 9. The upper cost is the smaller of five and 10 minus the upper width. A true reflecting image always has cost sum at most five, including if the required width is below five.

The dimension table indexes the two heights and widths, both reflection thresholds and the lower equality flag. The true width is the larger of the half widths, and the height is their sum of heights. Require width at most height, sum at most 22 and product at least 64 because K has 64 sites in the H box. A width at most three permits area at most 57, so height is at most 18. Apply the exact bottom and top reflection comparison, vertical tie test and square spread test. For each retained pair reverse the ten upper rows, append the ten lower rows and seven zeros, and take 18 rows beginning at index 10 minus upper height. This window contains every H site, even with an empty seam row. The final incomplete batch is included.

### Packing identifiers and moments

Each matched pair has a unique class determined by the positivity bits of both X slacks and both interior slacks. The key is in upper color order for both halves. With 16 classes, the largest number of entries per side is bounded by 16 × 1,886,268 < 2³¹, using the same perimeter 22 census. Each pair is still scored against its own class’s slack maxima and union of possible opposing masks. Refining the classes can tighten these bounds without excluding any pair that meets all necessary conditions. The adjusted signature runs are stored by start and length instead of repeating their row numbers and computing the same run lengths later.

Within each ragged Cartesian product we use the same packed score and reflection comparisons. Padding on a short side uses a first-lane charge of 16. The first lane’s budget including its marker is 32 through 45, and either real charge is between 0 and 13. With one or two padded entries the difference lies in 0 through 29, so the marker bit always vanishes. Valid row identifiers are nonnegative and checked to be less than 2²¹. Sum the upper identifier and 2²¹ times the lower identifier at each pair position. Selecting these sums at passing positions recovers the two identifiers exactly. Splitting large rectangular products into stripes retains all their entries once each.

For the diagonal and centroid tests we number columns 0 through 9. Upper rows have coordinates −1 through −10 in order away from the seam and lower rows 0 through 9. Store the sum of x + 2¹⁰y + 2²¹ × 55(y² − x²) over occupied sites with a single offset of 560 × 2¹⁰ on the upper side. A joined board has 55 sites, so the x sum is in 0 through 495 and the biased y sum in 10 through 1055. Thus the two low fields fit in 10 and 11 bits respectively. The high field has magnitude at most 55² × 100. Signed 64-bit arithmetic recovers all three moments exactly, including when the high field is negative. Reversing the upper row array once places its seam row at column 9 of the stored array, so the existing window and tie tests are unchanged.

### Bounds and join controls

Each detached row has at most ten bits. Its half-perimeter is at most 16 from D ≤ 22 and |x| + r(x) ≤ 11. Thus the five-bit fields for detached X and I counts suffice. The signature uses fewer than 64 bits. After multiplying each coordinate sum of squares by 55 and combining moments, the largest magnitudes are below 2³¹ because each absolute coordinate is at most ten.

The pre-score census at perimeter budget 22 covered 245 combinations of A, E and F. The largest upper and lower populations of detached layouts in any one combination were 942,969 and 1,886,268. The number of signatures cannot exceed the number of layouts, and sixteen classes per signature still fit signed 32-bit indices. The sum of unfiltered upper memberships over all compatible group pairs within a combination was at most 208,220,444. The corresponding lower maximum was 73,297,024. Each temporary member list represents no more than those respective totals. Prefix counts and ranges therefore fit signed 32-bit indices, and any weighted histogram of counts used here sums exactly in binary64. The products of group multiplicities and total counters use 64-bit arithmetic. The block expansion tests its size against 2³¹ before forming indices.

There were 1,059,746,889 adjusted group pairs examined. Of these, 109,363,420 pairs survived the initial conditions, representing 145,036,294,074 physical pairs before role scoring, dimension checks and final symmetry choices. These counts give the size of the search and do not establish that all these layouts have been tested for a walk.

A separate direct comparison of 5,308,416 physical pairs in nine sample groups found 203,601 pairs passing the cut and occupied-edge checks, and 44,625 also passing the two-color quotas. It reconstructed all partner masks and slack vectors. With an all-accepting callback it reproduced the complete multiset of 25,515 assembled layouts, including tests of both phases and the treatment of vertical ties.

### Counting even H positions across the cut

The program combined.py, the width-six search and the full variant generated by [with_cap.py](../validation/with_cap.py) use this optional test. Each starts applying it when the cumulative number of candidate pairs in a group reaches twice the sum of its half counts at an assembly step. The letters N, B and L below are local to this test.

For narrow boards, let I be H sites with all four neighbors H, X vacancies with at least two H neighbors, N all even-indexed H adjacent to X and B remaining even H outside I. The odd-index color is identified by its H count of 28. Every singleton P flanked by two H (Q) has its site in X. The eight even H immediately next to a Q in the sequence (18,20,24,26,54,56,86,88, using 1-based indexing) occupy eight distinct sites in N. The two odd H 17 and 89 each have one such H neighbor along the chain (18 and 88) and one other even H neighbor (16 and 90 respectively) which must sit outside I due to a neighbor P.

There are 13 odd H without a P neighbor along the chain. All odd I must come from these. Let L be the odd I that fail to touch both N and B, meaning that the site has no neighbor in N or no neighbor in B. At most 11 members of L can come from outside {17,89}. Each member from inside that pair meets N, so its neighbor 16 or 90 must occupy an extra N site. These extra sites are distinct and separate from the eight required sites. Consequently |L| ≤ 11 + |N| − 8 = 3 + |N|. The check is optional and safe when skipped for low-volume cuts.

For computation, index each half from the cut outwards, starting at row 0. When joining halves, only X and I in row 0 can change. Therefore only N and B in rows 0 and 1 can change and only L in rows 0 through 2 can change. Precompute each half's |L|−|N| in rows 3 and higher, offset by 32 to keep byte counts positive. Pack the inner six rows from upper 2 through lower 2 as ten-bit rows of a uint64. In the head word, bits 0 to 19 hold X already eligible without a cross-cut neighbor and bits 20 to 39 hold the facing H rows. The high field at shift 48 sums both offset contributions. For I at row 0, store the sites that only need a facing H. In the even-H word's unused odd row-0 positions store empty sites with at least one neighboring H in the same half. These become X with a facing H. Only odd X are needed to compute even N. The odd positions of row 2 in the even-H and static N words supply B and N from row 3 directly to row 2. These are odd positions in the six-row word because the parity reverses between adjacent rows. Across all six rows, take the union of static N and even H adjacent to the resulting seam X to get exact N. Obtain B by subtracting I and N from the even H sites. Now test L in these six rows and include the summed outer contributions. Horizontal shifts mask column boundaries. Vertical shifts spilling past the six rows have no effect since all sites considered lie inside the six rows.

## Half tests and fifteen packed inequalities for S100a

For every genuine joined board, use the local color of the low bit in row zero as color 0. The colors alternate by column and row. The upper and lower local colors disagree on the same column, so only fields referring to these local colors swap on the lower half. O and E denote odd and even sequence positions in the actual phase.

### Conservative masks at the seam

Rows run from the cut toward the exterior. Of the H sites in the opposite row, `lo` are certain and `up` are possible. The opposite row's `x0` is an upper mask of possible X, where X means a vacancy with at least two H neighbors. Thus counting degrees with `lo` gives lower masks for X, degree at least three and interior H. Counting with `up` gives upper masks. Only row zero needs this adjustment. Intersecting H with definite degree at least three and the complement of possible interior gives rigid H of degree exactly three.

The neighbor functions for H and Q use `up` and `x0`, respectively, across the cut. A test requiring neighbors in two H masks checks one in each and two in their union. Ordinary P can instead use any site outside `lo` across the cut. Beyond the final row its neighbors are unrestricted. Two extra columns of space on each side suffice for the ordinary P steps tested. A bridge check uses two consecutive ordinary P, each adjacent to an endpoint H. The first P mask at the far edge is relaxed to any eligible P there. If a path leaves the piece, the first missing neighbor is allowed by the appropriate exterior or seam rule. Longer ordinary P gaps do not need a complete path in these tests.

### Occupancy constraints

An H is either N (flanking a singleton Q), R (bonded to one ordinary P and no Q), or U (neither). Among N, the three S positions 7, 86 and 97 also need ordinary P. All U outside the interior are limited by the plain allowances, namely 13 minus the odd interior count and 14 minus the even interior count. Unused X sites on the two sequence colors have allowances equal to the X counts minus 4 and 5 respectively. The individual half tests use upper bounds on each allowance. The final packed comparison uses the exact allowances of the joined signature pair.

A rigid H has only one possible P neighbor. At a vacancy with k rigid neighbors from this piece, at least max(0,k−2) of them must be U. Counting groups of size at least three and again those of size four gives the first charges. Rigid H belong to disjoint groups. If the charge already fills the corresponding U allowance, all boundary U of that color are in groups of size at least three. Every group must attain its minimum, so groups of size at least two force Q bonded to two rigid H, while a group of one requires that vacancy to bond to its single rigid member. Hence such a vacancy cannot serve as an ordinary P for a lower-degree H. S cannot use a forced two-rigid Q. These restrictions justify the saturation masks. An X with no omission allowance is required, and a required degree-two Q forces both flanks into N. Every ordinary P touching H needs a further ordinary P neighbor in this sequence.

After refinement, H outside possible interior that cannot be R or N must consume a boundary U allowance. Remove these forced sites before the second rigid-group count and add them individually, giving disjoint lower charges. For X, count as denied each definite X outside the Q domains. A retained definite degree-two X requires both flanks if chosen. Since no H touches two Q along the chain, each H incident to two such candidates in the piece requires an omission. A single omitted site can resolve at most two such conflicts, both on the opposite color. Add half the conflict count rounded up to the denied count. Every omission used here belongs to this piece, so separate rounding is safe. The earlier test using all definite degree-two X is valid by the same argument.

### Local sequence supports

The isolated U positions 17 and 89 require distinct R and N neighbors. U100 must neighbor N. Longer U runs have internal sites between two U, and end sites touching an internal site and either N or an odd R. The masks `mid`, `center`, `end` and the final-site alternative cover these cases. The Q flank tests follow directly from the chain.

| Q | Necessary N flanks and adjoining roles |
|---|---|
| 8 | S7 and 9 next to R10 |
| 19 | 18 next to U17 and 20 next to a U run end |
| 25 | 24 next to a U run end and 26 next to R27 |
| 38 | 37 next to R36 and 39 next to a U run end |
| 44 | 43 and 45 next to U run ends |
| 55 | 54 next to a U run end and 56 next to N57 |
| 58 | 57 next to N56 and 59 next to a U run end |
| 87 | S86 and 88 next to U89 |
| 98 | S97 and 99 next to U100 |

R32 and R33 touch each other. R36 is two ordinary P away from R33, and S86 is two ordinary P away from R83. N20 and N24 have three U between them, as do N39 and N43. Each further intersection follows one of these links or its reverse. The union of N masks covers all N, and a candidate Q with at most two H neighbors cannot have a flank outside that union. The R alternatives cover 10, 27, 32, 33, 36, the two sites 16 and 90 next to a middle U, and the three odd sites 65, 77 and 83 next to U run ends. Every H must have a role, every forced flank must be possible N and every required Q must have a Q support.

### Packed comparison

The first four fields bound omitted X and boundary U in local color order. The last eleven demand distinct sites for the indicated sets of indices. Their lower limits in order are 10 odd N, 8 even N, 1 S86, 2 for S7 and S97, 2 for R16 and R90, 3 for R65, R77 and R83, 2 for Q19 and Q87, 2 for Q8 and Q98, and 1 each for Q55, Q58 and Q38. Their masks use sequence roles directly.

At half-perimeter at most 22 there are at most 44 exposed H edges. Thus at most 22 X and at most 13 total omissions. Every boundary H contributes at least one exposed edge. In the top H row the two extreme H each contribute at least one additional exposed edge, or a singleton contributes at least two additional edges. The bottom H row contributes two more. These rows differ since 55 H cannot fit one row. There are at most 40 boundary H and at least 15 interiors. Thus the total boundary U allowance is at most 27 − 15 = 12.

Each of the first four fields uses six bits. Cap its charge at 16, which exceeds any allowed budget. Replace a lower-count test of minimum m on each side by cost m − min(count,m) on that side and combined upper budget m. This transformation passes precisely when the sum of counts reaches m. The eleven costs use widths 6, 6, 2, 3, 3, 4, 3, 3, 2, 2, 2. In each field the budget is below the highest bit and the sum of both costs is at most the value of that bit. Subtract the two costs from the budget with its high bit set. There is no interfield borrow. The high bit survives exactly for a passing inequality. Padding has first cost 16 and is always rejected.

The remaining four bits hold the width reflection inequality. Let t be the lower outside row and r its reversal in ten columns. If the reflection test already passes at the lower width, the lower charge is zero. Otherwise the charge is the number of failing widths from five to nine. Since t passes at width ten and the reflected value increases with width, a charge c greater than zero implies the first passing width is 5+c. An upper width w contributes min(5,10−w). A sum above five would make both widths too small. The two charges together are at most ten, so the same high-bit test works with starting value 13. Testing this before the full geometry step can only remove impossible orientations.

The algorithm sorts and batches the same products as the [earlier S100b computation](../../s100b-optimized/candidate/README.md). Bucket boundaries depend on floating-point logarithms only for grouping. Each product is processed once, split into stripes if needed, with the two original offsets and lengths preserved. In the packed comparison the padding sentinel rules out all positions beyond the unpadded ranges. In the uncompressed testing path the index bounds are checked directly.

## S100a in the 11 × 11 square

This case assumes the separate connected-core reduction. Let H be the 55 H sites, Q the nine singleton P sites flanked by H, and K their union. The S100a sequence has 39 bonded HH pairs. The odd positions include 28 H, 4 Q and 13 H with no bonded P. The even positions include 27 H, 5 Q and 14 H with no bonded P, counting the terminal H. There is no QHQ subsequence.

### Equality at the perimeter bound

For a finite set A write p(A) for its half-perimeter, equal both to twice the population minus the number of internal grid edges and to the total number of runs over all rows and columns. An improvement has p(H) ≤ 22. Each Q has at least its two bonded H neighbors, so p(K) ≤ p(H), with equality only when each Q touches exactly two H and no two Q touch. The two H neighbors put Q inside the H box. Connected K spans every row and column, so an 11 × 11 box forces p(K) = p(H) = 22. Every K row and column is an interval. Consecutive K rows overlap, as do consecutive K columns. All H neighbors of any Q are its bonded flanks, so no H touches two Q.

Call a non-H site with at least two H neighbors an X. It has exactly two. Outside K, opposite H neighbors would force it into K by the interval property. Inside K the assertion holds for every Q. Write X also for the count of these sites. Let S count the Q with opposite H neighbors. Let D count 2 × 2 windows containing just two diagonally opposite H, with the other two sites arbitrary non-H.

Each D window has exactly one Q. Without a Q its two K rows would be disjoint, as each interval stops at the missing corner on its side. Two Q would share an H. Both vacant H corners are X sites and each is unique to its D window because its two H neighbors determine the window. Thus X ≥ 9 + D. If c₁ and c₃ count windows with one and three H respectively, the X sites with perpendicular H neighbors give

    c₃ = X − S − 2D.

The 64 K sites have 64 − 11 vertical edges. Each overlap of consecutive rows of size t contributes t − 1 full K windows. Hence there are 53 − 10 = 43 full K windows. Only a Q with perpendicular H neighbors can belong to a full K window. It belongs to exactly one unless it is in a D window. A full K window has at most one Q since adjacent Q are impossible and diagonal Q would share their H flanks. The number f of full H windows is therefore 43 − (9 − S − D) = 34 + S + D.

There are 110 − 22 = 88 internal H edges. Sum over all 2 × 2 windows the number of H minus twice the number of internal H edges in the window, plus four for a full window. A site is counted four times and an edge twice. Comparing the sum by window type gives

    c₁ + 2D − c₃ = 4(55 − 88 + f) = 4(1 + S + D).

Let I count the H surrounded on four sides by H. These must have no bonded P, so I ≤ 27. The excess E of exposed H sides over the number of boundary H satisfies E = 44 − (55 − I) ≤ 16. Let T count H with exactly two opposite H neighbors, J the H without any H neighbors. Pairs of consecutive exposed sides at one H count c₁ + 2D. At a boundary H with d exposed sides such pairs contribute d − 1, except that opposite exposed sides contribute one less, and an isolated H contributes one more. Hence

    E = c₁ + 2D + T − J = 4 + X + 2D + 3S + T − J.

Each isolated H needs a Q neighbor by connectivity. That Q must be straight or in a D window since any full square around the Q would give this H an H neighbor. No Q serves two isolated H since that would be an entire three-site component of K. Thus J ≤ S + D. Combining inequalities gives

    16 ≥ E ≥ 13 + 2(S + D).

So S + D ≤ 1. A single straight Q or diagonal window is possible in this relaxation whether or not an H is isolated. The argument so far also applies to rectangular boxes of width plus height 22 because the full K window count is then 64 − width − (height − 1) = 43.

### The two square graphs

Use coordinates 0 through 10 with the top row at 0. In a K interval, any Q strictly between its ends must be straight because the adjacent K sites cannot be Q. A straight Q is alone on its perpendicular K line because it has exactly two neighbors in K. Both graphs use H intervals for all nonempty rows.

* For S = 0, the H rows and columns are nonempty intervals. Two consecutive H rows either overlap or stop one step short of overlap, since the K intervals must overlap and a K edge across the rows cannot have Q at both ends. In the latter case the two H endpoints occupy opposite corners of a D window. The graph permits such a transition whenever it respects the column order.
* For S = 1, rotate so that the straight Q has vertical H neighbors. Its row is empty of H. The two adjacent H intervals overlap exactly in the column of that Q because K fills each column interval. All other consecutive H rows overlap since D = 0. Removing the blank row makes H contiguous in each column. The program still stores the blank row in its correct position, so it contributes to the parity alternation and prevents any vertical H adjacency across it.

In either graph let [l,r] be an H interval and [L,R] the next nonempty one. Before the left extreme has been reached, L cannot exceed l. Otherwise column l disappears and must later be revisited to get to 0, since a single step between rows can miss overlap by at most one. After reaching 0 the left endpoint cannot decrease because the reintroduced column would have a gap. The right endpoint obeys the reflected rule. In particular a diagonal step to the right requires the left extreme already reached and the right extreme still outstanding, with the reverse rule for a diagonal step to the left. Before either extreme has been reached, a transition over the blank row would have to preserve all columns in the current interval, so this interval would have to be a singleton.

### Quotas on edges

The profile in `grid` consists of the last interval, flags recording the extremes reached and the occurrence of a completed blank crossing, and the subset of current H with H above and on both sides. Intersecting that subset with the next interval gives precisely the new interiors. The marker −1 records a blank row and keeps the preceding interval for the one-column intersection test. A blank row cannot start or end the board. The graph that uses a blank requires exactly one such crossing. There are no interiors on the first or last row or in either interval touching a blank.

Every bent Q belongs to a single transition across consecutive H rows. For overlapping intervals [l,r] in row y and [L,R] below, the possible Q on the left is at (l−1,y) if L < l or (L−1,y+1) if L > l. The right endpoint gives (r+1,y) for R > r and (R+1,y+1) for R < r. Each change supplies at most one Q of the indicated color. If one row is a singleton strictly inside the other interval in projection, both candidates would require its sole H. They have the same color and at most one is possible. In a diagonal transition exactly one of the two alternate corners is Q, and they have the same color. A blank crossing gives the one straight Q in the shared column. The graph credits these upper bounds on usable Q sites. Ignoring incompatibilities between different transitions only admits extra layouts.

### Traversal

The first pass in `dag` minimizes additional interiors at each remaining height, profile, outstanding total Q requirement from 0 through 9 and remaining H count from 0 through 55. It takes the minimum over outgoing edges, adding the newly determined interiors and reducing the requirement by the number of credited sites, down to zero. At height zero a valid state must have zero H remaining, no remaining Q requirement, both extreme columns reached and the prescribed blank condition. The colorless pass gives a lower bound because it ignores checkerboard allocation. Impossible entries may be capped at 63 since there are at most 27 interiors. Entry 56 holds this sentinel for negative residual population. Adding at most 11 to 63 fits the unsigned byte used in this pass.

Both checkerboard phases are included. Relative to column 0 of the top row, the target H difference is +1 if odd positions occupy the matching color, and −1 otherwise. The initial difference d is the first row's difference less that target. The next row with even-column count minus odd-column count δ changes d to δ − d, as the color reference alternates. At most one unit of this difference can be corrected per remaining row. Interior budgets and Q requirements similarly exchange colors at each step. A transition must respect each interior budget, the colorless lower bound, and leave enough H for the remaining rows, allowing the one possible blank in the straight graph. At the last row the difference, H remainder and Q requirements all vanish.

The profile has fewer than 4096 values. The remaining H, d+11, interior budgets and Q requirements fit fields of 6, 5, 4, 4, 3 and 3 bits, respectively, using maxima 55, 22, 14, 14, 5 and 5. Sorting the packed 64-bit keys and numbering distinct values merges only equal continuation states at each height. Every retained parent–child occurrence and terminal row survives the reverse sweep that removes dead states.

The helper `expand` lists each index in every requested range together with the range of origin. At one row remaining the terminal rows are grouped by source state. At each of the next two heights, prepend each destination row to its whole list of continuations. All three-row suffixes are thus grouped by state. Each eight-row prefix is combined with all suffixes of its state. The program checks the sizes of both suffix tables. Batching limits the size of intermediate arrays and never truncates an individual continuation list. Ranges and flattened indices fit signed 32 bits, with cumulative product sizes for batching taken in platform integers on a 64-bit runner.

The straight graph retains the least possible top row mask under horizontal and vertical reflection. The graph without a blank can also use transposition. These operations preserve checkerboard phase in an odd square. Taking bit x for column x, horizontal reflection gives l + r ≤ 10 for any retained top row. Both orientations of the bottom row are compared with the top row. Without a blank the same comparisons apply to the two outer columns. Each outer column and its reversal must have highest set bit at least r. Hence each extreme column first appears by row 10 − r and last appears no earlier than row r. The prefix traversal uses these necessary bounds. Ties can retain extra representatives.

Each column emitted by `square_boards` is a full H layout as eleven uint16 row masks followed by seven zeros. The sequence filters and exact placement are separate stages.

| Graph | Profiles | Edges | Three-row continuations | Layout occurrences |
|---|---:|---:|---:|---:|
| Vertical straight Q | 2,097 | 44,428 | 1,105,776 | 108,820,786 |
| No straight Q | 956 | 22,829 | 6,346,980 | 643,825,293 |
| **Total** | | | | **752,646,079** |

### Square orientation words and preliminary test

In the square join, the first eight rows are known when three suffix rows remain. The prefix contributes a 32-bit word holding the top row in bits 0–10, the first eight left-column bits in 11–18, and the first eight right-column bits in 19–26. The suffix contributes a second word holding the smaller of the bottom row and its reversal in bits 0–10, the remaining left-column bits in 11–13, and the remaining right-column bits in 14–16. Shifting and masking with 255 and 1792 gives the disjoint low eight and high three bits of each extreme column. The resulting comparisons are precisely the ones above. The same passing indices select the prefix and suffix rows, preserving order and multiplicity.

The separate function `square_preliminary` is used only on these generated 11-row arrays. Each H row is an interval or empty. A vacant cell cannot have H both left and right, so the X mask needs only the two vertical neighbors or one horizontal and one vertical neighbor. Every X in a valid layout has exactly two H neighbors by perimeter equality. The checkerboard color with 28 H gives the odd positions. On either color let a be the number of X minus the number of Q, and let c be the number of opposite-color H having two or more neighboring X. Each such H must touch an omitted X since no H bonds to two Q, and each omission can address at most two of these conflicts. Thus s = 2a − c must be nonnegative. A particular omitted X must touch at least 2 − s conflicts because the other a − 1 omissions can account for at most 2(a − 1). The code admits any omission for s ≥ 2, requires one contact with a conflict for s = 1, and requires two for s = 0. All X failing this test are required Q. Any H touching two required Q rules out the layout.

Every H bonded to Q must lie in N, the H neighboring X. Every H next to a required Q is bonded to it, so those H and the four-neighbor interiors are unavailable for role R, which needs an ordinary P neighbor and no Q neighbor. H17 and H89 are odd plain H, each flanked by distinct R and N positions. A possible position for either must neighbor both masks and at least two distinct sites in their union. At least two positions must qualify. With 13 odd plain H in total, at most 13 minus the odd interior count can be outside the interior. The last test enforces this limit for those two positions. The remaining domain and placement tests see all 18 rows including seven zeros of padding.

## Full-layout filters for S100a

These checks require only a self-avoiding walk with the proposed H set. They apply to both square and narrow layouts. Index the given word from 1. Call each P with H on both sides a Q. Each other P is ordinary. The following roles partition the 55 H and nine Q. The three S sites are a subset of N.

| Role | Indices | Odd | Even |
|---|---|---:|---:|
| Q | 8, 19, 25, 38, 44, 55, 58, 87, 98 | 4 | 5 |
| N, flanking Q | 7, 9, 18, 20, 24, 26, 37, 39, 43, 45, 54, 56, 57, 59, 86, 88, 97, 99 | 10 | 8 |
| S, flanking both Q and ordinary P | 7, 86, 97 | 2 | 1 |
| R, flanking ordinary P alone among the P sites | 10, 16, 27, 32, 33, 36, 65, 77, 83, 90 | 5 | 5 |
| U, other H | 17, 21–23, 40–42, 46–53, 60–64, 78–82, 89, 100 | 13 | 14 |

Odd indices have 28 H and even indices 27. Thus the checkerboard color with 28 H fixes the odd phase O uniquely. The other color is E. Each input column records one H set in row masks with the leftmost bit numbered zero. The batch routines keep original column numbers when slicing or compacting arrays. Trimming zero rows in the preliminary test preserves all H. An exterior site has at most one H neighbor. Thus all possible Q lie inside the rectangle and the preliminary calculations involving H and Q can use zero outside the rectangle.

### Required Q and preliminary tests

Use X for non-H sites with at least two H neighbors, Y for sites with at least three H neighbors and I for H with four H neighbors. All Q belong to X. The set F consists of X outside Y. Each selected member of F must bond to both its H neighbors. No H bonds to two Q in this sequence, so every H touched by two or more F needs at least one of them omitted. These H are conflicts. Each unused F can account for at most two conflicts on the opposite color. If b is the number of X above the Q quota on one color and c is the number of conflicts on the opposite color, the difference 2b − c must be nonnegative. If it is less than two, every omission must be an F touching a conflict, since b − 1 omissions cover at most 2b − 2. With difference zero, each omission must touch two conflicts. These last refinements enter the late filter. In the preliminary test a color with no excess requires all its X to be Q.

A required F forces both H neighbors to be N. Any other F incident to those H must be omitted. If a color has exactly its quota of possible N, every such site is forced N. In the preliminary test the N mask includes all H adjacent to X. For R exclude I, H forced by the required degree-two Q, and H of degree three with a required Q as their unique vacancy. Count at least ten odd and eight even N and at least five R of each color. These are necessary counts in upper bounds for the roles.

H17 and H89 are odd plain U sites, neither forced to be N. In sequence order H17 lies between R16 and N18, and H89 between N88 and R90. Thus each requires a neighbor in each of the R and N masks. The preliminary mask `mid` allows the same neighbor to witness both adjacencies, which only enlarges the candidate set. Both distinct sites 17 and 89 must lie in this mask. Of the thirteen odd U, only eleven others remain. Every interior H is plain, so at most eleven odd interiors can lie outside `mid`. The screen applies these tests to batches of at most 3,072 layouts, preserving the last partial batch.

### Geometry and quotas in the late filter

Rows are grouped by the first height h among 11, 13, 15, 18 retaining all occupied rows. The cyclic row count t is h + 3 for odd h or h + 4 for even h. Keep the first h rows unchanged. Map negative coordinates by parity into rows t − 2 and t − 1. Map coordinates at least h by parity into h and h + 1. Shift input columns by two. Preserve columns 2 through 12, projecting lower columns by parity to 0 or 1 and higher columns by parity to 13 or 14. Every true step projects to a step and every exterior site stays exterior. The rectangle and the one-cell fringe are injectively represented within that region. More distant P sites can collide in projection. Directions are relaxed through long ordinary P gaps and occupancy rules use only H and required Q, which remain inside. The two ordinary P bridges 34–35 and 84–85 stay on the rectangle or its fringe.

The neighbor, two-neighbor, three-neighbor and four-neighbor operations use the four translates of each mask. For two neighbor types, an element of each must be available and their union must have at least two neighbors to supply distinct choices. The operation called step provisionally allows a two-P bridge through the indicated mask. All packed site counts used before propagation fit signed eight bits. There are only 55 H and at most 56 X on a color because opposite-color H supply at most 112 incident edges. The doubled excesses also fit. The later sweeps count arbitrary masks with signed sixteen-bit sums over at most 352 sites.

All I are U. Each degree-three H has just one vacancy. Group these H by their vacancies. A group of k members needs at least max(0,k − 2) members of U because at most two H can bond to a P. These groups are disjoint. Charge one pair of counts for groups of size at least three and again for groups of size four, according to the color opposite the vacancy. These costs and I may not exceed 13 odd and 14 even U. Equality forces each such group on that color to realize its minimum. Only members of groups of size at least three can then be U outside I there. The vacancy of a group of size at least two must be Q bonded to two of its group members and unavailable to any lower-degree N. Even a group of size one needs its vacancy for a bond, so that vacancy cannot supply an ordinary P to a lower-degree H.

The late filter repeats the conflict tests including the two-conflict rule, removes further forbidden F and recounts X. Its N mask respects the shared-vacancy restriction. Every ordinary P adjacent to H along the chain needs an ordinary P neighbor because each ordinary P run has length at least two. This explains pf, free sites with a free neighbor after excluding H and required Q. A lower-degree H must respect the additional saturated-vacancy restriction. The S, R, N and U domains include all genuine sites by the preceding arguments.

### Indexed supports

H17 and H89 are odd U between an R and an N. At most 13 minus the number of odd I can lie outside I. H100 is an even U adjacent to N. In the longer U runs there are eight odd and six even internal sites with two U neighbors. There are three odd and seven even ends with distinct neighbors in the internal sites and in N or odd R. All I must have one of these U roles.

For the Q supports, every flank is N. DR, DU, DM and DD refer to flanks adjacent to R, a long U end, a middle U at 17 or 89, and N respectively. All pairs below require distinct neighbors.

| Q | Flank supports |
|---|---|
| 8 | S and DR |
| 19 | DM and DU |
| 25 | DR and DU |
| 38 | N adjacent to H36 and DU |
| 44 | two DU |
| 55, 58 | DD and DU |
| 87 | H86 and DM |
| 98 | S and N adjacent to H100 |

H36 reaches H33 through a two-P bridge, and H33 touches the other R at 32. H86 reaches R83 through a two-P bridge, with H83 adjacent to a U end. Similarly H9 touches R10 and H26 touches R27. The refinements intersect provisional masks with these supports. A union of index domains on either color must contain at least as many sites as there are indices, by injectivity. The Q union contains every required Q and obeys the degree-two conflict rule. Every forced N must be covered by an N domain and every H by some H domain. The masks for the indexed propagation preserve all positions by this reasoning.

### Propagation and reservations

Ignore the initial P prefix through position 6. Pair position i from 7 through 53 with position i + 47. The two have opposite colors, so placing their domains together in one mask preserves membership for each one. A step changes checkerboard color and advances both chains independently. The H53–H54 bond is imposed across the join in its correct colors.

Each sweep intersects the next domain with the sites reachable from the preceding one. Four arrival masks prevent immediate reversal by requiring an arrival from any direction other than the reverse of the intended step. At indices in 11–15, 28–31, 66–76 or 91–96 the direction is forgotten because long P stretches can fold back in projection. At other indices a reversal would contradict self-avoidance. Indeed, at an H or Q all actual neighbors are in the rectangle or its fringe. At a short-bridge P both actual chain neighbors are in that region too.

After each pair of sweeps the unions on each parity must satisfy the quotas for Q, N and R together with N. Equality reserves all sites of the union for that group. Thus mandatory Q sites must remain in the Q domains and are removed from ordinary P choices. Reserved N sites cannot be R, and reserved R or N sites cannot be U. Every H must be covered. A required site supported in only one packed mask forces its index on that color. A singleton on a required site excludes every other index there. All these restrictions preserve a genuine walk. Three rounds are used before the optional refinement in the full search. Any missed deduction merely leaves more layouts for exact placement.


#### Compact representation of the role masks

For each h in {11, 13, 15, 18}, the projected rectangle has t = h + 4 − (h mod 2) rows. The role filter computes masks over the first h rows wherever possible. Any site outside these rows touches at most one H, so every H, X and Q lies inside these rows. With that support, a neighbor operation within the first h rows treats the adjacent outside rows as zero. In particular this applies to all degree tests on H and X subsets. Any intermediate neighbor mask used as input to another compact neighbor calculation has already been restricted to a subset of H or X.

Ordinary P sites may leave those rows. The free mask includes all t−h exterior rows before taking neighbors, and ordinary P calculations use all t cyclic rows. For a compact mask the helper exterior computes its full projected neighbor mask. Row h receives the last compact row, rows h+1 through t−2 are empty and row t−1 receives row zero. Saturation colors extend over the full alternating checkerboard. This preserves both ordinary P reachability and the two-P bridges. Every retained H and Q mask receives its exterior zero rows again before propagation. Larger batch sizes change only the grouping of independently checked boards.

#### Shorter directional computations

The two packed indices i and i+47 occupy opposite checkerboard colors, so the step operation propagates each separately. The simple neighbor union is exact for either index j that lies in an extended gap (where incoming directions were already discarded) or whose adjacent indices j−1 and j+1 have different letters. In the latter case an immediate reversal would place H and P on the same projected site, impossible because every P domain excludes H. The tuple _reverse lists precisely those i in 8 through 52 for which at least one packed index needs directional information. Its partner may require forgetting directions on an extended gap. This occurs for the extended indices in _reset where both adjacent letters coincide. Any other partner already precludes reversal. The sweep thus computes the same domains as full directional propagation with resets on every extended position.

### Branching on four Q positions

The base filter runs three rounds. For its survivors the refinement starts again from the role masks. It considers Q25, Q38, Q19 and Q87 in that order, running respectively two, two, two and three propagation rounds after fixing them. Restarting is safe because each filter separately preserves every true placement.

For index p the packed slot is 7 + ((p − 7) mod 47). The two positions in this slot lie on opposite checkerboard colors. Intersecting with O for odd p or its complement for even p therefore extracts just the desired position. The mask rows are unsigned 16-bit words with bit c for column c, so making a contiguous little-endian array per board and unpacking low bits first gives exactly the site numbers 16r + c. Enumerating all nonzero entries gives every board and site choice, including the true one if there is a walk.

A fixed Q has two H neighbors, so it lies inside the original H rectangle. No other walk position can project onto that site because the projection preserves each interior coordinate and sends all exterior sites outside. Thus that bit can be removed from every slot and added to the required Q set. In the selected slot, intersecting the remaining mask with the opposite color keeps its packed partner unchanged. The fixed bit is restored on the chosen color, leaving exactly that one choice for p. The same propagation rules now apply to the restricted masks. By induction on the four choices, each true walk retains a branch with every true position. Each branch keeps the input board number, and the union of surviving board numbers is sufficient for subsequent exact placement.

Each refinement batch contains at most 8192 boards. A Q candidate set of a single color has at most 56 sites since there are at most 28 opposite-color H with at most four incidences each and a candidate uses at least two incidences. Each split therefore enumerates at most 458,752 board and site pairs. The two arrays of 64-bit indices together use at most 7 MiB. Expanded domains are processed in chunks of at most 8192 columns, with recursion depth four, so the branch tree is never allocated as a Cartesian product. One full 47-slot domain block uses at most 47 × 22 × 8192 × 2 bytes, or about 16.2 MiB.

Both streams of the full program collect the survivors of the three-round filter for branching. The program flushes pending batches when it reaches the batch size and after the last layout of each stream. Every survivor of branching goes to exact placement. The same refinement is used in combined.py and in the separate width-six check. The runner-tested bound49.py takes all three-round survivors directly to exact placement.

## Exact S100a placement

This argument concerns a complete H layout passed to `place`. All sequence indices below are one-based. The solver uses 18 input rows and accepts up to 12 columns so that it can also exercise both orientations of the published witness. The actual search uses at most 11 columns. Integer row masks have bit zero on the left.

### Geometry and phase

The solver places the layout inside a 25 by 30 array with at least six cells of padding on each side. The six leading P cannot be farther than six steps from H7. A position inside any internal P run is at distance at most six from one of its two H endpoints because the longest such run has 11 P. Thus every solution has a representative in this array. The 25-column stride is odd, so parity of a linear address is the checkerboard color.

There are 28 H on odd sequence indices and 27 on even ones. A layout of 55 sites therefore determines which checkerboard color is odd. Both possible determinations are supported. The number of Q, meaning singleton P between H, is four odd and five even. All must be in X, the non-H sites with at least two H neighbors. If either color has exactly its required count in X, every site of X of that color must carry Q. These required sites form `req` and cannot carry ordinary P. A member of `req` with exactly two H neighbors must use both. The set of H thus forced to bond to Q is `locked`. No H in the sequence bonds to two Q, so two such requirements on one H are impossible.

A plain H has no P chain neighbor. This includes the final site 100. The plain quotas are 13 odd and 14 even. Interior H with four H neighbors are necessarily plain. The remaining allowances `so` and `se` count exactly how many boundary H can be plain. The search decrements and restores these allowances for the appropriate checkerboard color.

### Necessary site domains

A shift by one bit or by one stride includes the corresponding lattice neighbor. The functions `_near` and `_two` use unions and intersections of the four shifts to require at least one or at least two such neighbors. An extra adjacency at an array boundary in an upper bound can only enlarge a domain. Occupied H and all their direct neighbors are separated from those boundaries by the padding. The actual walk search uses exact unit neighbors in `_NEAR` without horizontal wraparound. In a requirement for neighbors in two masks, the candidate must touch both and have two distinct neighbors in their union.

The first ordinary P outward from any H is next to another ordinary P, including at the prefix. Hence `bridge` contains it. This mask consists of sites outside H and `req` that touch H and also touch another site outside H and `req`. This justifies `accessible` for H with an ordinary P neighbor. Every internal plain H has two H neighbors and cannot be locked. Site 100 has one H neighbor. Both domains account for the possibility that a color has no plain allowance on the boundary. A regular H with one ordinary P and one H neighbor is accessible, has an H neighbor and cannot be locked. A solo H at 7, 86 or 97 touches X and an ordinary P and has at most two H neighbors. Every other H bonding to Q touches both X and H.

The rest of the H domains follow by intersecting those necessary roles with the neighbor roles imposed by the sequence.

| H indices | Required neighboring roles |
|---|---|
| 17, 89 | A regular H and an H bonding to Q |
| 16, 90 and 18, 88 | A member of the preceding mixed role |
| 21, 23, 40, 42, 46, 53, 60, 64, 78, 82 | At least one internal plain H |
| 22, 41, 47–52, 61–63, 79–81 | Two internal plain H |
| 20, 24, 39, 43, 45, 54, 59 and 65, 77, 83 | A plain H that touches another internal plain H |
| 9, 26, 37 | A regular H |
| 10, 27, 36 | An H bonding to Q, with at least one H neighbor |
| 32, 33 | A regular H |
| 56, 57 | Another H bonding to Q, with at least one H neighbor |
| 99 | A possible endpoint at 100 |

The two pairs of ordinary P at 34–35 and 84–85 are in `bridge`. Each must also touch the corresponding H domain. Every Q is tested for two distinct neighbors from the two requisite H domains. For instance Q19 touches H18 and H20, and Q44 touches two distinct members of the domain containing H43 and H45. The tests use supersets, so satisfying these tests alone does not imply a placement.

Starting at site 7 in the odd color, a forward sweep restricts each subsequent domain to neighbors of its predecessor. A backward sweep does the same in reverse. The longer ordinary P runs allow any site outside H and `req` in these sweeps. For a valid walk, each true site survives by induction in both directions. Any missing required site or deficient union of Q domains rules out the layout.

### Checkpoints in the placement order

The first 68 assignments cover every H, every Q and both two-P bridges. The construction of `_PLAN` checks this coverage and verifies that the five omitted runs fill out the sequence. At each checkpoint the union of the still unassigned H and Q domains must contain every unused H and every unused required Q. Every remaining Q still has both its H neighbors unplaced. The code checks this property at initialization. Therefore `openQ`, consisting of unused sites in the remaining Q domains with two unused H neighbors, must include every remaining Q. The available H neighbors of these sites must supply two distinct H per Q on the opposite color. This follows from the absence of any Q–H–Q subsequence.

For a remaining H, any H neighbor on the chain is either unassigned or among the exposed assigned anchors in this table. This follows by inspecting the assigned indices.

| Assignments made | Exposed assigned H indices |
|---|---|
| 8, 20, 24 | 83 |
| 30 | 54, 59, 83 |
| 44, 48 | 45, 54, 59, 83 |

Thus `av` is an upper bound on available H neighbors. Before checkpoint 48 each remaining interior site needs two H neighbors in this mask, with at most one exception on the even color for site 100. Any H with no such neighbor must still be eligible as solo. At checkpoint 48 all remaining H are internal plain or regular. Every one must have at least one available H neighbor, and every one without two must be eligible as regular.

### Completion

The recursion tries every currently unused candidate site. With no assigned chain neighbor it enforces the correct color. Otherwise it uses the exact neighbors of one assigned chain neighbor. It can additionally require Manhattan distance at most the index difference to another assigned site, with matching distance parity. Every lattice walk obeys this bound. The shifted diamond masks include every such candidate because offsets for true grid displacements are linear in the row and column differences. A difference of one enforces exact adjacency when the second immediate neighbor is already assigned. The H sites are far from row boundaries, as are the Q and the ordinary P in the two short bridges. For the deferred gaps the last step to an H endpoint likewise has no wraparound.

The remaining ordinary P runs are 1–6, 11–15, 28–31, 66–76 and 91–96. The routine `_finish` orders the two-ended gaps by remaining distance slack and tries the prefix last. It enumerates unit steps through unused sites, backtracking across gaps and testing reachability of the far endpoint for each two-ended run. Every H site is occupied before this stage. Finally `_check` verifies distinctness of all 100 positions, equality with the prescribed H layout, and exact unit adjacency. A positive return gives the 99 moves. A negative return means that all branches failed.
