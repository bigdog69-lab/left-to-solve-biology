# S100b width-ten halves

The input is the square-lattice S100b sequence. An H set with 51 or more nonbonded HH contacts has half-perimeter at most 22 since there are 56 H and 39 bonded HH pairs. This argument concerns the connected H plus Q case with width at most 10. Q denotes an isolated P between H. Its site must have at least two H neighbors. Write X for all non-H sites having at least two H neighbors and I for the H sites with four H neighbors. Every site of I must be occupied by an H index with no chain P neighbor. Each checkerboard color must contain exactly 28 H, at least 4 X and at most 13 I.

This independent partition reuses the uncolored row recurrence. It does not call the narrow search or load its data.

## Row cost

Write |x| for the population of a ten-bit row x and r(x) for its number of runs of ones. A transition from x to y costs r(y) plus the number of ones in y absent in x. Starting from the empty exterior, this sums to the number of horizontal and vertical runs, which is the half-perimeter. A row can be empty inside the H box, but two adjacent empty rows are impossible. A row devoid of H must then contain Q, and a Q in that row needs an H on both vertical sides. Both outer rows are nonempty.

A partial board with k sites in its last row and d cost left can add at most

$$
B(k,d) = \max_{0\le j\le d} j\min(10,k+d-j)
$$

sites. Indeed, j future nonempty rows use at least j horizontal runs and leave at most d minus j additional vertical runs. In each future row, every occupied column is inherited from the current row or paid for by such a new run.

## Choosing the join

For a full board of cost p, write P_i for the row cost up to and including row x_i, c(x) for r(x) + |x|, and

$$
D_i=2P_i-c(x_i).
$$

For consecutive rows x and y the increment in D is r(x) + r(y) + |x △ y|. It is strictly positive because there are no consecutive empty rows. Every c is at most 11. A set of 56 H has half-perimeter at least 15, since the numbers of occupied rows and columns have product at least 56 and sum at least 15. Thus the first D is below p and the last D exceeds p. Cut immediately after the last i with D_i ≤ p.

Reversing the row order, the cost from the far end through the same row x_i is p − P_i + c(x_i). This follows by counting runs on the two overlapping pieces. Each run through x_i is counted twice and all others once. Consequently the reverse D at this row is 2p − D_i. Both detached halves, read from their respective outer ends toward the join, obey D ≤ 22 at every step. The bottom half has strict inequality at the join. Collecting all such prefixes once supplies the possibilities for both sides.

More precisely, take two halves of costs u, v with join rows x, y. The full cost equals u + v − |x ∩ y| because the only newly joined runs are vertical pairs across the cut. Restore the exact test

$$
2u-c(x)\le p,\quad 2v-c(y)<p,\quad p=u+v-|x\cap y|\le22.
$$

These comparisons give the unique cut above. Both halves contain their own nonempty exterior row, so each contains between 1 and 55 H sites.

## Future interior bound

At each row, the other three known neighbors of a site are the two horizontal sites and the row just read before this one. Among non-H sites, credit those with two or more known H neighbors immediately. Keep a pending mask with the following two kinds of site.

* An H with all three known neighbors H will enter I exactly if the facing site in the next row is H.
* A non-H with one known H neighbor will enter X exactly if its facing site is H.

The pair of the last row and pending mask suffices to count the increments to I and X on any next row. In this uncolored calculation a pair and its horizontal reflection have the same set of future costs, so the smaller encoding represents both.

For a reachable pair, remaining H count n, remaining cost d and unmet total X demand q from 0 through 8, U is the minimum number of additional I needed to complete the rows and meet that demand. For n = 0 a completion is possible exactly when q = 0. Otherwise take the minimum, over next rows obeying the area and cost bounds, of the new I count plus the child value with its unmet demand reduced by the newly credited X count, floored at zero. The value 63 or greater represents impossibility. Increasing n in the reverse calculation is valid because every nonempty row decreases n. Within a fixed n and d an empty row can follow a nonempty one, so the reverse calculation processes the empty-row states first.

The reachability pass visits every pair and budget required by a complete board, starting from the empty exterior. In each subsequent construction step, total additional X demand is at least the sum of the two color deficits. Thus one may discard a half when the I already credited plus this uncolored minimum exceeds 26. This never excludes a half of a valid complete board.

## Enumerating and storing

The enumeration grows from the outer end. For spent cost u and last row x, the table of next rows puts first the y requiring least population in the already generated half to satisfy the remaining area bound. In exact terms the threshold is

$$
\max(0,56-|y|-B(|y|,22-u-\operatorname{cost}(x,y))).
$$

Rows violating the bound on D receive threshold 57. Each row with threshold no greater than the current H count is considered. The new totals are checked against the H and I quotas and U. On appending a row, the new row becomes row zero of the half. This interchanges checkerboard colors for all older rows. Each half stores counts in its local frame, with the least significant bit of row zero even. For a top half with A sites and E even sites, the bottom half must have 56 − A sites and 28 + E − A locally even sites. Across the join, the two nearest rows are adjacent and their local colors are opposite.

The first nonempty row t is initially restricted to t ≤ rev(t), where rev reflects in all ten columns. For a nonpalindromic outer row this keeps one of a pair of reflected halves. The complete uncolored bound and the symmetric color quotas are invariant under that reflection. Loading the bottom list restores exactly the omitted halves by reflection, including the reversal of colors across ten columns. For a palindromic first row the traversal already includes both orientations and no copy is added. The top list may omit the restored halves because an orientation with smallest first row among the reflected boards must satisfy t ≤ rev(t) even before the right padding of its reflection is removed.

Each stored record groups the population and even count, and retains the outer-to-inner length. Its rows are kept nearest to the cut first. The first six rows occupy distinct ten-bit fields of a 64-bit word. Any additional rows are stored separately. The implementation asserts every emitted half has at most ten rows. This assertion is checked while expanding the tree, never used to suppress a continuation. On loading, the code recovers the two population fields from the bucket key, recomputes the half-perimeter and all four X and I counts from the rows, and pads with zeros. The counts X and I on each side may increase on joining. Newly credited sites can occur only in either of the two rows at the cut and are determined by the pending mask facing the other half.

For arithmetic, the largest possible row charge is 11. The constraint D ≤ 22 implies spent cost at most 16. Counts of sites and the computed deficits fit the unsigned 16-bit fields. The minimum-cost table uses bytes, where a finite interior count is at most 56 and the unreachable sentinel 63 plus at most 56 also fits. Half counts are accumulated in signed 64-bit fields. Candidate row indices and block prefix sums fit signed 32-bit fields, since a parent block has at most 180,000 entries and each row has at most 1,024 possible successors.


## Independent count of relaxed width-ten boards

This check concerns the H population, color, perimeter, X and I quotas. It omits the final placement test. Equality with the original row count checks the new partition independently of the DAG traversal.

After choosing the two populations and the two local even counts as in the join proof, group each side by its half-perimeter, join row x, pending mask t, and four detached counts X and I by color. The two nearest rows x and y alone determine the full perimeter. If both rows are empty, the two cut inequalities would require both u ≤ v and v < u, so that pair cannot enter the count. There is no other across-cut constraint on empty rows.

Only the two cut rows can acquire additional X and I sites. In the row x, the new X mask is y AND t outside x and the new I mask is y AND t inside x. Exchanging the two halves gives the other additions. Thus the joined counts depend only on the two signatures. For each ordered pair of neighboring row groups, a half can first be grouped by its own adjusted counts before taking the product with the adjusted count groups of the partner. Each accepted group pair contributes the product of its multiplicities. Separate projection to the two halves introduces no new path duplication because the perimeter cut is unique.

The top generation initially omits a first row t larger than its ten-bit reflection. For the count only, multiply the weight of each retained half having an asymmetric first row by two. Reflecting both halves of any accepted pair is a bijection between the two first-row orders. It reverses the two colors on both sides and preserves each quota, the cost and the cut. A symmetric first row already has both orientations present and receives weight one.

The side signature uses 10 bits each for x and t and five bits per count. Detached half-perimeter is at most 16, so the half has at most 32 boundary edges and at most 16 X. Each detached interior count is at most 13. The adjusted count word uses four bytes in order X on each color followed by 13 minus I on each color. When joined to a given row, any negative interior allowance is detected by a high bit in the corresponding byte. If subtraction in an earlier allowance borrows from the next byte, the earlier byte still has its high bit set and the word is discarded. Every retained allowance lies from zero to 13. In a pair, the two X sums must reach four and the two allowance sums must reach 13. Adding 124 to each X sum and 115 to each allowance sum sets a byte's high bit exactly when its threshold is reached. The full perimeter is at most 22, so X sums cannot exceed 22. Allowance sums cannot exceed 26. No byte can reach 256. The comparison reads the resulting bits as an unsigned word.

There were 136,786,219 stored halves. Even allowing both orientations of each on both sides, the total weight of possible half pairs is less than the square of 274 million, which fits in signed 64 bits. Multiplicities, products and the final sum fit this bound. The check establishes a count of relaxed paths, including symmetry copies. An energy claim also requires ruling out valid full-chain placements.

## Size of the vectorized comparisons

The supplementary computation records the number of adjusted count groups per row pair. Each group count is no greater than the corresponding number of original signatures. Arrays for products of group lengths are constructed in batches with at most 2,300,000 original signature pairs, except that one oversized row pair must be handled at once. After multiplying in signed 64-bit arithmetic and before expansion, the program checks the maximum group product and the total length against signed 32-bit limits. The group expansion uses no truncated products. The high-bit comparison after adding the threshold offsets uses unsigned 32-bit addition.

The seven optional `weighted-work` counters estimate the cost of extending this count to a search. The first two sum the top and bottom multiplicities over all successful count-group pairs. The next two count each matching group just once per pair of row signatures (perimeters and facing rows), on its own side. The last three show the total path weights in successful group pairs whose sum of multiplicities is less than 128, 512 and 2,048 respectively. These weights include reflection multiplicity. They are diagnostic counts and do not determine the result.
