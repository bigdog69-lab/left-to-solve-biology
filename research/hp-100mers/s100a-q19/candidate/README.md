# S100a with Q19 fixed before joining the halves

The [program](run.py) searches for a counterexample to the proposed limit of 48 contacts. It can report that limit only after every case has been resolved. The [test results](../README.md) distinguish complete runs from partial checks. The [previous coverage argument](../../s100a-families/candidate/README.md) and the proofs it links cover the square and narrow geometry, earlier half tests, pairing by families and exact placement. This note explains the changes.

Q19 is the P at position 19 between H18 and H20. Fixing that one position on a half-board restricts the rest of the walk before the program generates any individual pairs of layouts. A second test after assembly still tries all surviving Q19 positions when the branch count is affordable.

## Q19 before pairing

Use the earlier necessary tests to obtain half-board domains. Q denotes a P between two H in the chain. An X is a vacant lattice site with at least two H neighbors. H sites flanking Q are N. H sites flanking ordinary P but no Q are R, and the remaining H sites are plain. All chain indices start at one.

### When to branch

One half can occur in several allowance classes. For each signature and class, the census accumulates the number of potential opposite members over the adjusted groups using that entry. This is a heuristic for deciding where the extra checks will be most useful. Both the branched and unbranched checks are necessary conditions. Either decision preserves any genuine solution.

The [implementation](run.py) selects a half entry when it has at least 128 potential partners before individual filtering. This threshold affects performance only.

The lower 40 bits of the census mask retain their original four ten-bit fields. The partner count is added only in multiples of 2⁴⁰. Every signature class pairs with each opposite member at most once, because that member determines the facing row, the adjusted group and the signed budgets. The number of potential partners is bounded by the opposite population bucket size. Even reduction modulo 2²⁴ in this heuristic would leave the low 40 bits unchanged. Bits 40 through 63 determine only whether to run the extra test. Ordering by that decision and by height before scoring is undone when the answers are written back.

### Complete set of half-board branches

Each selected half that passes the first tests has one branch for every remaining local Q19 site in its Q19 domain intersected with the union of surviving Q sites. It also has one branch for Q19 anywhere in the opposite half. The sites of a nonempty unsigned bit mask are enumerated by selecting the lowest one bit and deleting it before the next step. Thus any valid full walk has at least one branch here, even when Q19 or its neighbors cross the seam.

In a local branch fix Q19 to the chosen site and exclude that site from every other odd-index domain in this half. If the maximum H-neighbor count at that site is at most two, both H neighbors must be the distinct flanks H18 and H20. Exclude any of those neighbors in this half from all other even-index domains. In the opposite branch Q19 has an empty local domain and can occur outside. This branch never fixes any site in this half.

### Propagating from the anchor

A cell at column x and row y from the seam uses bit floor((x + 11y) / 2) in the word for its parity. Both coordinates range from 0 through 9. The unused column 10 separates row ends. Only the masks for the current position's true checkerboard color are used. A move out of color zero changes the index by 0, −1, 5 or −6. A move out of color one changes it by 0, 1, 6 or −5. A shift to an unused column cannot survive intersection with the next domain.

Each position has a local word and a Boolean for possible outside support. Outside includes the opposite half and ordinary P excursions beyond the retained rectangle. This includes a step past the last represented row, even when its index is less than nine. Use the actual ordinary P locations for this sweep, allowing unrestricted movement wholly outside. The projection used for the preliminary link tests preserves the H and Q locations and every P bonded to an H. Any ordinary P with an H chain neighbor must touch a second free P site. An internal ordinary P with no H chain neighbor cannot occupy a taken site. Neither the immediate-reversal test nor singleton tests apply to ordinary P positions.

If a step joins a local position to an outside position, the local end must be at the seam with a possible facing H, Q or ordinary P of the required type. A site on a horizontal side or the far edge can also support an exterior ordinary P. The same rule supports entry in the reverse direction. Consecutive outside positions can always support one another in this relaxation. A crossing between two H or Q positions can take place only through the seam. A move from the opposite half into the local word in that case is in the direction of increasing row index.

Sweep from 19 to 7 and from 19 to 100, then back from 100 to 7 and forward to 100. On an interior triple with no ordinary P and the same outer letters, keep the incident directions to rule out an immediate reversal in the local word. Exterior moves may be relaxed. Every real walk obeys each retained test, so induction along a sweep preserves its local cell or outside flag. Reject a branch if any position loses both.

### Required sites and role counts

In each color, a definite X lacking any local Q support must be omitted. When these omissions exhaust the allowance, every other definite X with support must be a Q. Always include the original required Q sites and the chosen local Q19. A required Q with at most two potential H neighbors forces any adjacent local H to be N. For each H, the absence of support for two of N, R and plain forces the third role. Reject a site with no role.

For Q, N, R and plain separately, a required site with one possible chain index forces that index to remain in this half at the site. One index cannot cover two such sites. When the required site count equals the number of indices of the role, every such index is local and must use a required site. A larger count is impossible. A local index forced to a single cell reserves that cell against the other indices of the same role. Ordinary P cannot use a required Q site. Repeat the role tests after another forward and backward sweep from 7 through 100.

Among definite odd X other than a chosen local Q19, only three Q labels remain available. Among those also lacking Q25 and Q87 support, only Q55 remains. The two corresponding excess counts and the unsupported-X count are each valid lower bounds on omitted sites, so take their maximum with the earlier lower bound. A site outside the possible interior with neither N nor R support charges a boundary plain H. Even H lacking support as plain H, N, H16 and H90 can only be H10, H32 or H36. The analogous odd positions after excluding H65, H77 and H83 are H27 and H33. Use the updated supports and charges for these same tests as before.

Take the minimum charge or maximum support over surviving branches for each field separately. Even if the most favorable entries come from different branches they still bound the true branch in the required direction. If every branch fails, reject the half before joining.

### Communicating the location of Q19

Let x and y be lower bounds on omitted odd X and omitted even X in one branch. In the packed join store 2x plus one if Q19 is local, and 2y plus one if Q19 is in the opposite half. For unbranched halves double the former charges with both extra bits zero. Across a valid pair exactly one half contains Q19. For either color with total omission allowance m, the sum of the two packed charges is therefore at most 2m + 1. The minimum in each field is taken after encoding and the lower half's colors are reversed as before. No change is needed to the componentwise family bound. The diagnostic interface with the shared flag off retains unscaled charges.

At half-perimeter at most 22 there are at least 88 H–H lattice edges. The 27 even H have at most 108 − 88 = 20 edges to odd vacancies, giving at most ten odd X. The 28 odd H have at most 112 − 88 = 24 edges to even vacancies, giving at most twelve even X. With four odd Q and five even Q, the respective omission allowances are at most six and seven. Encoded limits and accepted charges are at most 15. The sum of two charges is at most 30, below the six-bit field's guard value 32. The padding cost 16 still exceeds every possible first budget.

## Eliminating the two stored exterior rows

For a half in a scoring batch let r denote the last retained physical row, with row 0 at the cut. There are at least two physical rows. All H in the half lie on or before row r. Every site beyond row r touches at most one H. Thus it cannot contain Q and never contributes to a count of X, conflicts or vacancies shared by several rigid H. Computing H and Q masks on rows 0 through r with empty space beyond r is sufficient.

The first outer fringe at row r + 1 is entirely free. Each site there touches the free second fringe, so it is eligible as a first or last ordinary P. It can be reserved only by the H at the same column in row r. The test for such a reservation is that this H be rigid and its own color's plain-H allowance be saturated. This uses the reversed checkerboard color of the adjacent fringe site. Therefore the complement of the reservation mask is exactly the array named `fringe`. Every free last-row site can be a candidate in `prep` because it touches the first fringe, and every last-row site has a neighbor in `prep`. Add `fringe` to last-row support from unreserved prepared sites.

For a bridge H, P, P, H the first P may be in row r + 1 exactly above a candidate starting H in row r. It then reaches the same column in row r or either adjacent column in row r + 1. In the latter case the ending H must be in row r under that second P. If only the second P is in row r + 1, the first P lies in row r in its column. No second P farther out can have an H neighbor. The three added last-row terms are therefore sufficient. For either fringe endpoint, any reservation comes from the actual adjacent H, so there is no competing H to exclude. The ordinary tests within the retained rows still apply at every endpoint there.

For longer links only, append the unreserved first fringe and the unrestricted second fringe to the interior-P masks. The first P starts in the first fringe at each possible last-row starting H's column and never in the second fringe. The last P can enter the first fringe at any column with a possible last-row ending H. The earlier projection argument replaces longer excursions by horizontal steps and backtracks on the second fringe. Thus the two extra rows are needed only during these longer links.

In the separate Q19 propagation test, use physical rows 0 through r for packed local sites. Allow the outside state for a neighboring ordinary P along row r, in addition to the previous side boundaries, row 9 and the cut. A transition between a retained site and a site beyond row r goes through that edge. Every site omitted at the outer end is an ordinary P or vacant, so the outside state also allows consecutive omitted positions. Keeping extra outside support can only enlarge domains.

## Caching packed domains before the Q19 split

Several chain indices have the same initial mask object. A single gather into the surviving layout order gives the same mask values at each such index. All objects are still referenced by the original list during the gather. The first sweeps only read these arrays and assign newly computed masks to list entries. In particular, every directional shift, union or intersection applied to an initial mask first produces a distinct result. Before any per-index reservation, the first subset operation uses NumPy integer indexing to create independent arrays. Thus in-place restrictions in the later Q19 branches cannot change any other index.

For a step with direction tracking the four candidate masks first exclude invalid arrivals from the opposite side of a row. Only then does the next step read their union. Any earlier union that was overwritten can be skipped. If the next step tracks directions, the four candidates have each already been intersected with the destination domain. Their union is therefore a subset of that domain, making a further intersection redundant. If tracking stops, the code still intersects the union with the destination domain.

## Offline group checks

The [offline driver](../validation/upper36.py) runs the [preceding version](../../s100a-families/candidate/run.py) on all ten groups with 36 upper H sites. It partitions the two largest groups by the parity of the lower list index, keeping all upper indices. Each remaining group runs in full in one job. The two parity classes are disjoint and exhaustive. The [audit](../validation/audit.py) checks the program hashes, the grouping and the index ranges in all six logs. It sums the raw pair counts per group and checks them against the [earlier census](../../s100a-python/validation/census22.txt). It also checks for overlap with previously completed groups. The one-file program uses no external logs.
