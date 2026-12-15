# S100a search with a lower bound for whole families

The [candidate](run.py) targets [48, 48] on the square lattice. A successful full run is necessary to return that result. See the [measurements](../README.md) for the actual outcomes. The [preceding argument](../../s100a-cuts/candidate/README.md) and its links give the coverage of the geometric search, perimeter cut, earlier half tests, placement search and symmetries. The changes are described below.

## Excluding a product before generating pairs

A family pairs a list of upper halves with a list of lower halves. The positions of the two rows facing each other and the common budgets are fixed within that product. Each member has a 64-bit word storing 16 separate nonnegative costs. The member test compares the sum of the two costs in each field with a limit. The first four fields count unavoidable omissions of Q candidates and unavoidable plain H on the boundary, by color. The next eleven store shortfalls relative to the corresponding required support counts. The top field applies the reflection test. The lower half uses the upper color convention for the first four fields.

For each side, form the bitwise AND of the member words. A bit set in this AND is present in every member. Consequently *each field* of the result is at most that field of each member. If the two resulting bounds already exceed a budget in any field, no pair in the product can pass. The AND can be strictly smaller than the numerical minimum. For example, the AND of 1 and 2 is 0. This can cause extra work but cannot cause an exclusion.

The two reductions implement this rule with reuse. First, members passing the half test are contiguous within each signature and allowance class. `_family_words` reduces each nonempty run. A class with zero survivors receives the all-ones word, the identity for AND. Second, the signature lists for a fixed pair of seam masks and adjusted counts are contiguous by construction in `Hist.record`. The run numbers come from `expand`, which repeats each successive number by its positive length. The second AND in `_floor` therefore spans precisely those contributing classes. Looking up a run several times applies the same necessary bound at each of its budgets. The length test removes every product with one side empty before checking limits.

The comparison uses a guard bit in each field. With that bit set the field starts at half its range plus the budget. The two costs together are at most 32 in a six-bit omission field, at most twice the targeted count in each support field, and at most 10 in the top four-bit field with budget five. Each budget fits below its guard bit. These bounds preclude a borrow into another field. After subtracting both sides the guard remains set exactly when the sum is within that field's budget. The logic first used on a family is run again on each surviving combination of members. This pretest is used only for the packed join with reflection information.

The [independent checks](../validation/check_families.py) cover empty classes, grouped reductions, lane boundaries and direct scalar comparisons. A [separate replay](../validation/rejections.py) intercepts the result of the family test on the two benchmark samples. For every discarded product it constructs the original member lists and applies the full packed cost comparison to all the pairs. For the diagnostic ceiling it also decodes all 16 fields separately on every combination in the two samples before the family test. It counts the combinations belonging to families with zero members passing all 16 comparisons. Any family containing even one passing member cannot be rejected in full using just these comparisons. Finer partitions or additional constraints may change the ceiling.

## Improving each half's bounds

A Q is an isolated P with two H chain neighbors. An N is an H next to a Q in the chain. An R is any other H with a P chain neighbor. A plain H has no P chain neighbor. X is a non-H site with at least two H lattice neighbors. Labels such as R33 and H33 refer to the same chain index, with the first specifying its role.

### Propagating constraints between the Q pairs

The same residue domains, ordinary-P bridge tests, and endpoint-separation labels are used as in the previous search. One separation test now uses the unions of the two endpoint domains. In a true walk, R33 has R32 as an H neighbor and R36 across the two-P bridge. Conversely R36 has H37 as an H neighbor and R33 across the bridge. In each direction those endpoints differ and lie four chain steps apart. Thus it is sufficient to pass R32 or H37 to the neighboring-site argument, and R36 or R33 to the bridge argument, then restrict R33 and R36 using this common mask. Enlarging an endpoint domain cannot remove support, including at a reserved P where enlarging the domain can only reduce the set of competing rigid H.

The first tests of the two pairs Q19–Q25 and Q38–Q44 constrain the H domains 18, 26 and 37. Propagate the consequences from 37 back to 7, then from 7 forward to 45. The ordinary P bridges on the way back are 36 to 33, 32 to 27, and 16 to 10, of lengths two, four and five ordinary P sites respectively. The reverse links apply on the way forward. H18 and H16 touch the same isolated plain H17, and H20 and H24, as well as H39 and H43, are connected by three consecutive plain H. Each updated Q must still have distinct neighbors in the two relevant flank domains. Conversely each updated flank still needs its own Q neighbor. Every step intersects a domain with a necessary support condition using the latest domains of the adjoining positions. Since each of these conditions preserves a true assignment including moves across the open cut, both passes preserve it by induction.

### Lower bounds for boundary plain H

Consider each half separately. Remove from H all possible interior sites and all possible N sites (flanks of Q). The remaining sites in `r0` must be either ordinary R or boundary plain H. Among even sites lacking H16 and H90 support, at most three can be R, namely H10, H32 and H36. Among those also lacking H32 and H36 support, at most one can be R, namely H10. Similarly, among odd sites lacking H65, H77 and H83 support, at most two can be R, namely H27 and H33. Among those also lacking H33 support, at most one can be R, namely H27.

Subtract each quota from the size of its set. Each difference is a lower bound on the number of boundary plain H sites of that color in this half. The bounds can overlap, so take the maximum of these two differences and the previous charge for that color. Swap colors if necessary to recover local phase order. Charges from opposite halves add since their H sites are disjoint.

### Grouping halves by height

Work in blocks of at most 262,144 signature occurrences. The scorer processes them in increasing order of the last occupied row, in batches of at most 16,384. It writes every decision and cost vector back at its original position, then compacts in original order. Thus all runs used by the two bound reductions remain valid. Within a batch keep rows through the last occupied row and append two vacant rows. No occupied site changes coordinates and the label arrays are restricted to those same row numbers.

For the ordinary P projection in the preceding argument, let the last retained H row be r. The first and second outer fringes are now rows r + 1 and r + 2. A maximal excursion beyond r + 1 starts and ends on r + 2. It can be replaced by horizontal steps on r + 2, inserting pairs of backtracks for the even excess length. All possible H, Q and reserved sites lie closer. The projection remains a necessary test. The exact placement stage keeps the original unprojected walk.

## Tests after assembling a layout

### Branching at chain position 19 in the packed screen

The packed screen treats chain segments 7 through 65 and 77 through 100 separately. In this screen alone, omit the connections through the ordinary P run 66–76. The general refinement and the exact placement search still use that run. Each shortened segment begins and ends at H, so every outside excursion in the packed sweeps still has an anchor on each end.

Use four rounds of necessary tests. A backward sweep goes from 100 down to 77 and separately from 65 down to 7. A forward sweep goes from 7 up to 65 and separately from 77 up to 100.

1. Sweep backward and then forward, excluding immediate reversals at H and Q centers of tested triples whose outer letters agree.
2. Sweep backward.
3. After the optional split below, sweep only from 27 down to 7, then forward over both segments.
4. Sweep backward once more.

The last three rounds exclude immediate reversals at Q centers only. At the start of each sweep, use the current domain at that index with no restriction on how the walk reached it. A valid walk continues to satisfy every adjacency and non-repetition test on the restricted segment. Discarding additional arc tests, a sweep direction or a connection through the long gap can enlarge domains. Every color quota, coverage, forced-position and saturation argument applies unchanged to such upper bounds. After each of the first three rounds, remove failed layouts before reserving saturated sets. Those reservations act independently per layout. For a fixed checkerboard color the saturated Q mask is the same for every ordinary P index on that color, so it is computed once per round. Outside states are separate from these masks.

Before the third round a surviving layout may split into copies, one for each remaining site in its Q19 mask. For an unsigned mask v, v AND (−v) selects its lowest set bit and v AND (v−1) deletes exactly that bit. These operations apply only to nonzero unsigned vector entries, with negation modulo 2⁶⁴. A failed layout contributes no copies. The optional split is skipped for the entire batch if it would create more than 65,536 copies. All unsplit layouts continue to the same two remaining rounds.

In each copy Q19 is fixed to its chosen site. All other odd-index interior masks exclude that site. Since H18 and H20 flank Q19 on the chain, their domains intersect the exact set of neighboring H on the opposite color. If that set has size two, both sites are occupied by these two distinct indices. All other even-index interior masks can exclude both. Ordinary P excursions outside the rectangle remain unrestricted by any such interior reservation.

Every valid walk that survives the first two rounds survives in at least the copy selecting its actual Q19, so further necessary conditions can be applied separately in the copies. The original layout survives if any of its copies does. All passing occurrences assign the same Boolean true to their original index, with no assignment of false by a competing copy. The later four-position refinement and exact placement are unchanged.

### Offline search of the groups with upper population 37

The [intermediate search](../validation/replay.py) has the same Q19 split with four complete rounds of sweeps from 100 to 7 and from 7 to 100. It keeps the earlier half tests and join. Each completed group or disjoint part uses this single version throughout. The [job driver](../validation/upper37.py) keeps all upper halves. For each of the two largest groups it divides the ordered lower list into even and odd zero-based indices. Those two parts are disjoint and cover the list. The other groups use every lower index in one job. The [audit](../validation/audit.py) reads the earlier audit, checks the recorded source hashes, counts, groups and completion lines and compares each raw pair total to the earlier census. This census validates the jobs and does not supply any search results to the candidate.
