# S100a width-ten chain filter

The call is `sweep::pass(rows,n)` in `extend.h`, which includes `basics.h`. This is a one-sided rejection filter for the S100a sequence. Acceptance leaves the board for the remaining checks. Each input has 55 H positions in columns 0 through 9, with 28 on one checkerboard color and 27 on the other. No perimeter equality assumption is used. The argument below shows that a genuine walk passes.

## Coordinates and operations

If n exceeds 14, the function accepts immediately. Otherwise H occupies columns 2 through 11 and rows 0 through n−1 in a 16 by 16 mask with cyclic rows. At least two rows are vacant between the last row of the board and the first. An exterior site is adjacent to at most one H. Hence every site adjacent to at least two H lies in the board rectangle, and so do all Q sites defined below. Adjacency within the rectangle and between it and its immediate fringe is exact. Distinct neighbors of any site in the rectangle remain distinct.

For extended ordinary P walks, project each coordinate independently. Keep columns 2 through 11, fold lower columns to 0 or 1 by parity, and higher columns to 12 or 13. Keep rows 0 through n−1, fold lower rows to 14 or 15 by parity and higher rows to n or n+1 by parity. Every lattice edge projects to an edge and every exterior site remains exterior. The projection need not separate different exterior P sites. The directed propagation explicitly allows a reversal at all exterior sites. Occupancy and singleton restrictions use H and obligatory Q sites, all in the rectangle. No exterior collisions can invalidate these restrictions.

`near` takes side neighbors, `two` and `th` require at least two and at least three side neighbors, respectively. `pair(a,b)` requires a neighbor from each mask and at least two from their union, exactly the condition that two distinct neighbors can be used. `step<k>(start,mask)` allows k internal sites in the specified mask between the endpoint and the start, allowing repetitions.

## Roles and saturation

O is the checkerboard color of odd sequence indices, determined by its 28 H sites. E is the other color. A Q is a P with two H chain neighbors. The sets are determined by the S100a string.

| Mask | Indices | Odd | Even |
| --- | --- | ---: | ---: |
| Q | 8, 19, 25, 38, 44, 55, 58, 87, 98 | 4 | 5 |
| N | both flanks of every Q | 10 | 8 |
| S, a subset of N | 7, 86, 97 | 2 | 1 |
| R | 10, 16, 27, 32, 33, 36, 65, 77, 83, 90 | 5 | 5 |
| U | all other H | 13 | 14 |

S requires an ordinary P as well as Q, so it has H-degree at most two. Each R needs one ordinary P. All ordinary P in contact with H along the chain have an ordinary P chain neighbor, since they belong to runs of length at least two. This gives the free-site and `pf` tests.

The degree-four H sites I are U. A degree-three H site R3 has only one available site for its possible P bond. Group R3 sites by that site, which is unique for each R3. At a group of size k, at least max(0,k−2) are U. Counting groups of size at least three and again of size four gives exactly the extra lower bound on U used in `ao` and `ae`. A negative remaining count is impossible. If that count is zero then all U outside I on that color are R3 adjacent to a group of size at least three. In addition, each group realizes its lower bound. Thus groups of size at least two must have Q bonded to two R3, and no group of positive size may supply an ordinary P to a lower-degree H. The latter fact gives `pl`. The former gives `compulsory`, and excludes these cells as Q choices for lower-degree N. The masks `sat` and `compulsory` use the opposite color from the corresponding H.

## Forced Q and conflict counts

X consists of non-H sites with at least two H neighbors. Each selected degree-two candidate in F forces both its H neighbors to be N. No H flanks two Q in this sequence. Every H incident to two or more F must therefore have at least one of its F sites omitted. On a Q color with b omissions, the number c of such conflicting H is at most 2b. If 2b−c equals zero, each omitted site must be in F and border two conflicting H. If it equals one, each omitted site must be in F and border at least one conflicting H. These are precisely the `doo` and `dee` alternatives. A site that cannot be omitted is required. A nonrequired degree-two site sharing an H with a required degree-two site cannot be selected. A color with exactly its quota requires all its remaining candidates. Recounting conflicts after narrowing the candidate sets is also valid. A color with exactly its quota of candidate N sites forces every such site to be N.

## Local paths and support counts

The U runs are 17, 21–23, 40–42, 46–53, 60–64, 78–82, 89 and 100. Sites 17 and 89 must neighbor distinct R and N sites. At least 2−so of the two are in I, since only so odd U can be outside I. The last site 100 neighbors N. Among the longer runs, eight odd and six even U are internal with two U neighbors. Three odd and seven even U are ends with one internal U neighbor and one N or odd R neighbor. The latter neighbors can be restricted to 20, 24, 39, 43, 45, 54, 59, 65, 77 and 83. The mask H43 covers both 43 and 45. These facts give the `maxcen`, `maxend`, `sides`, `center`, `end` and `whole` tests.

For Q sites the following supports concern the two flanks. Each flank in the table is N. Adjacency refers to its other chain neighbor. The implementation may use a larger mask than the stated support.

| Q | Required supports |
| --- | --- |
| 8 | S and a flank adjacent to R |
| 19 | a flank adjacent to 17 and one adjacent to a U run end |
| 25 | a flank adjacent to a U run end and one adjacent to R |
| 38 | a flank adjacent to R36 and one adjacent to a U run end |
| 44 | two flanks adjacent to U run ends |
| 55, 58 | a flank adjacent to N and one adjacent to a U run end |
| 87 | S86 and a flank adjacent to 89 |
| 98 | S and a flank adjacent to U100 |

The additional indexed refinements follow the chain in either direction. R32 and R33 are adjacent. R36 is separated from R33 by two ordinary P. R83 and S86 are also separated by two ordinary P. R10 and R16 have five intervening ordinary P, R27 and R32 have four, and R90 and S97 have six. N20 and N24, and likewise N39 and N43, have three intervening U. N56 and N57 are adjacent. A missing support eliminates that choice. Every union of candidate masks must cover at least as many distinct sites as the represented indices. Equal counts reserve those sites for those indices, in particular excluding all other H roles from them. Every required site must have some support.

## Arc propagation and omission branching

Array entries 7 through 53 pack two domains each, for i and i+47. The indices have opposite colors and every lattice step flips color, including the cyclic row edge. Consequently a one-step propagation from entry i to i+1 advances both paths independently. The link 53–54 is explicitly imposed in the appropriate color lanes. The four directional masks store allowed incoming edges. Continuing in any direction except the reverse preserves the actual walk inside the board rectangle. Exterior sites permit all outgoing directions as justified above. Backward propagation uses the same rule starting from the other end. Four rounds only remove unsupported sites. Stopping early would also be sound.

The union, quota and reservation tests in each round apply the same counts as above. A required site occurring in only one domain must be used by that index. A singleton on a required site prevents every other index from using the site. In the packed representation a site belongs to at most one of the two domains of any entry, by parity. Every ordinary P domain has required Q removed before support counting. Singleton exclusions are restricted to H and required Q.

At the end the union of all Q domains includes every actual Q. If the total excess exceeds three, the filter accepts. Otherwise `omit` enumerates the exact number of deletions on each color from all candidates except obligatory ones. Every recursive call chooses one remaining bit in increasing order on that color. It finishes O before E. Thus the actual set of nine sites is retained by some branch. For that branch, every degree-two Q must have disjoint H neighbors, the N domains may be restricted to neighbors of selected Q, R and U must avoid forced N, and ordinary P must avoid Q. Another propagation with the nine fixed Q sites preserves the actual walk. Acceptance of any branch suffices.

## Positive controls

The 24,600 distinct width-ten boards built by the narrow-case control harness from the stored walk corpus, including its translations and orientations, all passed. Of those, 19,356 exercised the active n≤14 path. These tests are supporting evidence, not a substitute for the preservation argument or an exhaustive scan.
