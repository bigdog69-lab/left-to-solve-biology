# The 11 × 11 case with matching across transitions

This note modifies the square generator described in the [earlier S100a coverage argument](../../s100a-optimized/candidate/README.md), sections “S100a in the 11 × 11 square” through “Square orientation words and preliminary test.” The two geometric graphs, phase choices, interior limits, orientation rules and all walk tests are unchanged. The profile also records which H endpoints can still be used in a maximum matching across row transitions. This replaces the earlier 12-bit limit. The maximum profile index is 8,668 and occupies bits 25–38 of a 64-bit key. The six smaller fields below bit 25 still occupy 6, 5, 4, 4, 3 and 3 bits. The largest uncolored layer contains 8,669 × 10 × 57 = 4,941,330 entries. The lower-bound table is calculated in blocks of profiles at each height, each using the completed previous height.

### Why a matching is necessary

Every X is a vacancy with exactly two H neighbors. Choosing a Q at that X commits both neighbors to be its two flanks. No H can touch two selected Q, because the sequence has no QHQ and in this case all H neighbors of Q must be bonded to it. Thus each X is a possible edge between its H neighbors and the selected edges form a matching. A bent X uses H from consecutive rows. In the straight graph the vertical straight X uses the shared column across the unique blank row. Skip that blank for numbering nonempty layers in the matching graph. Every edge then joins consecutive layers. This graph is bipartite by layer parity. Independently, the endpoints of an edge have the same checkerboard color, opposite the X color, so the two X colors occupy disjoint vertex sets.

The implementation forms these edges using the two row masks. For a vacancy in the upper row the potential site is the intersection of the shifted upper mask with the lower mask outside the upper mask. Its neighbors are the source of the shift and the facing lower H. The lower-row construction interchanges the masks. A transition between overlapping intervals has at most one such corner per changing side. A diagonal transition has two alternative corners with the same two H endpoints. The blank crossing uses the single common column of the H rows. The physical parity of each X includes the blank row even though its matching layer number skips the blank.

### Why it suffices to retain maximum matchings of each prefix

Fix either X color. Among maximum matchings on the whole graph, choose one lexicographically maximizing the counts of edges wholly within each successive prefix of nonempty layers, starting with the shortest prefix. Every restriction is maximum in its prefix. Otherwise there is an augmenting path in the prefix. This follows, for instance, by taking the symmetric difference with a larger matching of the prefix. Its two endpoints have opposite layer parity. At most one can be in the last layer, so at most one is matched to an edge leaving the prefix. Flipping the path and removing that exterior edge if necessary preserves or increases the global matching size.

For every earlier prefix, edges along the flipped path internal to that earlier prefix occur in path intervals. Intervals with both endpoints on the earlier prefix’s last layer have even length and equal numbers of added and removed edges. Any interval containing a path endpoint begins or ends at an added edge and has nonnegative change. Thus no earlier prefix loses an edge, while the augmented prefix gains one, contradicting the choice. The same argument applies to every possible continuation of a row history.

### Updating the profile

Retain the family of masks of used H endpoints on the last nonempty row among matchings that attain every prefix maximum. The empty starting mask is zero. A blank row carries the preceding family forward. On a transition, discard each edge unavailable with every incoming mask. Take both remaining edges when their old and new H endpoints are distinct and some incoming mask permits both. Otherwise take either available edge separately, or take none if neither is available. If two are individually possible but mutually incompatible, they have the same X color. Indeed the two color subgraphs are vertex disjoint and can always realize their choices together. Record the possible new endpoint masks and count the resulting increments for the appropriate colors. This computes the maxima by the preceding argument. It never commits to the particular edges of one hypothetical walk. The resulting upper bounds must be at least the required Q counts on each color.

If neither extreme has been reached and a blank is unavailable, both endpoints of the interval can only move outwards. Only the outermost H on each side can meet an edge across the next transition. If the row is a singleton and both extremes have already been reached, no further outward or diagonal transition is available. The mask called `use` in the program retains all possibly relevant endpoints in these cases. When a blank is possible, it conservatively retains the entire row. If an incoming maximum matching leaves every relevant endpoint free, the single zero mask suffices for all subsequent transitions. It represents a history no more restrictive than any other at the next transition. Only this representative must be retained.

| Graph | Profiles | Edges | Three-row continuations | Layout occurrences |
|---|---:|---:|---:|---:|
| Vertical straight Q | 8,669 | 173,354 | 922,348 | 19,229,638 |
| No straight Q | 3,214 | 82,414 | 6,826,737 | 224,183,142 |
| Total | | | | 243,412,780 |

The new counts cover only the square case. The generator checks both sizes before the search finishes. No global interval follows from the square case alone.

### Independent checks

The script `verify.py` constructs the two transition graphs from the program. With a fixed seed it samples 8,192 paths of ten transitions in each graph, including partial histories that need not meet the area and endpoint constraints of a complete board. An independent routine lists vacancies with two H neighbors directly from their coordinates and computes a bipartite maximum matching of the H pairs for each color using augmenting paths. The matching sizes agree with the sums of the transition increments on all 16,384 paths. The sample contains 2,511 diagonal transitions and 7,770 blank rows. It also checks the local update on 189,636 cases from the exhaustive 5 × 5 geometry controls in the earlier work. These comparisons support the matching argument and do not replace it.
