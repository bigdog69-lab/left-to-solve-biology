# Joining the S100b width-ten row graph

This argument uses the graph from `dag 0 22` built at width 10. Its coverage and the validity of the reflection quotient are described in [the row-graph notes](../../docs/rows.md). The argument below concerns the new traversal and symmetry tests.

## A complete partition of the paths

Let P(v) count paths from the root to v, with P(root) = 1. Let S(v) count paths from v to the terminal, with S(terminal) = 1. The stored path counts give S. The downward pass in `Graph::init` gives P by adding the parent count once for every outgoing arc. Parallel arcs contribute separately. Indices decrease along each arc.

Mark an arc u to v as a prefix arc if v is not the terminal and P(u) ≤ S(v). Mark every other arc as a suffix arc. For consecutive arcs u to v to w, P(u) ≤ P(v) and S(v) ≥ S(w). Thus every arc after a suffix arc is a suffix arc. Arcs into the terminal are always suffix arcs, including ties. There is no direct root-to-terminal arc and the first arc is a prefix arc because P(root) = 1 and all live S are positive. Each full path therefore has one vertex between its last prefix arc and first suffix arc.

For each such vertex v, traverse incoming prefix arcs backward to enumerate a list of prefixes. Independently traverse outgoing suffix arcs forward to enumerate a list of suffixes. Every path ending with a prefix arc consists entirely of prefix arcs, and every path starting with a suffix arc consists entirely of suffix arcs. The list lengths are therefore

* pa(v) = sum of P(u) over prefix arcs u to v.
* sa(v) = sum of S(w) over suffix arcs v to w.

Every pair at v concatenates into one full path in the original graph. Its unique change of arc type is at v. Conversely, cutting a full path at that change recovers exactly one such pair. This proves coverage even when many paths share a vertex or several arcs lead to the same child.

The reverse arcs occupy indices from start[v] inclusive to start[v+1] exclusive. The forward suffix arcs occupy indices from offS[v] inclusive to off[v+1] exclusive. The original forward list compacts from right to left so writes cannot overwrite an unread entry. A vertex with no outgoing suffix arcs is never visited during a nonterminal suffix traversal. The implementation verifies the sum of pa(v) times sa(v) against S(root), then checks actual lengths of both lists for each included vertex. Use stride 1 and phase 0 for a complete run. If splitting the work, cover every phase from 0 through stride minus 1 exactly once with the same positive stride.

## Coordinates on both sides

An arc records a 10-bit row y and a reflection bit e. In the original forward traversal, the row is reflected when the incoming frame bit f is one. The outgoing bit is f XOR e. Reflection reverses ten bits and is its own inverse.

Both lists use the join vertex as their coordinate frame and store rows in order of increasing distance from the cut. In the suffix, emit y using the current bit, then toggle the bit by e. In the prefix, traverse backward, first toggle by e to recover the parent frame, then emit y using that bit. Each traversal starts at zero. The final prefix bit equals the XOR of all prefix arc bits. This converts the join frame back to the root frame. `joinrows` reverses the order of the prefix rows, appends the suffix rows, and reflects both halves if that prefix bit is one. This reproduces the original forward traversal for every pair. The suffix never needs the final bit of its own traversal.

The first and last rows of a full path are nonempty. Both halves are nonempty and each contains an outer row, so its column union is nonzero. The cached shift is the number of empty low columns. The cached width is the span of occupied columns, including any interior empty column. The number of empty high columns is 10 minus width minus shift. Reflection exchanges the two padding counts. The fixed row arrays have room for the entire graph path, which has at most 17 rows in the checked graph. The recursive traversal clears its scratch row when leaving each level, keeping unused rows zero.

## Orientation and dimensions

Only the root frame is used in the following comparisons. Let t and b be the top and bottom row. Let m be the smaller of the two halves' high padding counts. The union is left aligned exactly when at least one half has zero low padding. Once aligned, its width is w = 10 − m. For total height n, the two inequalities w ≤ n and n + w ≤ 22 are equivalent to |n − 11| ≤ 1 + m.

Write rev(x) for ten-bit reflection. Horizontal reflection inside the occupied width sends x to rev(x) shifted right by m. The first-row tests require t no greater than b, rev(b) shifted right by m, and rev(t) shifted right by m. For the last comparison, `Top` precomputes the largest permissible m once per prefix. Since t is positive, if t exceeds rev(t) no shift is possible, and otherwise success holds from zero through the computed maximum.

`Block::test` applies the alignment, height and first-row comparisons to 32 suffixes at a time. Its chosen orientation is the prefix flip bit. The caller masks off unused lanes in the final partial block. The returned mask is sufficient for a necessary symmetry test. In any equality case, `tied` compares all rows lexicographically under vertical, horizontal and combined reflection to enforce exactly the original tie rule. Keeping extra ties can only duplicate work. A board minimal among the four reflected orientations always survives. For S100b the two checkerboard color quotas agree, so these geometric reflections preserve the requirements.

## Reducing the two lists before joining

The scanner ORs the initial orientation masks over all prefixes to mark surviving suffixes. It keeps a prefix exactly when at least one lane survives. These two compacted lists still contain both halves of every surviving pair. The list product can include additional pairs, so `testpair` repeats the actual orientation comparisons after the later reductions.

For the site tests in `paired.cpp`, prefix rows run from vector lane 0 upwards. The suffix is reversed into lanes 31 downwards. The two lanes at the cut, 0 and 31, are vertical neighbors under cyclic lane shifts. This is the join frame with the vertical axis pointing into the prefix. No horizontal reflection between halves is needed. Each half uses at most 15 lanes by assertion. Unused lanes separate the outer edges of the two halves, and the two-bit horizontal offset leaves a margin on both sides.

Let X be the non-H sites with at least two H neighbors, and I the H sites with four H neighbors. For each half alone, `csum` stores the two checkerboard counts of X and the two counts of I. Five bits per field suffice. A complete H board of half-perimeter at most 22 has at most 44 edges from H to non-H, so at most 22 X sites. A half can acquire at most ten more exposed edges when severing the join, so it has at most 27 X sites. Each color has at most 28 H and hence at most 28 I sites. These counts apply to real members of the lists, including the exact pairs used to compute grouping keys.

The half signature combines those counts with the H mask x in its cut row and a second mask t. Let a be the adjacent row within this half, zero if absent, and l and r the two horizontal shifts of x. A bit of t is set in either of two cases.

* An H site of x has all three within-half neighbors in H. It becomes interior exactly when the facing site in the other half is H.
* A non-H site of x has exactly one within-half H neighbor. The exclusive OR of a, l and r, with their triple intersection removed, expresses that condition. Such a site joins X exactly when its facing site is H.

All changes in X and I from joining the two half boards occur in the cut rows. A half on its own cannot put an X in the empty opposite row because that row has at most one incident H per site. Thus the per-color X and I counts for a pair of signature groups are independent of the representatives used to compute them. They are given by `csum` on the union of one member from each group.

For a fixed half, candidate opposite halves having the same full counts can be pooled. OR and AND of actual H masks bound every member above and below. Likewise the OR and AND of the separate X and I masks give upper and lower bounds away from the cut. Within either half, the old X and I positions persist on joining. A possible new X is contained in the cut rows among sites outside the lower H mask with two neighbors in the upper H mask. A guaranteed new X can be added when the site is outside the upper H mask with two neighbors in the lower H mask. An upper or lower bound on I follows by applying the four-neighbor interior operation to the corresponding H bound. These are the six masks passed to the envelope test.

The first sweep fixes each suffix and tests it against pooled prefixes by exact full counts. Every survivor is entered into the list for each contributing prefix group, keyed by those same counts. The second sweep fixes each prefix and tests it against these surviving suffixes within the same key. The [envelope test](envelope.md) is necessary for every real member, so neither sweep removes a valid pair. Finally the scanner checks each surviving pair individually.

When width equals height, the square may also be transposed. The low and high extreme columns read as row masks, and their within-width reversals, give the remaining four possible first rows under square symmetries. The final square comparison eliminates a board only when a strictly smaller first row exists among these orientations.
