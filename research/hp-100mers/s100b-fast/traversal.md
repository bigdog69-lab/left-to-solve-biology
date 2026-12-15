# Second traversal of the narrow graph

The threaded reference in `narrow.cpp` operates on the original [row graph](../docs/rows.md). It does not use the two-list join or the half-board filter. These changes affect how quickly the graph can be traversed.

## Accounting and cached suffixes

Expanding the root until each job has fewer than 20 million suffix paths partitions the full paths by their initial arc sequence. Reflection depends on the parity of reflection bits already traversed. Each job stores that parity, its actual rows and their union. Job order and thread assignment have no bearing on which paths are covered.

For a vertex with at most 128 suffixes, at least 256 incoming paths and maximum suffix length six, the scanner may cache the complete continuation list. A vertex reached only via other cached vertices needs no cache entry. For each of the two input orientations, `fillcache` expands every arc in the same orientation convention as the generator. Each list has exactly the stored suffix count, checked at build time. Each record stores the actual rows, their union and the length. Unused row slots are zero. The graph depth is at most 17, so writing up to six slots after a nonterminal prefix fits the 24-element work array.

The scanner counts all paths represented by a rejected subtree or a cached vertex. At an expanded vertex it removes the provisional subtotal and sums the children. Per-job and whole-run consistency are checked with assertions. The full orientation count is also checked against the earlier traversal. Accounting alone cannot validate a pruning rule.

## Subtree bounds

Let t denote the first row, rev the ten-bit reflection, and w the width of a completed left-aligned board. The top row must be at most its own within-width reflection, namely rev(t) shifted right by 10 − w. This expression is monotone in w. The minimum permitted width is tabulated, using 11 if no width works. For a last row b the top must be at most both b and the within-width reflection of b. Therefore it cannot exceed min(b,rev(b)), which is invariant under ten-bit reflection. Its maximum over all possible last rows supplies the subtree bound mx.

The suffix mask always is the intersection of the column unions of all continuations. The mask maybe is their union. At an arc, form the child's mask in the arc frame and OR it with that arc's row. Then take the intersection or union over arcs. This recurrence follows by distributing a fixed set over intersections and unions. The empty continuation contributes no columns. Union with the actual prefix now gives lower and upper bounds on occupied columns. A missing low bit in the upper bound rules out left alignment.

The shortest and longest continuation lengths give bounds on the height h. The lower width bound includes the top-row restriction. The upper width bound also uses w ≤ h and w + h ≤ 22, substituting the largest and smallest possible h respectively. An empty width interval is impossible. Cached records use the actual final dimensions instead of bounds.

## Leaf tests

The full comparison tests the top row against all three other images under horizontal and vertical reflection. On an equality it takes the lexicographic minimum over complete row lists. For a square, the first row is compared also to each extreme column and its reversal. A least image always survives, with the two checkerboard quotas unchanged. The canonical counter precedes this extra square test.

The [new full-board filter](v2.md) precedes the [original necessary tests and exact chain placement](../docs/placement.md). Every board that can still improve the score is sent to the same placement routine as before, including all the ordinary P sites. A successful placement causes the run to fail and prints the walk.
