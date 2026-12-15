# Cached traversal and square symmetry

The scanner in `round2/fast.cpp` walks the same row graph as
`followup/scan49.cpp`. It assigns each complete path to a unique
prefix job using the same split threshold, child order and seeded
shuffle. The job count and all path totals can be checked separately.

### Subtrees and cached suffixes

Each graph vertex stores the union and intersection of occupied columns
over all suffixes, in that vertex's local frame. To compute either set,
take the child's set in the orientation specified by the edge, add the
edge's row, then take the union or intersection across edges. The
terminal suffix occupies no columns. Each vertex also stores a maximum
remaining row count. At a prefix with height n, these bounds give the
following necessary conditions.

* The union of prefix columns with all possible suffix columns must
  contain column zero or one, since only offsets 0 and 1 are needed.
* The span of columns necessarily occupied cannot exceed the attainable
  height. At a nonterminal vertex the final height is at least n + 1, so
  this span plus n + 1 cannot exceed 22.
* If column zero is impossible, only offset 1 is admissible. The maximum
  width is nine. The normalized first row must fit a width no greater
  than the attainable height and be at most its reflection in that
  width. The table `minw` gives the least such width before the height
  restriction. The analogous test at offset 0 applies when column zero
  is compulsory and the maximum height is below ten. Full width ten
  uses its own phase-preserving comparisons.

When a subtree is rejected, its stored path count is charged to the
job. Otherwise the scanner can use the usual one-row recursion or
read a list of complete suffixes. For each cached vertex, `fillcache`
enumerates all outgoing rows recursively, toggling the orientation
after each row just as in the ordinary traversal. Starting from each
of the two incoming orientations gives two contiguous lists of the
same length, equal to the vertex's stored path count. The reference
counts and caching thresholds affect only which lists are materialized.
Each list entry stores up to five true rows. Padding never changes the
reported height. Entries include the last row, column union and the
half-perimeter of the suffix alone. If the prefix ends with mask a
and the suffix begins with b, the combined half-perimeter is the sum
of their half-perimeters minus popcount(a & b). These are precisely the
new vertical H-H edges. The rule includes empty rows.

### Canonical boards

The first-row comparison for a narrow box with offset k, width w and
raw bottom row b compares the normalized top to b shifted right by k
and to the ten-bit reversal of b shifted right by 10 − w − k. The
latter is the w-bit reversal after normalizing. The cached traversal
first applies these necessary comparisons, then uses the ordinary
canonical test for exact ties. For width ten both traversals use the
same phase-preserving comparison described in the row proof.

The canonical counter precedes the extra square reductions and the
test for half-perimeter 22. For a square of width below ten, every
dihedral image admits a suitable offset. A lexicographically least
normalized image therefore has top row at most either column read
in either direction. For a ten-by-ten square the reflections
(x,y) ↦ (y,x) and (x,y) ↦ (9−y,9−x) both preserve checkerboard
phase. The top row must therefore be at most the first column read
downward and the last column read upward, when choosing the least
image under the phase-preserving symmetry group. Together with the
180-degree comparison this retains such a representative, including
ties. Half-perimeters below 22 were covered by the earlier scan.
