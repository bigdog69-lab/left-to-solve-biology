## Chain placement and the S100a domain checks

Label singleton P residues Q. Other P residues are called ordinary. Let
X be all non-H sites having at least two H neighbors. An actual Q has two
distinct H chain neighbors and lies in X. If one color has exactly its
quota of X sites, every such site is a Q. A mandatory Q of H-degree two
forces both H neighbors to be its chain neighbors. Two such sites cannot
force the same H because the strings contain no QHQ. This also proves
that a forced H cannot serve any chain role without an adjacent Q.

The chain roles used below follow by inspecting immediate neighbors in
the relabeled strings. H degree means the number of H lattice neighbors.
A site of H degree four can only receive U or T.

| Role | Residue | Necessary conditions |
|---|---|---|
| U | H between two H | H degree at least two |
| T | Terminal H100 | H degree at least one |
| R | H between H and ordinary P | H degree one through three |
| F | H between H and Q | H degree at least one, touching X |
| S | H between Q and ordinary P | H degree at most two, touching X |

Every U, T and R excludes a forced H. The number of U and T indices
by odd and even parity is (13,14) for S100a and (13,13) for S100b.
Subtract the count of degree-four H sites of that color to obtain the
budget of U and T placements on other sites. Both sequences have two odd
and one even S. S100a has 28 odd H and 27 even H, fixing the phase of
the checkerboard coloring. S100b has 28 H of each parity and tries both
phases. The odd and even Q quotas are (4,5) and (4,4), respectively.

### Additional S100a test in motif.h

Use parity to orient the board. Masks have 32 rows of 16 bits and H
coordinates lie in columns 2 through 12 and rows 0 through 21. Vertical
shifts wrap. Two rows and columns of padding outside the H box suffice
for these checks. A Q lies inside the H box, and every two-P bridge
needs at most one site of padding on each side. Every S or R must touch
an available ordinary P with a second ordinary P neighbor. This follows
because every ordinary run has length at least two. The available sites
exclude H and mandatory Q. When the budget for one color is zero, U and
T of that color are restricted to interior sites.

Concatenated letters below mean that a site of the first role can be
followed by sites of each subsequent role in order, using unit steps.
For example, FUR stands for F touching a U which touches an R. Each Q
in the table requires two distinct neighboring sites, one satisfying
each arm. The code tests adjacency to both arm masks and at least two
neighbors in their union. Site reuse further along an arm is allowed
in this test.

| Index | Arm toward lower indices | Arm toward higher indices |
|---|---|---|
| 8 | S | FR |
| 19 | FUR | FU |
| 25 | FU | FR |
| 38 | FRPPRR | FU |
| 44 | FU | FU |
| 55 | FU | FF |
| 58 | FF | FU |
| 87 | SPPRU | FUR |
| 98 | S | FT |

The union of the Q masks for any subset of indices must contain at
least that many sites. The code tests individual Q masks, both full
color classes, and the subsets {8,98}, {19,25,55}, and {38,44,58}.
All actual Q sites remain in the union. This permits replacing X by
that union and repeating the test up to three times. For each parity,
an H touching two or more usable Q sites of H-degree two needs at least
one of them omitted. Each omission can resolve at most two conflicts.
Thus the count of such H cannot exceed twice the excess of usable Q
sites over the opposite parity's quota.

Each table arm also constrains the neighboring H. The S sites are
7, 86, 97. The F sites include 9, 26, 37 with an R on their other side,
56 and 57 with another F, 99 with T, and the remaining F with a U.
Every R touches one of 9, 26, 37 or another R or U. The resulting roles
must cover H. Counting odd and even positions gives necessary union
sizes (10,8) for F or S, (7,6) for R or S, and (15,13) for F or R or S.
H9 and H37 require distinct sites, the two odd S require distinct sites,
and H32 and H33 require adjacent R.

The positional domains cover the five inclusive intervals 7–10, 16–27,
32–65, 77–90 and 97–100. Each receives its role mask and parity. Ordinary
P indices in these intervals belong to two-P bridges. Each forward and
backward sweep requires a neighbor in the adjacent index's domain.
An internal index also needs two neighbors in the union of its two
adjacent domains. An empty domain or a collision of singleton domains
precludes a fold. Every H must be used, so a site appearing in just one
domain forces that index, and two such sites forcing one index are
impossible. Singleton sites may be removed from other nonsingleton
domains. Stopping after four rounds or earlier can only leave extra
assignments. The scalar search recomputes its own domains.

### Complete placement in place.h

The exact search places every H and Q and both ordinary P indices of
each HPPH gap. This covers 68 and 74 indices, respectively. An F
inside QHHQ must touch another F. A Q in such a pair must touch one
of these F sites, and one between two pairs must touch two of them.
Any start without an already placed chain neighbor is one of the
following indices, listed by role. Starts of each role try every
eligible site of the required color.

| Sequence | S starts | Q starts | R starts |
|---|---|---|---|
| S100a | 86, 97, 7 | 55, 38, 44, 19, 25 | 77 |
| S100b | 84, 59 | 20 | 98, 36 |

The H lists have at most 56 entries. X of either parity has at most
56 entries because each X requires two incident edges from at most
28 opposite-color H, each of degree at most four. At a continuation
all four nearest neighbors are tried. An already placed index at
chain distance k requires Manhattan distance at most k. In particular,
if both neighbors have been placed the second is checked at distance
at most one, and injectivity rules out zero. Used sites are removed
until backtracking. A U or T occupying a boundary site spends one
unit of the budget of its color.

The remaining P runs are 91–96, 66–76, 28–31, 11–15 and 1–6 in S100a,
or 92–97, 50–58, 28–35 and 1–3 in S100b. Each is grown in descending
index order from its already placed higher endpoint, avoiding all used
sites, including earlier filled gaps. A remaining lower endpoint must
be reachable within the remaining step count. All four steps are tried
at each new position. The scalar array uses stride 37 and 46 rows,
with offset (12,12). No gap exceeds 11 residues, so even the widest
allowed input of 11 columns and 22 rows cannot wrap or leave the array.
Success yields a complete injective unit-step chain. Every actual fold
can follow its own positions through all these tests.
