# S100b half-board filter

This is a necessary test for a self-avoiding walk. It can discard an entire collection of completions only if every completion fails. All sequence indices below start at 1. A neighbor means an orthogonal neighbor. Each color is one checkerboard parity.

## Inputs to Board::check

For any single completion write B for its 56 H sites, X for the non-H sites having at least two neighbors in B, and J for the H sites having all four neighbors in B. We require

- L ⊆ B ⊆ H, QL ⊆ X ⊆ Q, IL ⊆ J ⊆ I.
- On each color c, x[c] ≥ |X_c| − 4 and s[c] ≥ 13 − |J_c|.

A sequence Q is a P between two H. Its site belongs to X. Other P are ordinary P. An H is plain if it has no chain neighbor P. There are four Q and thirteen plain H of each color, by direct count in S100b. Thus at most x[c] sites in X are unused as Q, and at most s[c] plain H are outside J. Every H has at most one chain neighbor Q. Every ordinary P has an ordinary P chain neighbor and at most one chain neighbor H.

Rows occupy a cyclic array of 32 lanes. All 10 columns have at least two padding columns on either side. Each occupied row contributes at least one horizontal run to the half-perimeter, and there is at least one vertical run. Hence the contiguous nonempty rows occupy at most 21 lanes for half-perimeter ≤ 22, leaving a gap of at least 11 rows. The filter uses at most two steps into the exterior of a real board. Thus wrapping the row array preserves all sites and adjacencies needed for the test, including for a board straddling the seam.

## Forced Q and boundary costs

F consists of guaranteed X sites with exactly two H neighbors. If used as Q, both must be its chain neighbors. At every H in conf, at least one neighboring F must be unused. An unused F can account for at most two such conflicts, both on its opposite color. For a guaranteed X site of color c, dropping it costs two units of the bound 2x[c], less one for each adjacent conflict it can cover if in F. This proves the tests for a, b and req. Every H in locked must flank a Q. An H cannot flank two required F.

Every H in R has exactly three H neighbors and hence a unique non-H neighbor. At a guaranteed non-H site with k ≥ 3 such neighbors, at least k−2 of them must be plain. These charges are disjoint because each R has only one non-H neighbor. Subtracting one per tr and one more per quad on the opposite color gives u and v. Negative slack is impossible. At zero remaining slack, every plain H outside J on that color must be a charged R. Each site with k ≥ 3 uses exactly two of its adjacent R as chain neighbors. Sites with k ≤ 2 must use all their R neighbors. Consequently, on the opposite color (sat), an ordinary P touching any R cannot bind an additional H of degree below three. A Q touching two or more R cannot bind such an H either. This proves the upper domains plain, low and canQ as used in the code. Degree means the number of H neighbors.

## Roles and coverage

Here are the relevant H classes. Each expression is an upper domain for the stated positions. Function pairm requires two distinct neighboring sites, one in each argument.

| Code | Positions or necessary property |
| --- | --- |
| N | Any H flanking a Q. An H of degree below three uses canQ. |
| S | 59, 84, 87. Each touches a Q and an ordinary P, so its degree is at most two and the ordinary P lies in low. |
| U | H touching an ordinary P only among its chain P neighbors. It cannot be locked. Its ordinary P has an ordinary P neighbor, and for degree below three it lies in low. |
| M | 15, 78, 90. A plain H between N and U. |
| A | A plain H neighboring another plain H. |
| D | 18, 19, 21, 22, 61, 62, 81, 82. Each is in N next to another N. |
| J in the code | 16, 79, 89. In N next to M. |
| K | 24, 64. In N next to A. |
| r1 | 4, 5. Both are in U and adjacent. |

Q17 and Q80 need D and J, Q20 needs two D, Q23 and Q63 need D and K, Q60 and Q83 need S and D, and Q88 needs S and J. Every such domain must be nonempty. The count of guaranteed X missing their union cannot exceed the unused X allowance.

All H are plain, adjacent along the chain to a plain H, or in S, D or r1. In particular every interior H is plain, with either a plain neighbor or membership in M. This justifies both coverage tests. Finally W excludes all possible interior H, their neighbors, S and D. Of the remaining H of color c, at most s[c] are plain and at most 2s[1−c] are adjacent along the chain to a plain H outside the interior. The only exceptions are 4 and 5, one of each color. This gives the final bound of one.

## Additional tests in plus.hpp

Tighten D to DD by requiring adjacency to a candidate Q in the appropriate union, then adjacency to another such D. The eight actual D positions occur in adjacent pairs and all eight flank one of Q17, Q20, Q23, Q60, Q63, Q80 and Q83. Likewise each J flanks Q17, Q80 or Q88, each K flanks Q23 or Q63, and each S flanks Q60, Q83 or Q88. Hence NP covers all H flanking Q. An H in the ordinary-only role U is adjacent to a plain H unless it is 4 or 5, so RP covers these roles. Every locked H must occur in NP, and every guaranteed H outside NP and RP must be plain. Those also outside I consume the plain slack, giving the F0 test.

Positions 84 and 87 are joined through ordinary P85 and P86. Both P sites lie in low because each touches an S of H-degree at most two along the chain. The three-step bridge therefore includes both endpoints. One neighbors Q83 and the other Q88, justifying t83 and t88. Positions 19 and 21 are D next to D18 and D22, respectively. Those outer D flank Q17 and Q23. Thus d20 covers 19 and 21, q20 must have two distinct d20 neighbors, and outer covers 18 and 22. This gives t17 and t23.

The four odd-index Q sites, 17, 23, 63 and 83, are in odd. The four even-index Q sites, 20, 60, 80 and 88, are in even. Each chain step swaps color, so one of the two phases must assign all roles correctly. In that phase poss covers every actual Q. A guaranteed X outside poss must be unused and cannot be required. Every H flanking a Q must be in NP next to poss. The final two coverage checks follow.

The [join construction](bridge.md) supplies these bounds and retains all pairs that might work.

## Positive controls

Compile envelope_controls.cpp with assertions enabled, for example with
`g++ -std=c++17 -O3 -march=native envelope_controls.cpp -o controls`.
The default header is `plus.hpp`. The seed has score 50. The test checks self-avoidance for every perturbation before using it, then tests reflected, translated and rotated layouts at different row seam offsets, including combinations of exact and widened site and quota masks. Passing the controls is a regression check. The argument above is what justifies rejection.
