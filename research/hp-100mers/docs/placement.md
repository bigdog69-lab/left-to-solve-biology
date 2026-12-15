# Review of the S100b row filter and both placement searches

I found no false-negative rule or memory-bound violation under the stated input and build assumptions. This review covers the two headers below. The generation of row arrays, any upstream symmetry reductions, and other optional headers require separate justification.

| File | SHA-256 |
| --- | --- |
| `a05/filter.h` | `bb97d011efc7a807045d04f2f73968c7ed43d3ab614c6f865d29178f5081188d` |
| `a06/place.h` | `0eaf038249467527d43caeefe2b775e28f3bbc96d70c1e3cb7976489a7eff245` |

A board has 1 through 22 rows of nonnegative masks. S100b occupies only columns 0 through 10, and S100a uses columns 0 through 9. Cells alternate color with each unit step. Sequence indices here are one-based. A Q is the middle P in HPH. An ordinary P is any other P. Neither sequence contains QHQ, so every H bonds to at most one Q.

## S100b row filter

An interior H site I has four H neighbors. All other H sites form B. Exactly 13 H indices of each color have no bonded P, including index 100 in the even class. Call them plain here, combining the placement roles Plain and End. Each I must be plain. The quantities sa and sb give the exact number of plain sites of each color left on the boundary.

The following arguments match the numbered BF_NEED checks.

1. **Check 0.** Every degree-three H in R has one non-H neighbor. If it is not plain, it must bond to that neighbor. A cell shared by three such sites forces at least one of them to be plain, and a cell shared by four forces at least two. These groups are disjoint because each R has a unique non-H neighbor. The reserved counts use the opposite checkerboard color for each group center. The remaining counts da and db cannot be negative.
2. **Consequences of equality.** A zero remainder means every group has used exactly its minimum number of plain sites. A cell incident on one R must supply its P bond. A cell incident on two or more R must supply two P bonds to R. Hence an ordinary P bonded to a lower-degree H cannot occupy a saturated cell touching any R. A Q bonded to a lower-degree H cannot occupy a saturated cell touching two or more R. These are the restrictions in plow and qlow. They apply independently to each color.
3. **Checks 1 through 4.** X contains every possible Q because Q needs at least two H neighbors. The mask N contains every H bonded to Q, including degree-three sites through the unrestricted X term. D contains the eight H sites of the four QHHQ patterns at indices 17–20, 20–23, 60–63 and 80–83. Their seven Q sites lie in A. Four are odd and three even. Q20 lies in M because it has two D neighbors. The variable even retains any candidate color of Q20 for which the opposite color has at least four sites in A. Each color has four Q sites overall and therefore needs four X. If exactly four X occur on a color, every one must be Q and is unavailable for ordinary P.
4. **Check 5.** The isolated H indices 59, 84 and 87 each have a Q neighbor and an ordinary P neighbor followed outward by another ordinary P. Their H degrees are at most two. They all lie in U. The eight paired H lie in D. Of the remaining H, indices 4 and 5 make one exception of each color. Every other index is plain or bonds to a plain H. A site of W is away from I. If it is served by a plain neighbor, the neighbor must be on the boundary, and one plain neighbor can serve at most two such sites. Thus `|W_a| <= 1 + sa + 2 sb`, with the symmetric inequality for the other color.
5. **Checks 6 and 7.** H59 and H84 lie in G because they touch Q60 and Q83 respectively. Those Q lie in A and are eligible for a lower-degree H. Their H partners H59 and H84 have opposite colors. The path H84–P85–P86–H87 requires two plow sites and ends at U. It places H84 in bridge. Its color must match Q20.
6. **Checks 8 and 9.** The eight Q require 16 distinct H neighbors along the chain since there is no QHQ. Eight lie on each color in N. D must contain four H on each color.
7. **Checks 10 and 11.** All plain sites reserved in check 0 belong to R touching a triple, including the quadruple case. Excluding these sites from W leaves at most da and db plain sites in w0. The opposite-color service bound is unchanged. Separately, a plain boundary H serving two W neighbors must lie in twin. Thus the total service capacity of the opposite plain sites is at most their count plus the opposite twin count.
8. **Check 12.** A degree-two X in F selected as Q must bond to both H neighbors. Each H adjacent to at least two F therefore forces at least one neighboring F to be omitted. An omitted F can cover at most two such requirements. There are exactly `|X| - 8` omitted X.

The AVX-512 layout uses 32 lanes of 16 bits. Masked loads read the actual row count with a second load only above 16. A two-bit shift places H at bits 2 through 12. The checkerboard alternates 0x5555 and 0xaaaa. A cyclic row shift gives a usable margin above row zero and the ten or more unused rows prevent wraparound contacts between H rows. All X lie within the H bounding box because a cell beyond an extreme has at most one H neighbor. The ordinary P tests require only the first two sites out from an H or one site out from each of two H. Both margins fit. No predicate relies on artificial edge cells to force a rejection.

## Placement search for both sequences

The sequences match the second and first strings in #564 for S100b and S100a respectively. Direct expansion gives these counts.

| Count, odd then even | S100a | S100b |
| --- | --- | --- |
| H | 28, 27 | 28, 28 |
| Q | 4, 5 | 4, 4 |
| Plain including End | 13, 14 | 13, 13 |
| Solo | 2, 1 | 2, 1 |

The 28-H color fixes the odd class in S100a. S100b tries both orientations. Each X has at least two incident H edges. A color can have at most 56 X because its opposite color has at most 28 H, supplying at most 112 edges. This proves the start-array bound even before geometry pruning. H-based lists have at most 28 entries per color.

If a color has exactly its quota of X, those cells are required Q. Each required cell of degree two forces its H neighbors to bond to a Q. Two such requirements on an H are impossible. Excluding Plain, End and Regular from a forced neighbor is therefore necessary. A plain internal H needs at least two H neighbors. End and Regular need one, and Regular has a P bond. A Flank is adjacent to X and H. The H pair of QHHQ are neighboring flanks. An endpoint Q of that pattern touches one such paired H, and a middle Q shared by two patterns touches two. Solo requires an X neighbor and at least two non-H directions. These conditions justify all role masks. A placement of a Plain or End site outside I consumes one unit of its color's boundary allowance. No other role can occupy I.

The explicit order contains each H and Q exactly once and both P sites from each HPPH. Each such P is adjacent to an H, so a one-cell margin suffices. Every unanchored operation belongs to a populated start group.

| Input | Starts without an already placed chain neighbor | Remaining ordinary P intervals |
| --- | --- | --- |
| S100a | 55, 86, 97, 7, 38, 44, 19, 25, 77 | 1–6, 11–15, 28–31, 66–76, 91–96 |
| S100b | 84, 59, 20, 98, 36 | 1–3, 28–35, 50–58, 92–97 |

An anchored operation tries all unit neighbors of its nearest placed chain neighbor. A cross-distance bound follows from the number of chain steps available. If both immediate neighbors have already been placed, this bound enforces adjacency to the second one as well, because occupied cells cannot coincide. When neither is placed, skipping a distance bound to the farther side only weakens pruning. All consecutive pairs in the order are enforced when the later of their two indices is placed. Occupancy and boundary allowances are restored on backtracking.

The final fill marks every placed site occupied. It enumerates unit-step paths backward through each remaining interval, keeping previous intervals occupied and checking that a nonterminal gap reaches its opposite endpoint. The prefix has no opposite endpoint. Margins of 12 sites on every side cover the longest fill of 11 ordinary P steps from a fixed H. The 37-column stride prevents horizontal aliasing on all such paths, and 46 rows cover the stated height. H masks admit only H roles and the order uses all H, so the fill cannot consume an H site. Conversely every accepted completion is an injective walk on the specified H board.

The immutable per-sequence plans use thread-safe local static initialization. Each search object owns its mutable arrays. The returned solution string is thread-local and valid after a successful call. The optional BF_RECORD shared counters must remain disabled during parallel runs, as in the reviewed drivers.

## Checks performed

- `audit.py` compares both input strings with #564, enumerates roles and parity counts, checks distinct order entries, unanchored start types and deferred intervals.
- `audit.cpp` compiled with `g++ -O3 -march=native -fopenmp` tested every distinct rotation, reflection, shift and zero-row padding of the two supplied witnesses fitting these dimensions. Placement returned valid walks with the exact H board on 792 S100a and 1,728 S100b arrays. The S100b filter passed every S100b array.
- `alter.cpp` with undefined-behavior sanitization tested the S100b filter on 1,763 distinct H boards from valid walks obtained through local changes to the supplied walk, including the initial board. All passed.

These tests supplement the necessity arguments above. They do not establish completeness of the upstream enumeration or a global energy bound.
