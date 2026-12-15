# Joint constraints on Q19, Q25, Q55 and Q87

In the [S100a search](run.py), a Q is a P immediately flanked by two H positions. The four odd Q indices are 19, 25, 55 and 87. Positions start at one. A walk must place every one of its 100 positions on a different grid cell. A vacancy means a site outside the H set. An X site is a vacancy touching at least two H sites. Every Q occupies an X site. A domain is a set of candidate cells that must include the real cell in a feasible walk.

This round changes the half-board score and the initial screen for assembled boards. The [previous argument](../../s100a-halves/candidate/README.md) and [earlier layout checks](../../s100a-classes/candidate/README.md) explain the enumeration, parity conventions, quotas, symmetry reductions, perimeter tests and downstream placement checks. The [validation record](../README.md) distinguishes the reproduced bound from the unfinished exact run.

## Counting distinct H neighbors on a half

The nine Q positions have eighteen distinct H flanks. On one half, take the guaranteed X sites of a given color. Count them as Z. Only the sites also in the surviving Q union can hold Q. Any local H flanking one of those Q positions must belong to the existing possible N mask and touch that union of candidate sites. Here N denotes an H next to a Q in the word. Count these possible H sites once each. At the seam also count each candidate's opposite cell if the partner class permits an H there.

The resulting number Y is an upper bound on the number of distinct H sites available to flank the chosen Q positions. No other cell across the seam can be a flank of a local Q. At most floor(Y/2) of the Z sites can therefore hold a Q. At least Z − floor(Y/2) are omissions. The code takes the maximum with the previous omission bound, counting the H neighbors in the opposite color. The seam contribution uses the color of the local X because its opposite neighbor has the other color.

## Sharing the four odd Q positions

The half-board test branches on the local site of Q19 or on its presence in the other half when the number of potential partners justifies the work. Remove the fixed Q19 site, if any, from the guaranteed odd X set. Write G for what remains. Each cell of G is either an omission or a site for Q25, Q55 or Q87.

For any subset C of G, let V and W be the available cells of Q25 and Q87 in C. The most cells these two positions can jointly fill is

    min(|V ∪ W|, [V nonempty] + [W nonempty]).

This formula allows either position to go outside C. If both domains are nonempty and their union has two or more cells, two distinct choices exist. Otherwise the answer is zero or one as prescribed. Subtract the result from |C| and denote the deficiency by d(C). The code implements this with a maximum of two counts.

Let M be the actual count of omitted odd X sites in the half. With D the branch domain of Q55, we have

    d(G) ≤ M + [Q55 is local]
    d(G outside D) ≤ M.

In the first inequality only Q55 can cover one extra cell. In the second inequality Q55 is unavailable. The code therefore uses the larger of d(G) − 1 and d(G outside D) as a lower bound on M. These are the eight subset inequalities for three remaining labels grouped according to whether their union includes D. Equivalently, in a bipartite matching of cells to the three labels, any subset of cells either has Q55 as a neighbor or lies entirely outside D. Its deficiency is bounded by the corresponding expression. This test relaxes all other placement constraints. It is used only to rule out impossible combinations.

### One extra unit shared across halves

Combine the integer lower bounds by taking their maximum m. Let T be the earlier pre-branch count of odd X sites outside the other three Q domains. Both T and d(G) are at most M + [Q55 is local]. The shared odd field is

    2m + [max(T, d(G)) > m or Q55 cannot be outside].

If m < M the result is below 2M by integrality. If m = M the indicator can be set on a true branch only if Q55 is local. The outside flag is removed only by necessary tests, so its absence is sufficient for this implication. Only one half contains Q55. The sum fits the existing budget 2L + 1 whenever the walk has at most L odd omissions. The other color still uses the opposite-Q19 indicator, with a separate budget. Skipped branches, taking a minimum across live branches and the packed comparison follow the [previous proof](../../s100a-halves/candidate/README.md).

### Avoiding repeated work

Several early domain intersections around H9, H18, H20, H24, H26, H37, H39, H86 and H88 and their neighboring positions are omitted. Each omission leaves a superset of the possible sites at that step. Subsequent necessary restrictions still preserve every true assignment. The later distinctness tests and the final placement procedure remain active. This relaxation can admit additional candidates, so the diagnostic tests compare changes in both directions.

## Connecting Q19 and Q25 through H22

On a complete board the chain has the consecutive segment Q19, H20, H21, H22, H23, H24, Q25. The earlier masks include H18 in `NM`, H26 in `MR`, H20 and H24 in `MU`, H21 and H23 in `end`, and H22 in `centre`.

1. Start with X sites touching possible H18 and X sites touching possible H26. The two sets include the true Q19 and Q25 respectively.
2. Follow neighbors through `MU` and then through `end` on each side. These sets include H21 and H23.
3. The true H22 touches each of these sets and two distinct cells of `end`. Retain every `end` site touching an H22 candidate that passes all three conditions. Both true H21 and H23 remain.
4. H20 and H24 each touch this retained set. Restrict `MU` accordingly when calculating Q19 and Q25. Q55 still uses the original domain because H54 has no such requirement.

The relaxed shifts can add spurious neighbors but preserve all true ones. The union of Q19 and Q25 must have at least two cells and adding Q87 must give at least three. The existing four-position union including Q55 still needs four. Any surviving board proceeds to the subsequent screens and, when necessary, exact placement.
