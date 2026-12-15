# Why the half-board tests preserve a valid walk

The [program](run.py) changes only `score` in the [previous version](../../s100a-classes/candidate/run.py). This function screens one half against a class of possible partners. A failed half can rule out many pairs before assembly. Bounds on surviving halves can also rule out whole families or individual pairs. The [previous argument](../../s100a-classes/candidate/README.md) and [Q19 tables](../../s100a-lookup/candidate/README.md) cover the unchanged enumeration, symmetry reductions, packing and final placement checks. The odd omission rule below replaces the corresponding Q19 rule from those notes. See the [measurements and limitations](../README.md).

## Notation

The numbers refer to one-based indices in the H/P word. Each isolated P between two H positions is called Q. An H next to a Q is called N. An H outside that group and next to a longer P run is R. The other H positions are plain. An X site is a grid cell outside the H set with at least two H neighbors. Every Q occupies an X site. An omitted X site is one that holds no Q. Each half works with a superset of the sites possible for each position, called its domain. A necessary test may narrow these sets provided it preserves the actual placement of every feasible walk.

## H10 and H16 must be different

Five ordinary P positions separate H10 and H16. The relaxed six-step test can return to its initial site, but a self-avoiding walk cannot. To rule out that return without enumerating all endpoint pairs, give each cell the two residues

    floor((x + y) / 2) mod 4
    floor((x − y) / 2) mod 4.

The two H positions have the same checkerboard color. Each difference of the floored coordinates is therefore half of the corresponding diagonal displacement. Each lies in [−3, 3]. Equality modulo four would force both differences to vanish, making the sites coincide.

Assign each residue pair a distinct three-element subset of six labels. When both positions are on this half, some label belongs to H16 and is absent from H10. In the pass for that label the true start and end remain available. The program takes the union of the H10 supports from all six passes. When H16 is on the other half, choose any label absent from the local H10. The opposite row and crossing masks are unrestricted by the choice of label. The relaxed link still allows the actual entry from that half. When H10 is on the other half there is no local H10 to retain. The [earlier boundary argument](../../s100a-q19/candidate/README.md) applies to the P path, including excursions beyond the retained rows.

## H17, H89 and H100

After propagating the restrictions on nearby N and R positions, restrict the plain H sites again. H17 needs distinct neighbors H16 and H18. H89 needs H88 and H90. Retain the union of sites supporting either pair. A seam site can have only one neighbor on the other half, which the neighbor masks still allow. H100 must touch a possible H99.

Combine those masks with the unchanged possibilities for the other plain H positions. An H site outside that union must serve an N or R position. The existing shared quotas on these roles remain necessary for the pair.

## Sharing Q55 between halves

In the current half, count the guaranteed odd X sites that lie outside the surviving Q19, Q25 and Q87 domains. Call this count T. The code uses the mask `xl` of guaranteed sites and intersects the three domains with the surviving union `q`. The only odd Q positions are 19, 25, 55 and 87. With M actual odd omissions on this half, at most one of the T sites can hold a Q, and that one must hold Q55. Hence

    T ≤ M + [Q55 is local].

Raise the current lower bound m on M to at least T − 1. For a shared comparison store

    2m + [T > m].

If m < M the stored cost is less than 2M by integrality. If m = M it is at most 2M + [Q55 is local]. The two halves therefore fit the existing odd budget 2L + 1 whenever they have at most L odd omissions in total. Each pair has exactly one Q55. A half that skips Q19 branching can also use this test. For a branched half, first recover the unscaled bound by shifting right one bit, strengthen it within each branch, then apply the formula to that branch. A minimum over surviving branches is at most the charge on the actual branch.

The even field still adds one for a tested branch when Q19 is in the opposite half. This adds at most one across both halves regardless of which ones branch. The two fields have separate budgets. The [packing bound](../../s100a-q19/candidate/README.md) still applies since accepted charges are bounded by the same limits as before.

## After a Q19 choice

The program considers each possible local Q19 site and the possibility of Q19 in the other half. If an H position must be local and has just one site left, reserve it across all H roles of the same color. The other positions must avoid that site.

A mandatory local Q with at most two possible H neighbors, including across the cut, must use both as its two flanks in any valid walk. Call such a Q site locked. The nine Q positions have eighteen distinct H flanks. No H can therefore be adjacent to two locked sites. If an H cell touches a locked site, it can be used as a flank of Q at index j only if an adjacent locked site is in the domain of j. These restrictions preserve the true assignment even when the other flank lies across the cut.

Finally propagate from H100 back to H7 and from H7 forward to H100 once more. Each step is a necessary transition already used in the earlier sweeps. By induction it retains the true positions and any required outside states. The branch for the true location of Q19 consequently survives, and taking the componentwise minima of costs and maxima of supports is safe.
