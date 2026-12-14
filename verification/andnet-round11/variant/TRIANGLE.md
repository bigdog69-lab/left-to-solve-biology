# Verifying the AND-net search with a different triangle test

This is a verification variant of [Gavin Lewis’s candidate 4000](https://github.com/MoistGavin/left-to-solve-biology/tree/cb5ffc6dba598cef37a379ddae6de737ce44e021/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/MoistGavin-1). The construction, graph enumeration, saturation argument and most of the Python are Lewis’s. Keep his original credits and the full accompanying proof. The variation removes the original strengthened two-step rule in both searches, so that particular lemma need not be trusted. The new test uses only the first auxiliary network and the given inheritance property. The variant also reuses the bound on the possible positive descendants of each vertex and hands small batches to the scalar search below 210 columns. It neither changes the inputs nor assumes a stored list of survivors.

## Lemma about three simultaneous inhibitions

Use the notation of candidate 4000. Let H(i) be the original strict positive ancestors of i, and let B(i) = G(i) ∖ Δ(i) be the direct inhibitors in the **first** auxiliary network. The row of i is the conjunction of the positive literals in H(i) and the negative literals in B(i). The two sets are disjoint. A branch has lower and upper bounds D(i) ⊆ Δ(i) ⊆ C(i) and H(i) ⊆ P(i). These bounds concern any original network still consistent with the branch.

Call a conflicting pair i,j compatible if both H(i) ∩ B(j) and H(j) ∩ B(i) are empty. Either of the following suffices to certify compatibility.

1. Both P(i) ∩ (G(j) ∖ D(j)) and P(j) ∩ (G(i) ∖ D(i)) are empty. This follows immediately from the bounds.
2. A direction i→j lies in D, or the direction j→i does. To prove the first case, no strict ancestor of i neighbors j by the definition of Δ. If p is a strict ancestor of j and neighbors i, then i→p by inheritance. Indeed p cannot attack i because j would inherit that attack, and any strict ancestor of i touching p would also touch j. Thus p does not belong to B(i). Exchanging i,j gives the other case.

Suppose three pairwise conflicting vertices i,h,j have all three pairs certified compatible. If i is outside C(h) and h is outside C(j), then the inhibitions i to h and h to j must be present in this network. **Force j into Δ(i).** Otherwise j belongs to B(i), so j inhibits i. All three arrows are simultaneously active. Set every bit in H(i) ∪ H(h) ∪ H(j) to one and all remaining bits to zero. Each of the three rows has every one of its literals satisfied, by compatibility and disjointness within each row. Flipping any one of its inhibitor bits then changes its output. The three inhibitions give a local negative cycle, which is impossible.

This proof uses compatibility on **all three pairs**, including the pair whose missing direction is forced. A path of length two by itself would be insufficient.

## Correspondence to both implementations

In the batched function `triangle_filter`, each bit is a separate case. The mask `safe[i][j]` certifies compatibility by the two tests above. The mask `direct[i][h]` also requires that the reverse Δ arrow is impossible, so i inhibits h. The intersection over a path and its closing compatible pair forces `D[i][j]`. Bounds calculated before these additions remain valid. A forced arrow violating an upper bound is rejected in the existing consistency scan or when the branch is checked again. In the scalar function the upper bound on Δ is `can`, the ancestor bound is `A`, and `direct[i]` contains targets of mandatory inhibitions on certified pairs. Each change grows D or rejects the branch.

The extra update `P[i][p] &= B[p][i-k]` in the batched code is a separate, elementary deduction. Here the array named `B` holds possible descendant sinks, distinct from the mathematical inhibitor sets above. If p is an actual strict ancestor of the sink i, then i must still be one of p's possible descendant sinks. Intersecting the two bounds preserves every actual ancestry. This test concerns the original order only.

## Controls and reproducibility

The program keeps the original checks of all 4,096 states of Ruet’s network and checks that both searches still retain its conflict graph. Four synthetic columns cover a forced direction, a blocking side conflict, its removal by a forced arrow and an optional path edge. The first and third force the conclusion. The second and fourth must leave it undecided.

The supplemental `triangle_checks.py` tests 3,375 four-vertex templates with three pairwise conflicting corners and one potential positive ancestor. It computes all one-bit derivatives at all 16 states of each template satisfying the assumed compatibility on actual Δ arrows. After excluding templates with an active triangle of three inhibitions, 753 templates remain. Six choices of bounds on each yield 4,518 cases packed in irregular batches. All 1,441 new arrow occurrences are correct. A deliberately weakened control ignoring compatibility adds 1,134 incorrect arrow occurrences. These tests exercise the lemma and implementation. They do not verify the other parts of the proof.

To reproduce the supplemental checks, place `triangle_checks.py` beside `run.py` and invoke `python3 triangle_checks.py` with NumPy 2.2.6. The project’s standalone `run.py` needs no supplemental files. The six expected input counts are 101, 768, 40,902, 11,215, 763,331 and 9,464,061. Their sum is **10,280,378**. The count is for columns, and repeated graph representatives are allowed.
