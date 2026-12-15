# How the AND-net lower bound is checked

The target concerns Boolean AND-nets with disjoint positive and negative input relations. A negative cycle must be active at a single state. The predicate `AndNetSinks.NoSimpleNegativeCycle` uses a trace with no repeated source vertex. The equivalence `AndNetSinks.clean_iff_no_simple` justifies the use of closed walks in the proof.

## Reduction to six cases

Choose a counterexample minimal under restriction to a proper subset. The theorem `AndNetSinks.lift_bound` transfers a lower bound for such examples to every counterexample. Call a vertex a positive sink if no positive arc leaves it. A positive sink can still have outgoing inhibitory arcs.

Two lower bounds apply to disjoint sets of vertices.

* At least three vertices are positive sinks. This follows from the fixed-point and clamping arguments in `SixCases.lean`.
* At least six vertices have outgoing positive arcs. Otherwise the retained-variable reduction in `Reduction.lean` produces a Boolean counterexample on at most five vertices, contradicting `Five.small5`. This last theorem applies to general Boolean maps.

Write `n` for the number of vertices and `m` for the number of positive sinks. Then `3 ≤ m` and `6 + m ≤ n`. Below twelve vertices the possible pairs are (9,3), (10,3), (11,3), (10,4), (11,4) and (11,5).

## From a network to constraints

The theorem `Eleven.canonical` labels the positive sinks first and orders the remaining vertices so every strict positive ancestor has a larger index than its descendant. The theorem `Eleven.labeled_screen` derives constraints on three relations.

* `A` records strict positive ancestry.
* `G` records an undirected conflict. An inhibitor from the positive ancestry of one vertex reaches a row in the positive ancestry of the other. Here the ancestry of a vertex includes the vertex itself.
* `D` records an attack in one direction only, with no strict positive ancestor of the attacking vertex in conflict with the other endpoint.

The auxiliary inhibitory relation is `B i j = (G i j ∧ ¬ D j i)`. In the auxiliary network a cycle with an odd number of inhibitory arcs would be active if all its side inputs could be satisfied together. Thus at least one pair of its rows must demand opposite values of the same side input. The proof of `Eleven.fourTest` constructs a common state under the contrary assumption.

Within each case a symmetry lemma proves that a suitable labelling exists. The resulting clauses can therefore use a chosen ordering without assuming the original vertices already have that order.

## From constraints to a contradiction

Each case defines an assignment to the propositional variables from its labelled network. For every initial clause, a Lean theorem proves that assignment satisfies the clause. Auxiliary propositional variables receive explicit conjunctions of earlier propositions. This direction of implication suffices for the lower bound. Dropping a redundant clause or retaining only selected cycle tests is sound because every remaining clause still has a proof.

`Resolution.Yes` expresses satisfaction of a clause encoded by a natural number. Bit `2i` represents the negative occurrence of variable `i` and bit `2i+1` its positive occurrence. Lean checks the resolution steps and derives satisfaction of the empty clause, which is impossible. External search chooses the clauses and the refutation. All the arithmetic and logical implications needed by the final proof are checked by the Lean kernel.

The upper bound uses `Ruet.witness`, an explicit twelve-variable network. An interval result with different lower and upper endpoints leaves the exact minimum open. A theorem with an exclusion premise such as `Reject 11 5` also leaves that case open until the premise is discharged.
