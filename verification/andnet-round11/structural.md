# Structural review of the 12-variable AND-net candidate

**Round 11 · 14 December 2026 · adversarial mathematical review**

I audited [Gavin Lewis's candidate 4000](https://github.com/MoistGavin/left-to-solve-biology/tree/cb5ffc6dba598cef37a379ddae6de737ce44e021/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/MoistGavin-1) against the [catalogue definition](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/and-net-no-local-negative-cycle-no-fixed-point-min-dimension.json).

**Verdict.** I found no fatal gap in the structural reductions, including the two auxiliary networks, under the catalogue's five-variable theorem for general Boolean maps. The new deletion argument below supplies an additional necessary condition. It does not certify the entire lower bound. The machine search still has to cover the reduced cases and implement its pruning correctly.

## A stronger obstruction proved in Lean

Let each row be a conjunction of positive or negative inputs. Write $L(x)$ for $x$ and all its ancestors along positive edges. Join $x$ and $y$ in the conflict graph $G$ when an inhibition runs between $L(x)$ and $L(y)$ in either direction. A sink has no positive output. A root has no positive input. Say that $x$ attacks $y$ when an inhibition runs from $L(x)$ into $L(y)$. Write $x \to y$ in Δ if $x$ attacks $y$, the reverse attack is absent, and no strict positive ancestor of $x$ neighbors $y$. A conflict is primitive if neither endpoint has a strict positive ancestor adjacent to the other endpoint.

**Deletion theorem.** Suppose every vertex has a positive root below it, possibly itself, and every root has two distinct inhibitory inputs. If deleting any single vertex from $G$ permits a proper two-coloring, the network has a fixed point. Hence the conflict graph of a minimal normalized counterexample stays nonbipartite after every single deletion.

This result needs only the weaker **TwoBelow** condition. For every vertex $x$ and every omitted vertex $v$, some row in $L(x)$ has an inhibitor distinct from $v$. No clamping, dimension bound or dynamical assumption enters the direct argument.

**Proof.** Delete $v$. If $v$ has an external positive child $w$, send $v$ to $w$ and leave every other vertex alone. Conflicts persist under lifting either endpoint upward along positive edges. Pulling the coloring back along this map gives a proper coloring of the whole graph. Otherwise keep $v$ off and work on the colored vertices alone.

On the colored domain every positive edge has endpoints of the same color. The source and the target share a conflict neighbor in the domain, obtained from an inhibitor below the source. Each negative input within the domain crosses colors. Set exactly one color class to one. Every true row is satisfied. A false row with a positive parent sees a false parent, and a false root sees a true inhibitor. Thus either color choice solves every equation in the domain. If the omitted row still needs consideration, at least one choice makes it zero. Its positive parent cannot be true under both assignments. If it has no positive input, a retained inhibitor is true under one of them. This finishes the proof.

**Sink corollary.** If deleting a sink $v$ leaves the graph induced by the remaining sinks bipartite, some nonsink has $v$ as its *only* positive descendant sink. Otherwise every vertex except $v$ could be sent to a descendant sink different from $v$. Lifting conflicts would pull the coloring back to $G-v$, a contradiction. In particular, when there are three sinks, every one needs an exclusive nonsink ancestor. The three witnesses are necessarily distinct.

**Implementation caution.** An exclusive descendant in the actual network need not appear as a singleton in an overestimate of its possible descendants. It is sound to test bipartiteness of $G-v$ directly. It would be unsound to require a singleton in an unresolved list of possibilities.

**Lean file.** In `formal/Deletion.lean`, namespace `RobustConflict`, the following declarations are self-contained in Lean core 4.33.1.

| Declaration | Scope |
|---|---|
| `two_from_roots` | Derives the weaker inhibitor condition from the stated root assumptions. |
| `fixed_after_coloring` | Proves fixed-point existence from the omitted-vertex coloring and TwoBelow. |
| `direct_deletion`, `direct_sole_sink` | Deduce the two obstructions for fixed-point-free networks. The second assumes coverage by descendant sinks. |
| `nonbipartite_after_deletion` | Independent graph proof using only two blockers and the independent-set witness property. |
| `witnesses_of_clamp`, `and_deletion`, `and_sole_sink` | Alternative route from the clamping hypothesis with incoming attacks as blockers. |

The core file compiles with both automatic implicit options disabled. The kernel's axiom report for the direct theorems lists only the standard three axioms. The file proves conditional structural statements. It contains no imported finite-search result.

## Stress tests of the published reductions

### Minimality and elimination

Choose a counterexample minimizing dimension, then the number of literal occurrences. A clamped subsystem may produce a zero row, nominally outside the stated syntax. Fixing constant rows and repeating removes that issue. Every fixed point extends and every active arc among retained vertices lifts at the prescribed bit values. Thus clamping a nonempty set leaves a solution of the remaining equations. A proper invariant face would consequently give a fixed point.

A positive cycle would keep all its own bits at zero. A negative self-loop can be activated by satisfying its other literals. A directed cycle of unary rows is active everywhere, so its sign must be positive and its bits can be pinned consistently. These tests justify a parent-first normalization of unary rows by coordinate complementation. Conjugating a unary coordinate keeps its row conjunctive, toggles outgoing signs, and preserves every local cycle sign because a cycle enters and leaves that coordinate equally often.

When deleting a vertex used only positively, set the omitted bit to one for the lifting argument. Surviving direct uses lift directly, including a literal merged with another of the same sign. A newly substituted literal lifts through the omitted row. Contradictory pairs yield a constant-zero row with no entering active arc. The analogous unary-copy deletion for a sink uses zero as the omitted bit. In either argument the lift may revisit a vertex. Splitting at repeats preserves some negative closed subwalk and eventually produces a negative simple cycle. The selected bit value is used to witness arc activity and need not satisfy its own equation.

For the five-variable reduction, the important object is the union of local arcs over assignments agreeing on the retained bits. Individual local graphs being free of negative cycles alone would not suffice. In an AND system conflicting side requirements involve a positively used input, so retaining all such inputs excludes a negative cycle even in each union. Subsequent maps may cease to be AND systems. At each elimination the absence of a decreasing self-dependence makes the omitted row evaluated at its own bit zero a valid substitute. Between two endpoints differing at one retained input, insert the intermediate state having the old retained assignment and the new substitute value. A changed Boolean output changes on exactly one leg. The lift is either a direct arc or a two-arc path through the eliminated variable. Both witnesses retain the old assignment on the protected coordinates. The resulting fixed point extends step by step. This argument uses the catalogue's cited [five-variable theorem](https://arxiv.org/abs/1803.02095) as an external premise.

### Conflict and witness construction

Clamping $x$ to zero forces its own output to one. Every strict ancestor is true and every row in $L(x)$ outputs one. A negative input internal to that cone either contradicts a true ancestor or originates at $x$ and closes an active negative cycle along a positive return path.

For a sink inhibition $s$ into $y$, delete that literal. A newly active negative cycle would lift by setting $s$ to zero, since no row needs it positively. Any new fixed point must have $s$ and $y$ true. A second inhibition across their ancestor sets would prevent this, contradicting arc minimality. Thus a raw inhibition leaving a sink is the unique crossing of its two cones. It lies on a primitive conflict. The argument cannot be applied to an arbitrary nonsink inhibition.

The minimum-degree argument reduces to a positive root. It needs two inhibitory inputs and a negative output. With just two neighbors one would be a bidirectional neighbor. That neighbor cannot be a sink, and projecting it to a descendant sink would make the other sink's incoming inhibition nonprimitive. For a sink with degree three the strict-inclusion argument below rules out positive ancestors. A nonsink neighbor would force a second, nonprimitive sink conflict unusable in either direction, leaving too few distinct raw partners.

A maximal independent set contains every ancestor of its members by neighborhood inclusion. An omitted vertex is enabled exactly when it directs a full Δ arrow toward every member it neighbors. The reverse direction uses maximality to exclude a missing positive ancestor and the arrow condition to exclude a present inhibitor. Clamping a sink off gives a maximal independent set with just that sink enabled. A false free row can be traced down false positive inputs to an inhibition by a true bit. This trace cannot hit the clamped sink. The sink itself must have a neighbor in the set, or switching it on produces a fixed point. Each strict ancestor of that sink has strictly smaller neighborhood because it belongs to the independent set.

For arbitrary nonempty independent $T$, if its members attacked every neighbor, setting all of their ancestors high and all attacked vertices low would make an invariant face. The two sets are disjoint. An attacked vertex either sees a true inhibitor or has a positively preceding attacked vertex pinned low. Descending from an unattacked neighbor to a minimal ancestor still adjacent to $T$ gives the required Δ witness. In particular, every vertex needs an incoming Δ arrow.

### Sink projections and graph representatives

Each conflict persists when either endpoint is moved along a positive path to a sink, since the corresponding ancestor sets only grow. Mapping every vertex to any such sink therefore cannot collapse an edge. A sink bipartition would give a full conflict bipartition. Along a positive edge the endpoints share a neighbor by minimum degree and neighborhood inclusion. They must receive the same color. Roots receive an opposite-colored inhibitor and a nonroot has a parent of its own color. Thus either color class gives a fixed point, ruling out the bipartition. The five-variable elimination and the resulting three-sink minimum leave just the six pairs of orders and sink counts in the search.

A nonsink's neighboring sinks must all neighbor every sink above it. An edge between two nonsinks moreover puts each one's descendant sinks in the other's neighboring profile. Degree and strict neighborhood inclusion can narrow the allowed descendant sets. A nonsink of degree three with two nonsink neighbors forces every sink above either neighbor into the sole remaining neighbor slot. In a sink's unique witness set, some neighbor of the sink lies outside the neighborhoods of all its ancestors. These restrictions are necessary even when some candidate descendant sets overestimate the available choices.

Two distinct label reductions need separate arguments. When sorting vertices with equal sink profiles, maximize the sum of $2^{i+j}$ over nonsink edges $ij$. A failing adjacent-row comparison after masking both positions gives a strictly improving transposition. Thus a simultaneous labeling exists. Equal full open neighborhoods permit a second reordering inside the resulting twin classes to respect actual ancestry, since exchanging them does not change any adjacency bit. For eight nonsinks and three sinks, neighboring profiles must be incomparable by inclusion. The nonempty subsets of a three-element set partition into three chains. At most 21 cross-chain pairs are possible on eight vertices. This bounds the subset table without assuming that the label reductions remove every duplicate.

### Two auxiliary systems

1. **Conjoin ancestor rows.** An old fixed point satisfies the enlarged equations by ancestor closure. At a new fixed point, an enlarged row giving one forces its original row to give one. Conversely, an old row giving one makes its positive parents true, so all their old ancestor rows must give one. For arc lifting start at the *last* occurrence of the source along a chosen path to the head. This avoids accidentally imposing a conflicting side condition on a repeated source.
2. **Complete attacks.** Adding a negative literal from a positive descendant of an existing inhibitor cannot introduce a fixed point. A new active cycle through the new inhibition needs the existing inhibitor off. Its positive input into the new source must then be the preceding arc. Shortcut those two arcs by the old inhibition.
3. **Insert selected reverse attacks.** The witnessing strict ancestor must attack the opposite endpoint, since the reverse attack was absent. A newly active reverse inhibition requires this ancestor on. The preceding arc must be that ancestor's inhibition of the new source. Shortcut the pair of negative arcs by the ancestor's positive arc. This stage leaves the negative inputs precisely the neighbors outside the original Δ outputs. It never redefines Δ.
4. **Complete the positive order.** Equal open-neighborhood twins may be ordered consistently with ancestry before orienting the graph. For strict inclusion or admissible ties the additional disjointness test passes downward, so the enlarged relation is transitive. Insert sources in a linear extension. At insertion the head already contains all positive and negative inputs of the source. Any newly active cycle using the inserted input shortcuts by its predecessor's direct input to the head with the same sign. The separate two-arrow exclusion for original ancestry cannot be reused when constructing this completed order.

The two-step test must select the minimal ancestor that **directly inhibits** the first vertex in the first auxiliary network. Inheritance gives the middle vertex's arrow to that ancestor. Minimality and the two neighborhood hypotheses exclude all positive-side versus negative-side conflicts on the three resulting inhibitions. This recovers the contradiction without equating the enlarged attack relation to the original one.

For a partial lower bound $D$ on Δ, both completed input lists can only shrink when $D$ grows. If all arcs in a currently active negative cycle survive, every side condition still holds. A genuine extension must remove at least one arc. Removing a negative input requires the head's arrow to that input. Removing a positive input requires an arrow from the head to a neighbor of the input. Branching over these alternatives covers all genuine completions.

## Two further paper deductions

These are mathematical cross-checks. Neither is required by the original enumeration.

**Side-conflict hitting sets.** For each syntactic negative simple cycle $C$, let $B(C)$ consist of coordinates needed both positively and negatively as side inputs along $C$. If $R$ meets every $B(C)$, fixing the bits of $R$ excludes negative cycles in the union of the corresponding local graphs. The same five-variable elimination implies $|R|$ is at least six. Only positive uses in rows of arity at least two can contribute a positive side condition. With exactly six positive senders, deleting any one of them from that six-set must fail the hitting condition. Hence each sender $p$ has a negative cycle with $B(C)$ exactly the singleton containing $p$.

**No cut of size at most two through eleven vertices.** The original dependency digraph must be strongly connected. A proper source component could be solved on its own by minimality, and pinning this solution gives an invariant face. In the conflict graph, a positive edge crossing a cut has at least three common neighbors of its endpoints. Each contributes a different crossing edge. Hence a cut of size at most two has no positive crossing.

If a conflict crossing such a cut has a nonsink endpoint, projecting it to a descendant sink uses a second crossing. The other endpoint must be a sink, since otherwise projecting it as well produces more crossings. The lifted sink pair is nonprimitive and admits no raw inhibition. The original pair has a sink endpoint and permits only one direction. Strong connectivity rules this out. Therefore all crossing conflicts join sinks. With at most two crossing edges there can be at most one incoming raw arc to each side.

Let the smaller side have $a$ vertices. Then $a$ is at most five. The larger side has a nonsink because there are at least six nonsinks, and it has two distinct sinks by projecting an internal conflict involving that nonsink. The total number of sinks is at most five. If the smaller side consists solely of sinks, it has at most three vertices and needs at least $a(4-a)$ crossing edges, at least three. Otherwise a nonsink on the smaller side has three internal neighbors and misses a descendant sink. Thus $a=5$. Every nonsink there has just one strict descendant, necessarily a sink. Distinct nonsinks are neighbors, so they have different descendants. The number $t$ of nonsinks there is one or two.

Removing the $t$ descendants leaves $5-t$ positive roots on this side. No removed sink can inhibit any of the roots, since its ancestor is either that root or a neighbor of the root. Counting both directions only for pairs of nonsinks and allowing one external incoming arc bounds the total number of inputs into these roots by $\binom{5-t}{2}+\binom{t}{2}+1$. This gives seven when eight are needed, or five when six are needed. Both are contradictions.
