# Removing a straight run of interior guards

This is a conditional exclusion in the one-firefighter problem on the honeycomb. It uses the cumulative deadline criterion and the extremal choices of thatoneguy006 (#1722 and #1732, also [TheBeems #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346)). For the distinction between burned faces and holes, see [npnelson #4562](https://github.com/npnelson/left-to-solve-biology/blob/5770037e2166476b5289b3812b3bdbbaabe29a8a/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-4.md). The result excludes a class of local configurations. It does not settle the full conjecture.

Assume finite containment is possible. Take a finite connected final burned set C containing the origin, with boundary B, of minimum boundary cardinality K, then lexicographically minimize the cumulative deadline function F. The intrinsic distance in C from the origin is T. The deadline d of a guard is the smallest T at a neighbor plus one. Feasibility is equivalent to F(t) ≤ t at every nonnegative integer t, where F counts deadlines up to and including t. As in #346, the guards are independent, each has a unique earliest contact, and other burned neighbors have T at least d+3. We use 'interior guard' to mean a guard all three of whose neighbors lie in C.

Use triples with sum 0 or 1, adding a unit coordinate at sum 0 and subtracting at sum 1. Allow arbitrary graph symmetries in the following coordinates. Define, for integral i,

* gᵢ = (i,−i,0), pᵢ = gᵢ + e₃,
* Lᵢ = (i+1,−i,0), zᵢ = Lᵢ − e₃,
* Xᵢ = (i+1,1−i,−1).

The neighbors of gᵢ are pᵢ, Lᵢ₋₁ and Lᵢ. Those of Lᵢ are gᵢ, gᵢ₊₁ and zᵢ. Those of zᵢ are Lᵢ, Xᵢ and Xᵢ₊₁.

## Exclusion

The following conditions cannot all hold for any k ≥ 2.

1. The k sites g₀ through gₖ₋₁ are interior guards with deadlines dᵢ and earliest contacts pᵢ.
2. The deadlines change by at most two between successive sites. Also d₀ ≤ d₁ and dₖ₋₁ ≤ dₖ₋₂.
3. At the left end, g₋₁ is burned by d₀+2 and z₋₁ belongs to C. At the right end, gₖ is burned by dₖ₋₁+2 and zₖ₋₁ belongs to C.

In particular, no bounded face of C can have exactly a straight run of k ≥ 2 such aligned guards of equal deadline as its only missing vertices. Indeed all six vertices of each hexagon incident to a guard then belong to C or to the run. The arc from p₀ around the left end to g₋₁ takes three steps in C, and analogously at the right. The other hypotheses follow immediately. The exclusion also applies to runs with further obstacles among the middle hexagons, subject to the three conditions above.

## Moving the internal protections

Put A = {g₀,…,gₖ₋₁}. Release A and keep all old guards outside A. Additionally guard Xᵢ for 1 ≤ i ≤ k−2, counting a guard already kept there only once. Since all neighbors of A were in C, the new component of the origin lies in C ∪ A. Its boundary is among the indicated guards, hence has at most K−2 members.

For 0 ≤ i ≤ k−2, Lᵢ is a burned common neighbor of gᵢ and gᵢ₊₁, with T at least max(dᵢ,dᵢ₊₁)+3. It must be reached through zᵢ, since neither guard burned and it is not the origin. So zᵢ is in C and T(zᵢ) ≥ max(dᵢ,dᵢ₊₁)+2. In particular, any newly guarded Xᵢ that was in C has T(Xᵢ) ≥ dᵢ+1. Thus the origin remains unprotected.

Consider paths from the origin stopping at their first protected site. We claim that every visit to a released gᵢ occurs no earlier than dᵢ. This holds at the first visit to A by the old distances. For the inductive step between successive visits to A, the following list gives the possible exits after a visit at gᵢ. Stop an exit path early if it hits A or a protected vertex. Edges of a walk may be retraced, which only adds time.

* An exit via pᵢ cannot be early by its old clock. An exit via g₋₁ or gₖ takes at least two steps from the corresponding end guard, so is also on time.
* A left exit via z₋₁ first takes at least two steps from g₀. An exit via X₀ without first encountering z₋₁ goes through z₀ from g₀ or g₁ and takes at least three steps. The hypothesis d₁ ≥ d₀ ensures arrival at these two exits no earlier than d₀+2 and d₀+3 respectively. The same holds on the right, with indices reversed. This list is exhaustive because all the intermediate Xᵢ are protected.
* A next visit to A without one of the preceding exits is on time, as the full distance from gᵢ to gⱼ is at least 2|i−j|, which dominates dⱼ−dᵢ.

Once an on-time exit has been reached, a path in C up to the next visit to A cannot make it early. After either left exit in the second case, the coordinate distance to gⱼ is at least 2j−1, and dⱼ ≤ d₀+2j. The same holds symmetrically on the right. This proves the induction.

At a newly protected Xᵢ formerly in C, any approach not visiting A respects the old distance. An approach last visiting gⱼ arrives no earlier than dⱼ+2|i−j|+1 ≥ dᵢ+1, by the sum of absolute coordinate differences. We only need this assertion for Xᵢ not already protected.

At a retained guard, a path avoiding A respects its old deadline. On a path last visiting A, use the exit list above. On-time exits give no advance. The only exits needing a loss allowance are z₋₁, X₀ and their right counterparts. On the left, the known path through g₋₁ gives T(L₋₁) ≤ d₀+3, T(z₋₁) ≤ d₀+4 and an old arrival to X₀ by d₀+5, whether X₀ was burned or guarded. Thus at most two turns are gained. A retained intermediate Xᵢ hit directly from the run is a special case. Its old deadline is at most 1+min(T(zᵢ₋₁),T(zᵢ)), which alone does not give the required upper bound. Count these sites separately with the internal protections, as explained next.

## Calendar

For the deadline comparison, first remove from the old list both A and all already guarded internal Xᵢ. Put back one obligation for each internal Xᵢ. If such a site used to be guarded and had old deadline earlier than dᵢ+1, keep that earlier date. This is safe by the last-visit distance inequality. These earlier dates cancel from the comparison, since each such site was already in the old list. All other internal protections cost one obligation no earlier than dᵢ+1.

Let a = min(d₀,dₖ₋₁). For t < a no other retained guard can advance to t, and every internal protection counted by t is either canceled by its own old obligation or replaces gᵢ of deadline ≤ t−1. Consequently F′(t) ≤ F(t). For t ≥ a we have

    F′(t) ≤ F(t+2) − #{i : dᵢ ≤ t+2}
                       + #{i : 1 ≤ i ≤ k−2 and dᵢ ≤ t−1}.

The subtracted count exceeds the added count by at least two. Both ends contribute if the later end is due by t+2. Otherwise start at the earlier end and walk across the deadlines until first seeing a value greater than t. It lies at an internal site and is at most t+2. This gives the second contribution, even when the dates are nonmonotone.

Hence F′(t) ≤ t in every case. The smaller boundary violates minimality, proving the exclusion.

## Small bounded faces

A bounded face of the graph induced by C containing any missing vertex, and containing no guard of deadline one, has at least three missing vertices.

To see this, every missing vertex in the face lies in a finite component of the complement. By the singleton-hole lemma of npnelson #4562 each is an interior guard. Pick one g of minimum deadline d in that face. As d ≥ 2, some shortest approach ends q,p,g with T(q) = d−2. Take the elementary hexagon q,p,g,L,b,w in cyclic order. This hexagon lies in the same face because g is missing. The vertex w cannot be a guard as its adjacency to q would make it due by d−1, so T(w) ≤ d−1. If b burned, the path through w,b to L would give T(L) ≤ d+1, violating the late-contact rule. Thus b is a guard due precisely at d with earliest contact w.

The two guards g and b are aligned, and their earliest contacts p and w are aligned on the parallel row. If these two guards were the only missing vertices of the face, the k=2 exclusion would apply. This proves the claim. At most one bounded face with missing vertices can qualify for the exception because F(1) ≤ 1.
