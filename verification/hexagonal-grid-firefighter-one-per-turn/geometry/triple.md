# Three consecutive directions force detours in the honeycomb

Suppose a single firefighter can contain the fire from one vertex. Among finite connected final burns containing the origin with feasible guard deadlines, minimize the number $K$ of boundary guards, then minimize the sequence of cumulative deadline counts lexicographically from turn one. In every such choice, **each guard lies at ambient distance at most $K-17$**. At least one guard has a detour of 18 or more steps. The sum of the detours over the guards is at least 162.

This is a finite computational obstruction. The argument uses the deadline normalization of thatoneguy006 (desk notes [1722 and 1732](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=1721)) and the homogeneous components in [PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). The new test bounds how far three consecutive signed coordinate maxima must advance together. The accompanying C++ verifier checks the finite step. The unbounded containment question remains open.

## Coordinates and the width count

Use triples of integers with sum 0 or 1. From sum 0 add a coordinate unit, and from sum 1 subtract one. This represents $(i,j,p)$ in [the proposed statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) by $(-i,-j,i+j+p)$. Write $r(x)=\sum_i |x_i|$. This is distance from zero. Indeed, at a nonzero sum-zero vertex one can increase a negative coordinate, and at a sum-one vertex one can decrease a positive coordinate. Each step changes $r$ by one.

Write $C$ for the finite connected burn and $G$ for its external vertex boundary, including guards in holes. Put $K=|G|$, $U_i=\max_C x_i$, $L_i=-\min_C x_i$. Then

$$
K\ge 3+\sum_i(U_i+L_i).
$$

Each occupied coordinate level is a doubly infinite line. On an $i$-level orient it by increasing $x_{i+1}-x_{i+2}$ (indices cyclic). Send the level to the guard just past the last point of $C$ on the line. Two levels of the same coordinate have different images. If two different coordinates give the same guard $g$, their respective last points would be $g-e_{i+1}$ at sum-one $g$, or $g+e_{i+2}$ at sum-zero $g$, with the corresponding formula for the other coordinate. For sum-one $g$ label the other index $i+1$. Its last point is two steps farther on the same $i$-level. For sum-zero $g$ label the other index $i+2$, with the same contradiction. Connectivity and inclusion of zero give exactly $1+U_i+L_i$ occupied levels.

## What the finite check proves

For each time $t$, take the maxima below over the burn through $t$, including the origin. In any permutation $(x,y,z)$ of the coordinates put

$$
Q_s(t)=\max(-s x)+\max(-s y)+\max(s z),\qquad s\in\{1,-1\}.
$$

The maxima are separate. In a normalized solution, the finite check gives

$$
Q_1(t)\ge\min(15,\lfloor t/2\rfloor),\qquad
Q_{-1}(t)\ge\min(15,\lceil t/2\rceil).
$$

Only the first 30 turns are needed because each maximum is nondecreasing. In particular the final sum is at least 15 for all six sign patterns.

Take $v\in C$. Choose signs $\sigma_i$ with $\sigma_i v_i=|v_i|$, using both signs. This is possible because the coordinate sum is 0 or 1 and zero coordinates can take either sign. The three maxima of $\sigma_i x_i$ sum to at least $r(v)$, and the three opposite maxima sum to at least 15. The width count gives $K\ge 18+r(v)$. Every boundary guard $g$ is one step from some such $v$, giving $r(g)\le K-17$.

A guard's deadline $d(g)$ is one plus the least intrinsic distance from the origin to a neighbor in $C$. Order deadlines increasingly as $d_1,\ldots,d_K$. Feasibility requires $d_j\ge j$. Thus the guard with index $K-17+j$, for $1\le j\le17$, has detour $d(g)-r(g)\ge j$. A detour is always even by bipartiteness. The last guard therefore has detour at least 18, and summing $2\lceil j/2\rceil$ over these 17 guards gives 162.

## Why the enumeration is exhaustive

Given $C$, protecting its guards in deadline order works exactly when the count due by each $t$ is at most $t$. This follows by induction on intrinsic distance, since all first exits are blocked. Conversely every containing play must protect each boundary guard by that time. The width count ensures finitely many candidates for fixed $K$.

In a chosen optimum every guard $g$ due at $d$ has a unique first contact at time $d-1$, no other burned contact by $d+1$, and no neighboring guard. To recall the exchange, if two burned contacts occur by $d+1$, open $g$ at label $d$. Remove its remaining neighbor if that neighbor is in $C$ with label greater than $d+1$. Keep the origin component. Old burn labels on retained sites and the label on $g$ differ by at most one along retained edges. Actual arrival times are therefore at least these labels. At most one new or accelerated obligation can arise, at the remaining neighbor, due no earlier than $d+1$. Any discarded component can only touch the retained burn through a removed vertex. The count of guards cannot increase, and the cumulative count improves at or before $d$. The same exchange works if one of the two contacts is the first burned contact and the other is a guard due by $d$, since this guard cannot be accelerated via $g$. For adjacent guards apply it at the later one.

Maintain the burn, its latest wave and the guards already due. Candidates for the next turn are all neighbors of the wave outside the burn and due guards. Join candidates sharing a neighbor outside the burn and due guards. Every connected component must be homogeneous. If one candidate burns while the other is guarded, their common neighbor must be in the final burn by independence of guards. It burns no later than one turn after the new guard is due. This gives a second early contact, a contradiction.

Accordingly a component may be guarded only if every member has exactly one burned contact and no neighbor among due guards. Enumerate every subset of these components whose total size fits the remaining budget, including the new turn. All other candidates burn. Components may be assigned one at a time because partially assigned burns can only raise $Q_s$. Discard any branch once $Q_s>14$. No branch violating the claimed lower bound can be lost because its earlier sums would also be at most 14. The search counts prefixes with multiplicity and uses neither symmetry pruning nor floating-point arithmetic. Coordinate permutations preserve the initial state and rules, so only two runs are needed.

## Reproduction

Run the following in the directory containing the verifier.

```sh
c++ -std=c++17 -O3 triple.cpp -o triple
./triple
```

The program throws if a retained branch ends with an empty wave or reaches turn 30. The table counts all visited prefixes, including the initial state and excluding those discarded by the sum cutoff. In the printed minima an empty level has sentinel 15. The coordinate array has margin four beyond turn 30. Even inspecting a neighbor of a neighbor of a candidate stays inside this margin.

| Sign | Last retained turn | Prefixes there | Total prefixes |
| --- | ---: | ---: | ---: |
| $1$ | 29 | 211,036 | 26,753,544 |
| $-1$ | 28 | 211,036 | 20,947,567 |

The first run has minimum $\lfloor t/2\rfloor$ on its retained levels. The second has minimum $\lceil t/2\rceil$ on its retained levels.
