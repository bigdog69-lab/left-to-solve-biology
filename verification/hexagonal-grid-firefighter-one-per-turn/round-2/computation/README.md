# A finite lower bound from the first slowdown

Write $h_i(t)$ for the six maxima after turn $t$ and $H(t)=\sum_i h_i(t)$. In a deadline-minimizing containment, some $u\le 79$ satisfies

$$
H(u)\ge 3u+80.
$$

There are at least four advances on each turn strictly before $u$. The finite step uses the integer C++ verifier `slowdown.cpp`. It leaves the unbounded one-firefighter problem open.

This check uses the geometric projection of [the independent stopping times note](../../geometry/projection.md). It uses the deadline method of thatoneguy006 and the homogeneous components of [TheBeems, PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). Below we give the recurrences and the inclusion argument for every discarded class of histories.

## Scores for all 64 direction sets

Use coordinates $x_0+x_1+x_2=p\in\{0,1\}$. The directions in cyclic order are $E_0,D_1,E_2,D_0,E_1,D_2$ with $E_i=2x_i-p$ and $D_i=-E_i$. Put $b_E(h)=\lceil h/2\rceil$ and $b_D(h)=\lfloor h/2\rfloor$. Let $G_t$ count distinct guards first threatened by the end of turn $t$. For an advancing direction $i$, let $U_i(t)$ be the sites reaching the increased maximum. A stalled direction has $U_i(t)=\varnothing$.

For every subset $J$ define its actual score

$$
F_t(J)=G_t+\left|\bigcup_{i\in J}U_i(t)\right|
        -\sum_{i\in J} b_i(h_i(t-1)).
$$

Define $F_0(J)$ as the number of distinct initial neighbors covered by $J$. An $E_i$ covers neighbor $i$ and a $D_i$ covers the other two. Each initial neighbor burns or costs a guard, so $F_1(J)\ge F_0(J)$. The one-step projection inequality gives $F_t(J)\ge F_{t-1}(J)$ thereafter. Also $F_t(\varnothing)=G_t\le t$.

Fix turn $t$, put $h_i=h_i(t)$, and let $M$ be its set of advancing directions. Every $i\in M$ has $h_i\equiv t\pmod2$. With cyclic neighbors $l,r$ define

$$
q_i=\begin{cases}
 b_i(h_i) & i\notin M,\\
 (2h_i-h_l-h_r-c_i+m_i)/2 & i\in M,
\end{cases}
$$

where $c_E=2,c_D=4$ and $m_i$ counts neighbors whose height parity differs from $t$. This is half the integer charge of the projection note. In particular $q_i\le b_i(h_i(t-1))-|U_i(t)|$. For advancing $i$ the right side is strictly below $b_i(h_i(t-1))$.

Let $e(T)$ be the number of cyclic adjacent pairs in $T$, capped at five. The interval and shared-corner inequalities give, for every $S$,

$$
Q_t(S):=\sum_{i\in S}q_i+e(S\cap M)
\le \sum_{i\in S}b_i(h_i(t-1))-\left|\bigcup_{i\in S} U_i(t)\right|.
$$

Indeed each run of $k$ consecutive active directions saves $k-1$ sites in the union of their capacity intervals. If all six are active, cut the cycle at any edge to take five savings. These statements concern the enclosing intervals and require no actual fire at the corner.

For disjoint $J,S$ it follows that

$$
F_t(J)\ \ge\ F_t(J\cup S)+Q_t(S)
           \ \ge\ F_{t-1}(J\cup S)+Q_t(S). \tag{1}
$$

The first inequality uses the union bound on the extra sites contributed by $S$. This is the only score recurrence needed.

## Forward and backward finite checks

For a target surplus $a$ (here 30, 42, 72 or 80), a bad prefix ends at its first turn with at most three advancing directions while $H(t)-3t<a$ throughout the prefix. If there is no such prefix, the claimed observation time exists. At least five directions advance on turn one, since at most one of the three initial neighbors is guarded. Therefore $H(t)\ge4t+1$ until the first slowdown, and turn $a-1$ suffices as the search horizon.

At every turn try every subset of the directions allowed to advance by parity. An advance adds one to the corresponding height. Discard transitions reaching the target or violating the strict single-direction bound above. For each height vector store a collection of lower bounds $L$ for $F_{t-1}$, starting with $F_0$. The transition is impossible from $L$ if $L(S)+Q_t(S)>t$ for any $S$, by (1) at $J=\varnothing$. Testing the weaker $F_0(S)$ first is also safe. Otherwise record the transition as a possible end if $|M|\le3$, or propagate

$$
L'(J)=\max_{S\cap J=\varnothing}\big(L(J\cup S)+Q_t(S)\big).
$$

Keep the componentwise minimal vectors at each height. This preserves a lower bound for each real history because the update is monotone. Heights are stored up to permutations of the three coordinates. The code chooses the lexicographically least of the six relabelings, applies the same permutation to every subset index, and records its inverse for the backward calculation. Ties use the first minimizing permutation. An exact history follows these choices from its own preceding frame.

The backward pass retains possible upper bounds $V$ on $F_{t-1}$ for histories ending in a bad prefix. For a possible end, take $V(R)=t-Q_t(R)$ from (1). For a continuing transition and each successor upper bound $W$ on $F_t$, further decrease each entry by taking the minimum with

$$
\min_{S\subseteq R}\big(W(R\setminus S)-Q_t(S)\big),
$$

with the successor indices returned to the appropriate frame. This is again (1). Discard $V$ if it dominates no stored forward lower bound at the current heights, and retain the componentwise maximal surviving vectors. By backward induction a real bad prefix would have an upper bound at every stage. Indeed its actual score lies above a stored forward vector, and pulling back a valid successor upper bound preserves that inequality. A transition is retained whenever it produced a compatible upper bound, including when another bound later dominates that bound.

## Exact wave traversal

Use a feasible final burn of minimum boundary size, breaking ties by the sum of the cumulative due counts over the range in the Lean definition of `Best`. Equivalently for the argument here, use the two properties `Best.attained` and `Best.one_contact`. Each guard is first threatened at its labeled deadline. No guard due at $d$ has two distinct neighbors in the burn or boundary labeled at most $d+1$. In particular adjacent guards are impossible by taking the one with the later deadline.

The candidates at a turn are the previously unexposed neighbors of the latest wave. If two candidates share a neighbor outside the prior burn and exposed guards, they must have the same status. Otherwise the shared neighbor is reached within one further turn through the burning candidate. It is either burned or a guard, giving the guarded candidate a second early contact. Thus the connected components for this relation are homogeneous. A guard component can contain only candidates with one old burning neighbor and no old guard neighbor.

The exact traversal enumerates every subset of eligible components whose total cost fits $t-G_{t-1}$. All other candidates burn. Keep only the recorded transitions from the backward pass, and on each continuing turn compute the actual scores from the new wave. Retain the branch if at least one successor upper bound dominates these scores. The code counts the union for $J$ by subtracting the number of wave sites whose set of increased maxima is contained in the complement of $J$. A subset sum transform gives all 64 counts. The previous paragraphs show that every real bad prefix would survive to a terminal transition, where the verifier throws an exception.

## Reproduction

Run in the directory containing the verifier. The default below runs the surplus-72 test. Add `-DTARGET=80` for the largest run, or `-DTARGET=30` for the turn-200 test. Run `bash check.sh` to compare the primary and alternate traversals with their recorded logs.

```sh
g++ -O3 -std=c++17 slowdown.cpp -o slowdown
./slowdown
```

All calculations use integers. Heights are encoded in seven bits, score storage is range checked before narrowing, and grid indexing includes a margin of five past the horizon. The traversal inspects at most two steps beyond a candidate. The program checks the coordinate permutations and the conversion of exact heights to the canonical frame.

The default run with target 72 produced 14,931,322 forward states summed over the turns after discarding dominated lower bounds, and 269,963 reverse upper bounds counted the same way. The exact check visited 220,894 prefixes including the initial state, and tested 755,271 assignments against the retained transitions. Its last nonempty level entered turn 59 with 36 prefixes. The last output line reads `verified surplus 72`. A local run took about 137 seconds and 1.1 GiB of peak memory. An additional build with `-DTARGET=49 -fsanitize=undefined -fno-sanitize-recover=all` reproduced the smaller test with 3,088 exact prefixes.

## Conversion to a boundary bound

Write $K$ for the minimum boundary size. The Lean lemma `Front.height_surplus` takes an observation $H(u)\ge3u+a$ and proves for every $n,i$ that

$$
K\ge h_i(n)+3+\left\lfloor\frac{a-1}{2}\right\rfloor
\quad (a\ge1).
$$

To see this, work at $m=\max(n,u)$. The six costs $b_i(h_i(m))$ sum to at most $K-3$ by stopping each direction at its own next stall. The three consecutive costs centered at $i$ cover $h_i(m)$. For example, at a site maximizing $E_0$ the three terms for $E_0,D_1,D_2$ dominate $x_0,-x_1,-x_2$, whose sum is $2x_0-p$. Reverse all signs for $D_0$. On the complementary three directions, the heights at time $u$ sum to at least $a$, since each omitted height is at most $u$. At most two of these three half-heights round down. Their costs at $m$ therefore total at least $\lceil(a-2)/2\rceil$.

When $u\le a$, the [early observation proof](../early.md) carries the growth forward to turn $2a+1$. The lemma `Front.two_latest` then forces at least one height of $6a+4$. Combining the two bounds gives `Front.early_guards` in [Bridge.lean](../Bridge.lean).

$$
K\ge 6a+7+\left\lfloor\frac{a-1}{2}\right\rfloor.
$$

| Surplus | Forward states | Reverse upper bounds | Exact prefixes | Assignments tested | Guards required | Excluded through |
|---:|---:|---:|---:|---:|---:|---:|
| [30](surplus-30.txt) | 51,982 | 0 | 1 | 0 | 201 | Turn 200 |
| [42](surplus-42.txt) | 418,776 | 1,658 | 748 | 1,383 | 279 | Turn 278 |
| [72](surplus-72.txt) | 14,931,322 | 269,963 | 220,894 | 755,271 | 474 | Turn 473 |
| [80](surplus-80.txt) | 30,778,477 | 687,517 | 839,924 | 3,035,917 | 526 | Turn 525 |

Each row uses its own surplus test and the Lean implication. The initial empty history counts as one exact prefix. These results do not require the additional first-slowdown exclusions in the [geometry notes](../geometry/README.md).

### Cross-checks

The 72 and 80 runs were cross-checked with [an alternative traversal](make_replay.py) of the same algorithm. That version selects the largest canonical encoding with reversed tie breaking, iterates over supersets in the forward update, pulls bounds back using the complementary index, verifies the charge rounding against the direct interval formula, reverses the component order and counts union incidences site by site. The exact prefix and assignment counts for [72](surplus-72-replay.txt) and [80](surplus-80-replay.txt) agreed at every depth. The sizes of some intermediate tables can differ because of the changed canonical frame. A shared mistake could survive these cross-checks.

### A smaller route to turn 200

At surplus 30 the forward pass alone leaves no possible first slowdown. A [separate short implementation](partition.cpp) avoids coordinate permutations, normalization, backward pruning and exact wave traversal altogether. Its states retain the six heights and the best cost $P_t(J)$ of assigning each direction in $J$ to one stop in turns 1 through $t$. Initialize $P_1(J)=Q_1(J)$. For later turns use

$$
P_t(J)=\max_{I\subseteq J}\big(P_{t-1}(I)+Q_t(J\setminus I)\big).
$$

The independent stopping times inequality requires $F_0(J)+P_t(J)\le t$ for every $J$. This permits a test on all possible rise masks, using parity and nonempty interval checks as above. At equal heights discard a cost vector only when a componentwise smaller or equal one is available, since the update preserves this order. The program fails upon any admissible slowdown. Its [run](partition.txt) retained 310,845 states summed over the layers and reached an empty layer at turn 29.

Both computations are outside Lean. A mistake in a program or in the translation to normalized histories could affect these bounds. The proof through turn 77 is independent of the C++ checks.
