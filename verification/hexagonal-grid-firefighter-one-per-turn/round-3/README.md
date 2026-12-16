# One firefighter on the honeycomb — a proposed proof of noncontainment

**Research draft for review · 16 December 2026 · bigdog69-lab with OpenAI Codex (gpt-6)**

This round proposes a proof for all times. Lean checks parts of the argument. The complete theorem in the [proposed Left to Solve statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) still requires formalization. This is a public research note on the contributor fork and carries no official verdict.

## Claim

Start a fire at one vertex of the infinite honeycomb. Before each spread, protect at most one vertex, permanently, anywhere outside the fire. Let $C_t$ be the set burned by the end of turn $t$. For **every** such play and every $t\ge1$, the proposed bound is
$$
 H(t)\ge 4t+1,\qquad |C_t\setminus C_{t-1}|\ge t.
$$
Here $H$ is the sum of the maxima of the six signed heights described below. This would prove Messinger's conjecture that **one firefighter cannot contain the fire**, and would give the sharp surviving rate $2/3$.

## Why a temporary slowdown is not enough

A moving boundary can stop and start again. We allow turns where only three directions advance. If containment were possible, the total height would eventually be constant, so there would be a first positive $t$ with $H(t)\le4t$. On the approach to this turn some directions must stall repeatedly. Each such stall leaves more time for fire that is behind the leading row to reach a new height. We count those delayed routes against the *same* supply of guards used for the leading rows.

The main new estimate is [the layer bound (1)](layers.md). At each height we include all burns early enough to threaten the final forbidden height within the remaining time. This lets us count what happens even if the leading row subsequently disappears and a different part of the fire takes its place. We omit the first possible split at a restart because a guard there might have been exposed on an earlier attempt.

## Proof and dependencies

Represent a site by an integer triple with sum $p=0$ or $1$. From parity zero add a unit vector, and from parity one subtract one. The statement's vertex $(i,j,p)$ maps to $(-i,-j,p+i+j)$. Define the six heights as $\pm(2x_j-p)$ for the three coordinates. List them cyclically so the signs alternate and opposites are three places apart. A direction advances when its maximum rises. The new sites attaining a rising maximum form its advancing row. The row is empty on a stall. A guard counts when it is first exposed to the fire, however early it was placed.

1. Start with [the projection inequality and geometric capacities](../geometry/projection.md) and [the accumulated slack](../geometry/front-slack.md). These give lower bounds on the number of exposed guards using different observation times for the six directions. A guard shared by different directions counts once.
2. [First return](return.md) identifies the three advancing directions $D,E,F$ at $t$ and the last earlier stall $s$ among them. It adapts [the chronology calculation](../round-2/geometry/chronology.md) and [occupied widths](../round-2/geometry/widths.md) to the new stopping criterion. Let $i$ be the first stall of $A$ after $s$, and $k$ the last stall of $C$ before $i$.
3. [Delayed layers](layers.md) bound the size of the $C$ row at $i$ away from the $C,D$ corner. The waiting time required for the bound follows from the first-return identity.
4. [Combining the estimates](parity.md) forces equality and reduces the remaining possibilities to three parity cases. In particular the $D,E$ corner must actually burn.
5. [The run of A](cases.md) excludes Case II and shows that in Cases I and III, $A$ must advance throughout the final uninterrupted run of $D,E$ up to $s$. The singleton argument deals with a potential one-site restart.
6. [Last restart](last.md) rules out each remaining possibility, including the case in which $D,E$ never stalled. This contradicts existence of the first return and proves the proposed height bound.

The argument does not assume a normalized strategy or a finite search result. Earlier notes describe the status when written. Only the estimates referenced above enter this proof.

## Consequences of the height bound

Stop all six projections at the same turn $t\ge2$. Let $U$ be the union of the advancing rows on that turn. Each member is a fresh burn. Only three of the six half-height terms can round down. With at most $t$ guards exposed by turn $t$, the [projection inequality](../geometry/projection.md) gives
$$
 |U|\ge3+\frac{H(t-1)-3}{2}-t
 \ge3+\frac{4(t-1)+1-3}{2}-t=t .
$$
On the first turn at least two sites burn. Thus by turn $t\ge1$ at least $2+t(t+1)/2$ vertices have burned, including the initial site. In particular no finite containment is possible.

Every one of these vertices lies in the ball of radius $t$ about the origin. In the triple coordinates the graph distance is the sum of the absolute values of the coordinates. The lower bound follows from unit steps. Equality follows by alternating the needed positive and negative steps, starting with a positive one. There are equally many of each, or one more positive. The sphere of radius $j>0$ has size $3j$. For $j=2m$ there are $3(m+1)$ choices with one positive coordinate and $3(m-1)$ with two. For $j=2m+1$ the corresponding counts are $3(m+1)$ and $3m$. Thus the ball has size $1+3t(t+1)/2$.

This gives a lower bound of $1/3$ on the limiting inferior fraction of each ball that eventually burns. The fraction saved has limiting superior at most $2/3$. Theorem 3 of [Gavenčiak, Kratochvíl and Prałat](https://arxiv.org/abs/1305.7076) gives the matching strategy. Under their definition in Section 3, the proposed proof therefore gives the exact surviving rate $2/3$.

## Formal verification status

The included Lean files check individual implications. **There is no end-to-end Lean proof here.** In particular the exclusion premise of the game reduction remains to be proved in Lean for actual honeycomb plays.

| File | What Lean checks |
|---|---|
| [Return.lean](Return.lean) | A winning strategy forces a first return with exactly three advances, using the earlier finite-region reduction. Excluding such a return suffices for the precise game statement. |
| [Paths.lean](Paths.lean) | Geometry of the delayed paths and their distinct witnesses under local spread and row hypotheses. |
| [LayerCount.lean](LayerCount.lean) | Guard counts by turn and by height, and the layer estimate from local hypotheses and the path injection. |
| [PathCount.lean](PathCount.lean) | Connects the ordered list of useful splits to the path construction and counts its witnesses. The theorem `geometric_layer_bound` supplies inequality (1) given the local hypotheses. |
| [Parity.lean](Parity.lean) and [Charge.lean](Charge.lean) | The deadline and horizon choice, cancellation, and the classification into three equality cases from the three geometric estimates. |
| [Last.lean](Last.lean) | Exclusion of the odd-turn rise of $B$ in Cases II and III and the final short-run argument from geometric inputs. |
| [Growth.lean](Growth.lean) | The lower bound on fresh burns from the height and exposure bounds for a finite region. |

The main missing work is to derive the geometric hypotheses from the game, including the pattern and order of stalls, the restricted row and slack inequalities, and the restart and corner arguments. The proof of the surviving rate above is mathematical only.

The local replay used Lean 4.33.1 and [biology revision 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5). All 29 printed axiom reports for round three use only standard Lean axioms.

Run [check-lean.sh](check-lean.sh) with a prepared biology checkout and optionally a copy of the proposed statement. The script pins the statement by hash, builds the dependencies from prior rounds in a temporary directory and checks the [axiom reports](lean-output.txt). The proposed statement has a placeholder for the open theorem. The new results do not use it. No numerical search or finite time limit is needed for this argument.

## Credits

This continues the work in [round one](../README.md) and [round two](../round-2/README.md). The two main starting points for the projection method were the directional fans in [TheBeems, PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346) and the moving fronts of [Feldheim and Hod](https://arxiv.org/abs/1005.1694). The finite-region reduction used in Lean builds on the earlier calendar and exchange work of thatoneguy006, TheBeems and npnelson, detailed in the round-one credits. The game definitions for Lean are from [gabriellignelli, PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). See also [Dean et al.](https://arxiv.org/abs/2010.05060) for containment with one extra protection. The project question is [here](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).
