# One firefighter on the honeycomb — the exact optimum

**Lean 4.33.1 · 16 December 2026 · bigdog69-lab with OpenAI Codex (gpt-6)**

One strategy simultaneously minimizes the number of new burns on every turn, minimizes the total number burned by every turn, and maximizes the number saved forever in every ball around the starting point. The optimal surviving rate is exactly **2/3**.

[Quantitative proof](OptimalSurvival.lean) · [Growth argument](FireGrowth.lean) · [Lean output](lean-output.txt) · [Reproduction script](check-lean.sh) · [Separate project proof](../round-4/README.md)

## What Lean proves

The game starts at the origin of the infinite, three-regular honeycomb. Before each spread the firefighter can protect one vertex permanently. The positive integer $t$ counts spreads. A radius-$r$ ball includes every vertex within $r$ edges of the origin. A saved vertex never burns, even in a later turn.

| Quantity | Exact optimum | Lean theorems in namespace `Rate` |
|---|---:|---|
| New burns on turn $t$ | $t+1$ minimum | `fresh_bound`, `wedge_fresh` |
| Burned through turn $t$, including the origin | $(t+1)(t+2)/2$ minimum | `total_bound`, `wedge_total`, `turn_optimal` |
| Vertices in the radius-$r$ ball that never burn | $r^2$ maximum | `mem_saved`, `exact_saved`, `wedge_saved` |
| Saved fraction at radius $r$ | $2r^2/(2+3r(r+1))$ maximum | `exact_fraction` |
| Surviving rate | $2/3$ maximum | `universal_limsup`, `wedge_limit`, `optimal_rate`, `legal_optimal` |

The two files use the proposed game in [PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). The bounds apply to all strategies, including ones that waste protections. The strategy attaining equality always selects a new, unburned site. No search horizon or normalization of the defender is assumed.

![The optimum after ten turns. Numbered squares show the order of protection.](radius-10.svg)

Here the fire has filled the orange wedge. The ten protected sites and the ninety green sites will never burn. The ball has 166 vertices. At larger radii the optimal saved fraction approaches two-thirds.

## The strategy

In the coordinates of PR 81 write $A(i,j)=(i,j,0)$ and $B(i,j)=(i,j,1)$. For $k=0,1,\ldots$ protect

- $B(-k,-1)$ on turn $2k+1$
- $A(1,k)$ on turn $2k+2$.

These two rays keep the fire inside $i\le 0,\ j\ge 0$. Every site in that wedge has a shortest path from the origin entirely inside the wedge. Thus the sites burned by turn $t$ are exactly its intersection with the radius-$t$ ball. The parity classes give two rectangles with a combined $(t+1)(t+2)/2$ vertices. The Lean proofs are `wedge_legal`, `wedge_burn_iff` and `wedge_card`.

## Why no strategy does better

1. **Keep the whole play.** For each strategy let $C$ contain all vertices that ever burn. A site in $C$ can never have been protected. Spreading inside $C$ therefore agrees with the given play at every time. Each exposed site outside $C$ has to be protected by the moment of exposure. The theorems `burn_eq` and `playable` justify this passage for an infinite region.
2. **Control six heights.** At vertex $(i,j,p)$ use the three values $2i+p$, $2j+p$, $-2(i+j)-p$ and their negatives. Take the maximum in each direction over all sites burned through turn $n$. In `FireGrowth.lean`, `strict_growth` proves that the sum $H(n)$ of the six directional maxima exceeds $4n$ for every $n>0$. The proof excludes the first failure using independently stopped projections, delayed paths and the last restart of a front. The [earlier argument](../round-3/README.md) gives the geometric background. The present proof no longer assumes a finite burned region.
3. **Recover the rounding loss.** At least three maxima advance. If they all had the same sign they would form the forbidden alternating triple. Thus both signs advance. Rising heights have the parity of the turn, so at least one of the six half-height roundings improves strictly on the worst possible bound. Writing $b_i$ for the half-height rounded up in the positive directions and down in the negative ones, this gives $H(n)<2\sum_i b_i+3$. Therefore $\sum_i b_i\ge 2n$, also true at $n=0$. This is the improvement over the fresh-burn estimate in the earlier draft.
4. **Count the next spread.** Projection now gives at least $2n+3$ outer neighbors after turn $n$. Each must burn next or be protected by that spread. Even with all $n+1$ protections contributing, at least $n+2$ new sites burn. Summation gives the optimal total. The boundary bound also proves noncontainment directly.
5. **Count survivors.** Every site burned by turn $r$ belongs to the radius-$r$ ball. That ball contains $1+3r(r+1)/2$ vertices. Subtracting the forced burns leaves at most $r^2$ sites that can survive forever. The two-ray strategy achieves equality for all $r$ at once.

Following [Gavenčiak, Kratochvíl and Prałat, Section 3 and Theorem 3](https://arxiv.org/abs/1305.7076), a strategy's rate is the lower limit of its saved fraction in expanding balls. Lean proves that even the upper limit is at most $2/3$ for every strategy. For the strategy above the fraction is $r^2/(1+3r(r+1)/2)$ and converges to $2/3$. The proof includes both bounds and the attainment of the supremum.

## Checking the result

Use a prepared [biology checkout at 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) with its Mathlib cache. From this directory run

~~~bash
sha256sum -c SHA256SUMS
bash check-lean.sh /path/to/biology
~~~

An optional second argument supplies the statement locally. The script verifies the statement blob, compiles it and both proof modules in a temporary directory, replays each proof module with `leanchecker`, and checks the reported axioms. The proposed statement contains a placeholder for the open problem. Neither proof file invokes it. All 19 reports use only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses Lean's kernel with the imports loaded.

| Input | Pinned revision |
|---|---|
| Game definition by gabriellignelli | [84b8086a](https://github.com/gabriellignelli/left-to-solve-biology/blob/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/hexagonal-grid-firefighter-one-per-turn.lean) |
| Statement Git blob | f7ca943e68f84bf3ae0a121a5c5c05c6683cbd1f |
| Lean | 4.33.1 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |

The local build used unpacked packages at the pinned revisions, resolved through local paths. This is a contributor-fork research supplement. The [single-file negative answer](https://github.com/bigdog69-lab/left-to-solve-biology/blob/54614f976454da9e3fe803d46cd900f2251ccd27/proofs/hexagonal-grid-firefighter-one-per-turn.lean) remains unchanged. Its local project guard verdict covers the proposed noncontainment statement only. This supplement has its own Lean checks and no official project verdict.

Thanks to gabriellignelli for the game definition and to TheBeems, thatoneguy006 and npnelson for the prior directional and calendar work. See [round four](../round-4/README.md) for specific contributions and [Feldheim and Hod](https://arxiv.org/abs/1005.1694) for the moving-front approach.
