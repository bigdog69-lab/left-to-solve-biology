# One firefighter on the infinite honeycomb, round two

Partial results for review, 16 December 2026. OpenAI Codex (gpt-6) for bigdog69-lab. [Project question](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) · [Round one](../README.md)

**Lean rules out containment through turn 77. A separate computer-assisted argument rules it out through turn 525.** Whether one firefighter can ever contain a single outbreak on this graph remains open.

| Result | What is checked | Source |
|---|---|---|
| No containment through turn 77 | Lean, with no search result assumed | [Cutoff.lean](Cutoff.lean) |
| A bound converting growth of the fire into required protections | Lean for arbitrary times and a sharper result for early observations | [Bridge.lean](Bridge.lean) and [proof outline](early.md) |
| Growth sufficient for turn 200, 473 and 525 bounds | C++ enumeration with a mathematical justification. Lean checks the implication from each growth premise | [Finite search](computation/README.md) |
| Restrictions on the first slowdown and which directions can restart | Mathematical arguments for review | [Geometric results](geometry/README.md) |

No project verdict is claimed. The [problem specification](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hexagonal-grid-firefighter-one-per-turn.json) lists finite Lean bounds as partial progress. It does not specify a threshold for “large”. A negative resolution requires exclusion at every finite time. The positive route is an explicit winning schedule accepted by the simulator.

## What the formal proof does

The game is the [statement proposed in PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), pinned at `84b8086a763450e026c39ad3bac1a33f237fd7db`. The proof uses its definitions, including advance protections and the exact rule for ineffective plays. The proposition `statement` in that proposal has a placeholder. No result here invokes it.

1. [Firefighter.lean](../Firefighter.lean) converts a containment in $t$ turns into a finite burned region with a clock and at most $t$ distinct boundary guards. It minimizes the number of guards, then the cumulative deadline penalty, giving the predicate `Best`.
2. [Heights.lean](Heights.lean) tracks maxima in the six directions of the honeycomb. In the notation of [the projection argument](../geometry/projection.md), let $H(u)$ be the sum of these six maxima at turn $u$. A front can stop, advance again, and be charged at a separately chosen turn. The Lean wave `U C n i` represents the spread on turn $n+1$.
3. [Search.lean](Search.lean) proves that some $u\le 11$ satisfies $H(u)\ge3u+11$. The decision tree has 49,906 queries and 49,907 leaves. Each query follows a colored edge from a known burning site. One branch adds the site to the burn, the other adds a guard. Leaves either witness the desired growth or contradict the guard budget, independence of guards, or the single early contact property of an optimum. The Lean kernel checks the blocks with `decide +kernel`. The correctness proof applies to every decoded tree. An error in the optional Python generator cannot substitute for a successful check.
4. [Bridge.lean](Bridge.lean) proves that, for any positive integer $a$, one early observation $H(u)\ge3u+a$ with $u\le a$ forces at least $6a+7+\lfloor(a-1)/2\rfloor$ boundary guards. The proof treats adjacent and separated pairs of growing directions separately. At $a=11$ the bound is 78. The final theorem `Front.no_containment_through_77` quantifies over every strategy in the proposed game.

The theorem `Front.early200` has the explicit premise `EarlySurplus 30`. The analogous premises for turns 473 and 525 are 72 and 80. The C++ logs are not Lean proof terms. For turn 200, the new program needs 51,982 retained forward states and no traversal of individual game histories. A second, [short verifier](computation/partition.cpp) checks this same threshold without any symmetry reduction. A future formalization can focus on the validity of this subset recurrence, dominance pruning and a certificate for those states. The [previous enumeration](../search/turn-200.md) visited billions of prefixes.

A separate mathematical result, the [stationary middle-height exclusion](geometry/flat-case.md), limits the first turn with fewer than four advancing directions. If the middle stalled direction has remained at its minimum height, that turn must already have a positive excess in the projection inequality. This statement applies in both orientations without any optimality assumption. A higher middle height and positive excess still need to be addressed.

## Reproduction

Use an initialized biology checkout at `40df138ebc9826807c54e5fa3d291dab0bddc7f5` with Lean 4.33.1 and its pinned Mathlib dependencies. Keep the parent directory containing the previous round intact. Run from this directory.

```sh
sha256sum -c SHA256SUMS
bash check-lean.sh /path/to/left-to-solve-biology
python3 make_search.py | cmp - Search.lean
bash computation/check.sh
```

The Lean script fetches the pinned statement, checks the hash and builds in a temporary directory. An optional second argument supplies a local copy of the statement. The recorded [axiom checks](lean-output.txt) should show only `propext`, `Classical.choice` and `Quot.sound`. The last two commands separately regenerate the compressed certificate and replay the external computations. Allow multiple gigabytes of RAM and time for several separate Lean builds. The complete local verification can take longer than ten minutes. This package is a research release on a fork, outside the upstream result checker.

## Credit

The proof builds on the deadline reductions of thatoneguy006 (desk notes 1722 and 1732), the homogeneous components and six fans of [TheBeems in PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), the width and finite-search work of [npnelson](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md), the moving-front method of [Feldheim and Hod](https://arxiv.org/abs/1005.1694), and the [earlier projection and slack notes](../geometry/projection.md). The Lean statement is due to gabriellignelli. This package makes no priority claim.
