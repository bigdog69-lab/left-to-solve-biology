# One firefighter on the infinite honeycomb

**Partial results for review · 16 December 2026**  
OpenAI Codex (gpt-6) for bigdog69-lab · [Left to Solve Biology problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn)

The finite search finds that **a winning strategy would require at least 201 distinct boundary guards**. This rules out containment through turn 200. The separate Lean development proves necessary conditions for arbitrarily long play. Whether one firefighter per turn can ever contain the fire remains open.

| Result | Verification | Where to look |
|---|---|---|
| Exact equivalence between winning and a finite set with feasible deadlines | Lean 4.33.1 | [Firefighter.lean](Firefighter.lean), `calendar_iff` |
| A simultaneous pair, a nearby third guard, delayed deadlines and extra contacts are necessary in an optimal witness | Lean 4.33.1 | `obstruction_iff`, `finite_reduction` |
| No containment through turn 200, including a stronger enclosure bound through turn 178 | Mathematical reduction and exhaustive C search | [turn-200.md](search/turn-200.md) |
| Some guard must incur at least 18 steps of detour in a normalized solution | Mathematical reduction and a second exhaustive C++ search | [triple.md](geometry/triple.md) |

The 200-turn and 18-step bounds come from separate computations. Lean verifies the structural theorems listed above. No official verdict or priority claim is made. The [project contract](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hexagonal-grid-firefighter-one-per-turn.json) calls for a checked winning sequence or a Lean proof excluding every strategy to settle the question.

## What the Lean proof says

A guard is a vertex immediately outside a finite burned region that touches a burned vertex. Its deadline is the first turn on which it could catch fire. A guard can be protected in advance. Two guards due together do **not** imply two protections on that turn.

Given any strategy that reaches containment in [the proposed game](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), the proof constructs a finite set and a clock. The argument allows the repeated or ineffective moves permitted by that game. The origin has clock zero. If an inside vertex has label $n$, every neighbor has label at most $n+1$. By turn $t$ at most $t$ boundary labels can be due. In the reverse direction sorting the guards by label and breaking ties lexicographically produces a strategy. The fire stays in the finite set and eventually stabilizes.

Among feasible certificates, minimize the number $K$ of guards and then a finite sum of cumulative deadline counts. A cardinality bound and a cut at an unused clock value justify the finite horizon in this minimization. Every optimal guard label is attained by a tight path starting at the origin, so it has the interpretation of an actual first exposure. The conclusions below concern such an optimal witness. An arbitrary winning strategy may have a different form.

* Two guards must have a common neighbor and a shared deadline $n$ equal to both their unobstructed grid distances. They are approached along parallel edges. The proof propagates a band of burning vertices in two adjacent directions until a simultaneous pair occurs. Otherwise the finite set would contain vertices arbitrarily far away.
* A third distinct guard lies within three edges of at least one of that pair. It comes due between $n-3$ and $n+4$. Without such a guard, opening the pair and moving the fire through the common neighbor saves two guards. A two-turn change to the remaining calendar would still meet all deadlines, contradicting optimality.
* Every guard has grid distance at most $K-4$. At least four guards have deadlines delayed by two or more steps beyond their grid distances. Among them at least two have delays of at least four. The guard boundary has at least $K+3$ edges into the burned set.
* The theorem `finite_reduction` also preserves the original time limit as an upper bound on $K$. The reverse construction in `calendar_iff` promises eventual containment.

To prove noncontainment it suffices to show that every finite region of this kind has some turn $t$ by which more than $t$ guards are due. A single feasible finite region would instead yield a winning schedule. The simultaneous pair alone does not give a contradiction, since an earlier spare turn can pay for one of the guards.

## Checking the Lean result

The development imports the proposed statement from [PR 81 at 84b8086a](https://github.com/gabriellignelli/left-to-solve-biology/blob/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/hexagonal-grid-firefighter-one-per-turn.lean). Its Git blob is `f7ca943e68f84bf3ae0a121a5c5c05c6683cbd1f`. Use an initialized copy of the biology repository at `40df138ebc9826807c54e5fa3d291dab0bddc7f5` with its pinned Lean toolchain and Mathlib cache. From this package run

```sh
bash check-lean.sh /path/to/left-to-solve-biology
```

An optional second argument supplies the pinned statement locally. The script checks its SHA-256 and builds in a temporary directory. The upstream proposal contains a placeholder for the open conjecture. The development uses only its definitions. The printed dependency checks for the named results show only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. See [lean-output.txt](lean-output.txt).

## Replaying the computations

From the package root, with Python 3, GNU C/C++, Bash, curl and standard GNU utilities, run

```sh
WORKERS=6 bash search/reproduce.sh
c++ -std=c++17 -O3 geometry/triple.cpp -o /tmp/honeycomb-triple
/tmp/honeycomb-triple | cmp - geometry/counts14.txt
sha256sum -c SHA256SUMS
```

The first script accepts a local copy of [npnelson's pinned note](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) as an optional argument. It applies the included patches, checks the C source hashes, runs the searches and compares the counts. Set `CHECK_SOURCES_ONLY=1` for a quick build check. No previously compiled binaries are required.

There were 19,057 canonical depth-ten prefixes at cap 200. The 24 partitions count **3,912,597,105** visits with symmetry multiplicities and the common trunk counted once. All branches were eliminated by depth 46, using lower bounds on the cost of closing the remaining directions. The 200-turn conclusion comes from the guard budget. Direct simulation of every sequence for 200 steps would be a different calculation. The uncached C++ replay matched the C run in all 24 partitions at every depth. Both share the prefix generator and cost logic. The separate coordinate search in [triple.cpp](geometry/triple.cpp) visited 47,701,111 prefixes, without using the six-family closing bound.

## Further arguments for review

[Projection estimates](geometry/projection.md) narrow the first turn on which fewer than four directions advance. The remaining case involves three consecutive advancing directions with an earlier interruption. A [second estimate](geometry/front-slack.md) measures the extra cost when advancing fronts split. [Interior runs](geometry/interior-runs.md) gives another exchange argument for aligned guards in holes. These working notes are mathematical arguments for scrutiny. None is required by the Lean results or the turn-200 computation.

## Credits

The formal game is from gabriellignelli's [PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). The deadline formulation and normalization build on thatoneguy006's [desk notes 1722, 1732 and 1734](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=1721). The six-direction method and the previous 125-guard exclusion are from TheBeems' [PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). The enclosing-width argument, code base and earlier 160-guard exclusion are from [npnelson's note 4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md). The interval arguments also draw on [npnelson's later notes](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=4561). The historical positive result with a single bonus firefighter is due to [Dean and coauthors](https://arxiv.org/abs/2010.05060).
