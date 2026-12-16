# Global attraction on an unbounded part of the Nicholson gap

**Proof route (b), partial result.** Write $K=\log q$, $c=K-1$ and $s=c\tau$. For every $c\ge1000$ and $0<s\le 1.53$, every eventually positive solution of the normalized scalar equation converges to $K$. The entire strip $1.501\le s\le1.53$ in this range of $c$ is strictly above the known Liz–Tkachenko–Trofimchuk delay threshold and strictly below the first Hopf delay. The accompanying note proves these facts in Lean, including all finite inequalities. The theorem does not cover the full local-stability region.

One explicit closed rational rectangle is
$$[1000,1010]\times[1501/1000000,153/101000].$$

## Quantity in the claim

Let $g=101/100$ and $a_k=1000g^k$. For every nonnegative integer $k$ take the closed rational rectangle
$$[a_k,a_{k+1}]\times[1.501/a_k,1.53/a_{k+1}].$$
Each rectangle has area $(g-1)(1.53/g-1.501)=1399/10100000$. Consecutive rectangles share at most a vertical segment. The first $n$ have exact union area $1399n/10100000$. We use $n=101000000$ to give the finite integer value **13990** in both fields of the interval. Lean proves the formula for every finite prefix and proves that the full countable union has infinite area. The finite choice is just one instance for the numeric claim format. There is no largest finite prefix. Area is counted in the project's $(c,\tau)$ plane, with no assertion of novelty relative to other proposed solutions.

## Analytic reduction

Assume failure of convergence. Compactness and translation yield two entire limiting trajectories with lower and upper extremes $m<K<M$. Let $a=K-m$, $d=(M-K)/a$ and $r=1/c$. The initial bound $0<a\le s(1+r)\le1.532$ puts all delayed arguments in the decreasing part of the birth function. Divide both deviations by the actual positive $a$ and measure backward time in units of $1/c$. The two reversed equations then have a shared extremum estimate. It stays meaningful as $a$ tends to zero.

For each amplitude interval, the program first bounds $d$ by the upper exponential secant. It improves the bound twice using the positive face and feeds the result into the negative face, where the normalized deficit equals one. Every resulting upper bound for that deficit is strictly less than one. The contradiction is formalized by the lemmas named `chart_sound`, `test_sound`, `accept_sound`, `Reject.converges` and `Wide.tail` in the note. The original-variable theorem shifts time to allow eventual positivity. The strict gap placement uses a logarithmic lower estimate and bounds on the exponential and arccosine. The numerical comparison to the project claim uses exact rational arithmetic.

## Finite computation

Run `python3 -I run.py`. It uses the standard library and needs no files. The optional `--list` flag prints the full integer witnesses. Each record is a JSON array containing lower and upper amplitude endpoints, product ceiling and a witness. Each witness contains the initial slope, initial, coarse and fine bounds, followed by the three charts. Each chart has the reverse velocity bound, starting cut, lower and upper starting feedback bounds, a list of triples and a list of quintuples. These are precisely the `Witness`, `Chart`, `Level` and `Step` fields in the note. The list index in a quintuple is zero-based, with an out-of-range index indicating the unconditional speed bound.

* The scale is $Q=10^6$. The program processes 23 adjoining closed amplitude intervals and 69 charts. The interval arithmetic uses only integers, with division rounded outwards. Exponential endpoints for $x\ge0$ use $p(y)=1+y+y^2/2+y^3/6+y^4/24$ and $y=x/16$. The lower endpoint is $p(y)^{16}$. The upper endpoint is $(p(y)+y^5/100)^{16}$, used only for $y\le1$. Lean proves both inequalities. The zero-amplitude secants have explicit limiting formulas.
* A first pass generates candidates. A second pass recomputes the exponential bounds by Horner evaluation, clears all denominators, and checks every scalar inequality in `hiCheck`, `loCheck`, `levels`, `velocity`, `walk`, `valid` and `accept`. The level inequalities lower-bound the loss before a given excursion. The walk uses those losses to bound the speed and the first crossing time of each level, and then bounds the integrated feedback. The 14,946 levels and steps give a worst outward-rounded final ratio of $999996/1000000$.
* The program checks the amplitude cover and the one-column formula for the area. Lean independently reconstructs the three charts for each interval from packed data and runs the Boolean verifier in the kernel. Lean proves the finite-union formula by induction, so neither verifier needs to materialize exponentially long rational endpoints for large indices.

## Credit and scope

The large-parameter strategy of working backward from extremal histories and using a loss bound draws on [mrcoven94's PR 666](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/666), commit `e458114856e85e71836217bd7fd66ebba67ebf19`. This certificate uses rescaling by the limiting deficit, uniform secant bounds down to amplitude zero and a separate fixed-point computation. The note includes every analytic implication and the numerical proof. It does not assume the validity of that PR or use a published stability result as an extra hypothesis. The comparison curve is the one specified in the [project problem](https://lefttosolve.com/biology/p/nicholson-blowflies-smith-conjecture), from [Liz, Tkachenko and Trofimchuk](https://arxiv.org/abs/math/0112047).
