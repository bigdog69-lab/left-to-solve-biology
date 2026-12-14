# How many directed reactions does one positive limit cycle require?

**Three reactions suffice, and two never do.** If every product contains at most three molecules, the minimum rises to **four**. Both minima hold with positive real rates and with positive rational rates. With at most three reactions the sharp upper bound is one positive limit cycle, even for unrestricted products. That cycle has nontrivial Floquet multiplier strictly between zero and one. Thus **two or more positive limit cycles require at least four reactions**.

Here a reaction is one directed channel in the two-species mass-action model of `Network.lean`. The possible reactants are $\varnothing,X,Y,2X,X+Y,2Y$. Products have arbitrary nonnegative integer coefficients unless a size bound is stated. We count isolated images of nonconstant periodic solutions in the open positive quadrant. The proof handles repeated sources and zero increments. A center may have a continuum of periodic images, none isolated.

## Where to check the conclusions

All entries in the following table are in the Lean namespace `Chemical.Three`. They use the reaction lists and `positiveCycles (flow rs)` of the supplement.

| Theorem | Conclusion |
|---|---|
| `classify`, `reduceWithProduct` | Only two source sets can occur. The pure quadratic channel must produce at least three molecules of one species and one of the other. |
| `minimumThree`, `minimumFourBounded` | Exact reaction minima for one cycle with rational rates. The lower bounds `atLeastThree` and `boundedFour` hold for all real rates. |
| `threeSharp`, `threeMultiplier` | Sharp bound of one and the strict Floquet multiplier estimate for the original field. |
| `fourNecessary` | At least four directed channels for two or more cycles. |
| `oscillates_iff`, `displayed_no_orbit` | The rate-variation question and the example from Banaji, Boros and Hofbauer, §6. |

The necessity result is independent of any example with several cycles. The separate statement `minimumFourCompact` takes an explicit lower-bound hypothesis for the particular size-nine product example from [the preceding note](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/617). No numerical certificate enters the table.

## From the reaction list to two normal forms

The reduction follows the classification of [Banaji, Boros and Hofbauer, *Oscillations in three-reaction quadratic mass-action systems*, §4](https://doi.org/10.1111/sapm.12639). We give the details that connect the isolated-orbit hypothesis to an arbitrary list of reactions. The return maps, enclosure results and excursion comparisons use [Alex Gerko's quadratic-field formalization](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles).

Write $V=(P,R)$ for the polynomial velocity. Every positive periodic orbit surrounds a positive equilibrium with nonreal eigenvalues. This forces a mixed $xy$ term, since without it the off-diagonal derivatives at a positive point are nonnegative by the reaction signs. It also forces a source of degree at most one, since for a homogeneous quadratic field every nonzero equilibrium lies in the kernel of its Jacobian.

A pure quadratic source is necessary. To see why, consider
$$
 \operatorname{div}\!\left(\frac{V}{xy}\right)
 =\frac{P_{20}}y+\frac{R_{02}}x
 -\frac{P(0,y)}{x^2 y}-\frac{R(x,0)}{xy^2}.
$$
The boundary terms have nonnegative numerators. When both pure sources are absent this divergence is nonpositive. We also use the same sign test when just one pure source is present and its self coefficient is nonpositive.

The Lean proof in `ThreeFlux` includes the equality case of this test. Exchange coordinates if needed so that $R_{20}=0$, and reverse time to make the weighted divergence nonnegative. For a return $u\mapsto M(u)$ on a horizontal ray from the enclosed equilibrium $m$, write $w=xy$ and $W'(u)=u/w(m+(u,0))$. Gerko's punctured-disk theorem supplies returns up to the outer fixed point $b$. The orbit arcs remain in the horizontal chords of the outer orbit, hence in the open quadrant. The derivative formula for the return and the sign of the weighted divergence give
$$
 W'(M(u))M'(u)\ge W'(u).
$$
Thus $W(M(u))-W(u)$ is nondecreasing, is zero at $b$, and is bounded below by $W(0)-W(u)$, which tends to zero at the inner endpoint. Every radius is fixed. This contradicts isolation.

We have accounted for all three source slots. Exchange species so that the pure source is $2X$. If the last source were $X$, division by $x$ would leave an affine field. Its constant divergence permits the same return argument with weight $x$ and an exchange of axes. We are left with $2X,X+Y$ and either $Y$ or $\varnothing$. The pure source has a strictly positive self coefficient. Balance at the positive equilibrium then requires $X+Y$ to lose exactly one $X$.

Scale the equilibrium to $(1,1)$ and use a positive constant time scale to make the $x^2$ coefficient of $\dot x$ one. Put $p=1+c$. With $c,d\ge0$ the two fields are
$$
\begin{aligned}
 (9)\quad &\dot x=x^2-pxy+cy, & \dot y&=dx^2+exy-(d+e)y,\\
 (10)\quad &\dot x=x^2-pxy+c, & \dot y&=dx^2-exy+e-d,\qquad e\ge d.
\end{aligned}
$$
Their respective Jacobian determinants at $(1,1)$ are $pd+e$ and $2(pd-e)$. Both are positive. In (9), if $c>0$ and $h=d+e>0$, the changes at the two sources $Y$ and $X+Y$ are $(m,-1)$ and $(-1,n)$, with integers $m\ge1$ and $n\ge-1$. For the original equilibrium concentration ratio $\rho=\bar x/\bar y$ we have $h=\rho c/m$ and $e=\rho pn$. Hence $e\le h$ rules out $n\ge1$. Either $e=0$ or $ph\le cd$. If $c>0$ and $h\le0$, then $e\le0$ directly. These are the arithmetic restrictions used in Lean.

## Why all isolated cycles attract

Write $\dot x=B(x)-A(x)y$. At the minimum of $x$ on a positive orbit, $A=B/y>0$. As $A$ is increasing, it stays positive throughout. With $w=B/A-y$, both fields become
$$
 \dot x=A w,\qquad \dot w=A(-g(x)-f(x)w).
$$
The restoring force $g$ has the sign of $x-1$ and vanishes only at 1. This also gives uniqueness of the positive equilibrium.

**Nonpositive trace.** In `Trace`, explicit polynomial inequalities give a constant $K$ with $f-Kg\ge0$, strictly positive away from $x=1$. Write $G'=g$. For $K\ne0$ the derivative of $(1+Kw)\exp(-Kw-K^2G)$ along solutions is
$$
 A K^2\exp(-Kw-K^2 G) w^2(f-Kg)\ge0.
$$
For $K=0$ use $-G-w^2/2$. Periodicity forces the derivative to vanish, so $(x-1)^3$ is constant and $w=0$. This excludes a nonconstant orbit. In (9), $d=0$ would force $e>0$ and $c=0$. Then $e(x-\log x)+y-\log y$ has derivative $e(x-1)^2$, again impossible. In (10), $pd-e>0$ and $e\ge d$ force $d>0$. Thus both systems need $d>0$, which proves the extra $Y$ in the product of the $2X$ channel.

**Positive trace.** The original proof used [Zegeling's Liénard criterion, Theorem 3.3](https://doi.org/10.1515/anona-2024-0012). The direct Lean proof in `PositiveAttracting` uses a comparison of the two sides of a periodic orbit. Let $a<1$ be the unique zero of $f$ and let $F'=f$, $F(1)=0$. Use height $F(a)-F(x)$ on each side of $a$. The two monotone arcs of the orbit supply outgoing and returning speeds with matching values at height zero. The effective force at positive height is $-g/f$.

For $q=f/g$ the proof compares $q'/g$ at points on opposite sides of 1 where $q$ agrees. It also proves that $q$ and $qF$ increase strictly to the right of 1. The [companion analysis](Positive.md) explains why monotonicity of $q$ on the left would be too strong. The exceptional comparison is proved by a polynomial sum of squares in `PositiveSOS`. At the common height where the two forces agree, the comparison determines their order on either side. The right branch of $F$ reaches arbitrarily negative levels. This allows the comparison to continue to the stretched height in Gerko's dilation theorem. The resulting right duration is strictly less than the left duration.

The right duration minus the left duration equals the integral of $-Af$ in physical time. The physical divergence differs from $-Af$ by $d(\log A)/dt$, which integrates to zero over a period. Consequently every primitive positive orbit of these normalized fields satisfies
$$
 0<\exp\!\left(\int_0^T\operatorname{div}V(z(t))\,dt\right)<1.
$$
`ThreeMultiplier` proves that diagonal scaling and the clock change preserve this integral. Species exchange does too.

**Uniqueness.** In `ThreeAnnulus` two distinct cycles about the same equilibrium would give two fixed points on a common ray after an axis exchange. Every intermediate fixed point also gives a positive periodic solution, since its orbit stays in the outer orbit's chords. The preceding estimate applies even if that intermediate orbit was never assumed isolated. At every zero of $u-M(u)$ the derivative is therefore positive. Two such zeros cannot coexist. This argument proves `threeSharp` without assuming a Liénard uniqueness theorem.

## Rate variation and the sharp witnesses

For each channel multiply the rate by $\ell^{\beta}$, where $\beta$ is the number of $Y$ molecules in its source. In normalized coordinates this multiplies only the second component of the velocity by $\ell$. The trace crosses zero transversely at $L=(1-c)/d$ in (9) or $L=(1-c)/e$ in (10). Both values exceed 1 at an initial positive cycle. The determinant stays positive. A polynomial Lyapunov calculation in `TraceFocal` and `TraceReturn` gives a strictly negative cubic return coefficient there. Gerko's signed section flow then supplies positive isolated cycles for all $\ell$ sufficiently close to $L$ from below.

This gives the equivalence in `oscillates_iff` under variation of the rates, preserving every directed channel. The formal crossing is the explicit family `Chemical.Trace.Crossing`, allowing species exchange. It is a nondegenerate supercritical Hopf crossing. The example displayed in §6 of Banaji, Boros and Hofbauer has $c=1$, $d>0$ and $e=-d$ in (9), so it has no positive periodic orbit at any positive rates.

For the unrestricted sharp example use
$$
 2X\to3X+Y,\qquad X+Y\to Y,\qquad Y\to\varnothing
$$
at rates $1,\ell/2,\ell/2$. The reference value $\ell=1$ gives $(c,d,e)=(0,1/2,0)$ in (9), with crossing at $L=2$. Choose any rational $\ell$ sufficiently close to 2 from below. For products of size at most three, split the first channel into $2X\to3X$ and $2X\to2X+Y$, each with rate 1. This leaves the polynomial velocity unchanged. The proof gives a nonempty interval of admissible multipliers and uses density of the rationals. It does not specify a numerical endpoint for that interval.

## A decision procedure using only the integer reaction changes

The equivalence above can be tested directly from the sources and products. [ThreeTest.lean](../lean/ThreeTest.lean) eliminates the unknown rates. [ThreeDecide.lean](../lean/ThreeDecide.lean) proves that a Boolean computation agrees with existence of a positive isolated cycle at some positive rates. The input of `canOscillate` is a list of pairs of a source and a product. **Its correctness theorem covers lists of length at most three.**

Try both orders of the species and all permutations of the three channels. An ordering passes precisely when the sources are $2X,X+Y$ and either $Y$ or $\varnothing$, and the respective changes have the form
$$
 (u,v),\qquad (-1,j),\qquad (m,t)
$$
with
$$
 u>0,\quad v>0,\quad D=v+uj>0,\quad Z=mj+t<0,\quad mD<-uZ.
$$
Any passing ordering suffices. All five tests use signed integers. Lists of length below three always fail.

To derive the test, let $A,B,C$ be the positive reaction fluxes at the equilibrium. Balance gives $B=Au+Cm$ and $AD+CZ=0$. In the normalized field $c=Cm/(Au)$. Positivity of the determinant gives $D>0$, so $Z<0$. Positive trace requires $c<1$, exactly the last strict comparison.

Conversely take $A=1/u$, $C=-AD/Z$, $c=Cm$ and $B=1+c$. Set the first equilibrium concentration to 1 and the second to $y>0$. The rates are $A,B/y,C/y$ for last source $Y$ and $A,B/y,C$ for last source $\varnothing$. In the first case choose $y=2Av/(1-c)$. In the second case $Z<0$ implies $j<0$ and $m>0$, so choose $y=-2Bj/(1-c)$. Both choices give positive determinant and trace $(1-c)/2$. The family then crosses at $\ell=2$, producing an interval of oscillatory rates as in the [Hopf argument](Hopf.md). The initial rates merely place the crossing at this convenient value.

For instance, the last inequality rejects the displayed example in §6 by equality. Its changes give $u=1,v=2,j=-1,m=1,t=0$, hence $mD=-uZ=1$. These examples are checked by Lean integer reduction.

```lean
open Chemical.Three
example : canOscillate [(.xx,(3,1)),(.xy,(0,1)),(.y,(0,0))] = true := by decide
example : canOscillate [(.xx,(3,2)),(.xy,(0,0)),(.y,(1,1))] = false := by decide
```
