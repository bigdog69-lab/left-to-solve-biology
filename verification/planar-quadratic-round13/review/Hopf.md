# Can three reactions sustain a limit cycle without admitting a Hopf bifurcation?

**No, for two species with quadratic mass action.** Banaji, Boros and Hofbauer ask this for cases 9 and 10 of their Theorem 3 in [*Oscillations in three-reaction quadratic mass-action systems*](https://doi.org/10.1111/sapm.12639), [§6, p. 275](https://homepage.univie.ac.at/josef.hofbauer/24StAM-BBH.pdf#page=27). Their separate question about three species is outside this result.

Fix a list of at most three reactions, each source containing at most two molecules. Products have arbitrary nonnegative integer counts. A positive isolated periodic orbit exists for **some positive rates** if and only if the same list admits the explicit supercritical crossing below. The two rate assignments may differ. In [ThreeSharp.lean](../lean/ThreeSharp.lean), `Chemical.Three.oscillates_iff` keeps the source and destination of every channel fixed. The formal predicate `Chemical.Trace.Crossing` records an exact family of vector fields in affine coordinates, with inequalities on its coefficients. The proof verifies the dynamical consequences of these inequalities.

## Why a cycle forces a crossing

[ThreeScale.lean](../lean/ThreeScale.lean) reduces a positive isolated cycle, after a possible species exchange and positive scalings, to one of two systems with equilibrium $(1,1)$. Write $p=1+c$.

| Case | $x'$ | $y'$ | Trace | Determinant |
|---|---|---|---|---|
| 9 | $x^2-(px-c)y$ | $dx^2+(ex-d-e)y$ | $1-c-d$ | $pd+e$ |
| 10 | $x^2+c-pxy$ | $dx^2+e-d-exy$ | $1-c-e$ | $2(pd-e)$ |

The determinant is positive. In case 9 the integer product counts force $e\le 0$ when $c>0$. Dropping integrality at this step would leave a gap.

[Trace.lean](../lean/Trace.lean) proves that the trace must be strictly positive. Write $x'=B(x)w$ with $B=px-c$ or $px$, respectively. Positivity of $B$ follows at the minimum of $x$ from $x'=0$, hence everywhere on the orbit. Elimination gives $w'=B(-g-fw)$. At nonpositive trace an explicit constant $K$ gives $f-Kg\ge 0$, strictly off $x=1$ (`separator9`, `exclude10`). With $G'=g$, the derivative of

$$
(1+Kw)\exp(-Kw-K^2G(x))
$$

is $K^2 B w^2(f-Kg)\exp(-Kw-K^2G(x))$. For $K=0$ use $-G-w^2/2$. Periodicity forces $w$ to vanish identically. The degenerate case $d=0$ in case 9 is excluded separately by the derivative $e(x-1)^2$ of $e(x-\log x)+y-\log y$.

Multiply each rate by $\ell^{\beta_i}$, where $\beta_i$ is the source's exponent of the second species. The second equilibrium concentration divides by $\ell$, preserving all equilibrium fluxes. In equilibrium coordinates only the second velocity scales by $\ell$. The trace vanishes at $L=(1-c)/d$ in case 9 or $L=(1-c)/e$ in case 10, with $L>1$. For $s=\ell/L$ the trace is $(1-c)(1-s)$ and the determinant is $s\delta$, with $\delta>0$ the determinant at the crossing. See [ThreeCross.lean](../lean/ThreeCross.lean) and [TraceCross.lean](../lean/TraceCross.lean).

## Why the crossing gives isolated cycles

At $s=1$ the centered field is
$$
u'=v+a u^2+buv,\qquad v'=\delta(-u-ru^2+wuv).
$$
Here $w$ denotes a coefficient. The tuples $(a,b,r,w)$ are $(c^2,1+c,1-c,1)$ and $(c,1,1/2,0)$ respectively. Both give $N=ab+2ar+rw\delta>0$. With $Q=\delta u^2+v^2$, [TraceFocal.lean](../lean/TraceFocal.lean) constructs a polynomial $12\delta Q+H_3+H_4$ with exact derivative $-3NQ^2$ plus a homogeneous quintic.

Using [Gerko’s signed return analysis](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles), [TraceReturn.lean](../lean/TraceReturn.lean) proves the actual return displacement from $(\rho,0)$ is $\rho^3 h(\rho)$ for sufficiently small $\rho>0$, with $h$ continuous at zero and $h(0)=-(2\pi/\sqrt{\delta})N/8<0$. [TraceBifurcate.lean](../lean/TraceBifurcate.lean) proves that every sufficiently close $s<1$ has a hyperbolic cycle in any prescribed small ball. [TraceHopf.lean](../lean/TraceHopf.lean) transports it to a positive isolated cycle of the tuned network.

[TraceRates.lean](../lean/TraceRates.lean) sharpens this for a reference normalization as above. For arbitrary rate changes, $\ell$ equals the mixed-source rate multiplier divided by the $2X$ rate multiplier. The third rate is free. Theorems `sharp9` and `sharp10` exclude every positive nonconstant periodic orbit for $\ell\ge L$ and give a positive isolated cycle for every assignment just below $L$. Existence throughout $0<\ell<L$ is not asserted.

## The example on p. 275

For $2X\to3X+2Y$, $X+Y\to\varnothing$, $Y\to X+Y$, the normalization gives case 9 with $c=1$, $d=\kappa_2/\kappa_1>0$, $e=-d$. The trace is $-d$. Thus **no positive nonconstant periodic orbit exists for any positive rates**, even without requiring isolation. This is `Chemical.Three.displayed_no_orbit` in [ThreeCross.lean](../lean/ThreeCross.lean).
