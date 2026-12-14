# Seven reactions suffice

Use the project’s mass-action convention. A reaction with source $aX+bY$ contributes its net stoichiometric change multiplied by the rate and $x^ay^b$. Set $\sigma=5/42+10^{-42}$ exactly. Rounding to machine precision would lose the perturbation.

| Reaction | Rate |
| --- | --- |
| $2X\to3X$ | $1$ |
| $X+Y\to\varnothing$ | $\sigma$ |
| $2Y\to X+2Y$ | $\sigma^2/2$ |
| $X\to Y$ | $1$ |
| $\varnothing\to X$ | $387/800$ |
| $Y\to\varnothing$ | $27\sigma/25$ |
| $2Y\to3Y$ | $26\sigma^2/25$ |

The field $F$ is

$$
\begin{aligned}
\dot x&=x^2-\sigma xy+\tfrac12\sigma^2 y^2-x+387/800,\\
\dot y&=-\sigma xy+x+\tfrac{26}{25}\sigma^2y^2-\tfrac{27}{25}\sigma y.
\end{aligned}
$$

Two positive equilibria are $p_-=(9/10,3/(4\sigma))$ and $p_+=(11/10,5/(4\sigma))$. Reflection in their midpoint preserves the field values and reverses time along trajectories. At $p_\pm$ the Jacobian traces are $\pm(21/50)10^{-42}$. The proof verifies the two annuli separately.

## Certifying the cycles

For each equilibrium $p$, `SevenNests.lean` gives a rational invertible matrix $M$ and a quadratic field $G$ satisfying $F(p+Mz)=MG(z)/16$. In chart coordinates $z=(u,w)$ the barrier polynomial $P$ has degrees two through four. Its quadratic part is $r^2=u^2+(J/S)w^2$ with $1\le J/S\le4$ and $S=10^{90}$. The generator solves for cubic and quartic corrections that cancel the angular terms for the traceless linear part. It then rounds the polynomial coefficients to multiples of $1/S$ and bounds every residual using the full field.

Write $s=-1$ on the left and $s=1$ on the right. The certificate gives the following bounds for the derivative along $G$.

$$
s\dot P=6.72\cdot10^{-42}r^2-\lambda r^4+\varepsilon,
\qquad 1.05<\lambda<1.06,
$$

$$
|\varepsilon|\le 10^{-90}r^2+2\cdot10^{-40}r^3+3\cdot10^{-40}r^4+153r^5.
$$

For $0<r\le2\cdot10^{-14}$, Alex Gerko’s `FourCycles.Barriers.Data.estimates` bounds $P$ between $0.999r^2$ and $1.001r^2$ and proves strict radial increase. On $P=t^2$ it suffices to test $0.99t\le r\le1.01t$. The derivative $s\dot P$ is strictly positive for $t=10^{-21}$ and strictly negative for $t=10^{-14}$. Lean verifies these signs with the exact integer certificate through `Data.Good` and `Data.outward`.

Gerko’s `Data.nest_in_annulus` in `FourCycles/StarAnnulus.lean` combines strict trapping, transverse rotation and an analytic return map to obtain an isolated periodic orbit enclosing the origin. Reversing time on the left preserves this orbit as a set. `NestTransport.lean` transports both cycles back to $F$ and uses `Field.mem_cycles_iff_pointIsolated` to match the project’s isolation requirement.

Each cycle lies in the open box of coordinate radius $1/100$ about its equilibrium. Both boxes are positive and their horizontal projections are disjoint. A vertical line outside either projection misses the corresponding cycle and is connected and unbounded. No point on it can belong to a bounded component of the complement. Thus the cycles have disjoint interiors.

## Checking the witness

`Chemical.Nests.Seven.exact` proves `Apart (flow exampleList)`. The theorems `size`, `products` and `rational` verify the seven channels, the product bound of three and rational rates. The `Reaction` type enforces positive rates and the allowed sources.

Applying the earlier proof of Goel’s distribution theorem, `ExactApart.lean` shows that these are the only two limit cycles in the entire plane. Each occupies its own singleton nest.

The Lean file is self-contained given its imports. To regenerate or compare it from the package directory, use Python 3.9 or newer with the standard library.

```sh
python3 make.py --check lean/SevenNests.lean

```

The generator also checks the rounded bounds displayed above with exact fractions. Lean independently checks the original integer data.
