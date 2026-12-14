# Three hyperbolic cycles with four reactions and products of size at most nine

This example attains three positive limit cycles in a two-species mass-action system of reactant order at most two. It uses four reaction channels. Its largest product contains nine molecules. The certificate proves a lower bound of three and gives the stability of each cycle. It does not certify a fourth cycle or claim optimal product size.

Run `python3 -I -S verify9.py` with Python 3.10 or newer. The checker uses only standard-library integers and fractions. A typical run takes about six seconds. Its checks remain active with Python optimization enabled.

## Network

| Reactant | Product | Exact rate |
| --- | --- | ---: |
| $X$ | $8X+Y$ | $2778/5047$ |
| $2X$ | $3X$ | $1$ |
| $X+Y$ | $Y$ | $258820/76657$ |
| $2Y$ | $X$ | $14306700/119924401$ |

Let $z=1389/5047$ and $s=10951/7210$. In the row order of the table the rates are $2z,1,(1+15z)/s,z/s^2$. With $x,y$ denoting concentrations, the mass-action field is

$$
\begin{aligned}
\dot x &= 14zx+x^2-\frac{1+15z}{s}xy+\frac{z}{s^2}y^2,\\
\dot y &= 2zx-\frac{2z}{s^2}y^2.
\end{aligned}
$$

The checker reconstructs the field from the reactions and checks its equilibrium at $(1,s)$. Both species have quadratic reactants available. Product size is unrestricted in the class $\mathbb S_2$.

## Coordinates

Write the Jacobian at $(1,s)$ as

$$
J=\begin{pmatrix}\mu+k&-m\\ n&\mu-k\end{pmatrix}.
$$

Set $u=x-1$, $v=(m(y-s)-ku)/T$, and $\tau=Tt$ with $T=1$. The field $F$ in these coordinates has linear part $(\lambda u-v,wu+\lambda v)$ where $\lambda=\mu/T$ and $w=(mn-k^2)/T^2$. To compute its quadratic part, substitute $(u,(ku+Tv)/m)$ into the two original quadratic forms to get $A,B$. The new quadratic part is $(A/T,(mB-kA)/T^2)$. All these operations are exact. The checker verifies $m>0$, $ms>|k|+T$, so $|u|,|v|<1$ implies $x,y>0$.

## Return test

Start at $(r,0)$ with $r>0$. Follow $F$ above the axis and $-F$ below it, each until the first subsequent intersection with $v=0$. Denote the two return abscissas by $a_+(r)$ and $a_-(r)$. Both are negative. Write $d(r)=a_-(r)-a_+(r)$.

For each row below, the bracket consists of the listed center plus or minus $10^{-16}$. The checker verifies opposite endpoint signs and validates both first-return arcs for **every** initial abscissa in the closed bracket. The last column encloses the log of the transverse Floquet multiplier for any closed orbit obtained in that bracket.

| Center of $r$ bracket | Left sign of $d$ | Right sign of $d$ | Log multiplier |
| ---: | :---: | :---: | ---: |
| $0.0701045914530079$ | $-$ | $+$ | $[1.916084,1.916086]\,10^{-7}$ |
| $0.2491746643019387$ | $+$ | $-$ | $[-1.8338517,-1.8338515]\,10^{-6}$ |
| $0.7955888270709235$ | $-$ | $+$ | $[1.084927966,1.084927971]\,10^{-4}$ |

Transverse first hits vary continuously with the initial point. Thus each bracket contains a zero of $d$. The two arcs meet at that zero and form a periodic trajectory by uniqueness. The first-hit property precludes any other intersection with the positive horizontal ray, so the disjoint brackets produce distinct orbits. Each simple orbit encloses the origin of the new chart, as its horizontal-axis intersections are transverse and on opposite sides. Uniqueness prevents intersections between orbits, hence they are nested. All arcs stay strictly inside the certified chart box.

For each arc the checker integrates $\operatorname{div}F$ in nonnegative elapsed time. On the backward arc the substitution $\tau\mapsto-\tau$ gives the same integral as traversing that arc in forward time from the negative axis to the positive axis. At a zero of $d$, the sum is therefore the integral of the divergence around the full orbit. By Liouville’s formula the exponential of this sum is the determinant of the variational flow for one period. The tangential multiplier is one, leaving this exponential as the transverse multiplier. Each log interval excludes zero, proving hyperbolicity and isolation. In order from the inside out the cycles are repelling, attracting, and repelling.

## Exact enclosures

The checker stores the coefficients of $u,v,u^2,uv,v^2$ in each component as integers over a common positive denominator $D$. The absolute coefficient sum in each component is verified to be at most three. Every interval endpoint is represented in units of $1/S$ with $S=2^{216}$. Additions and multiplications use integer endpoints and all divisions round outward.

For a time step, write $\xi\in[0,1]$ and advance by $\pm\xi/32$ in normalized time. At the start of each step both coordinates have magnitude at most one. In unscaled time the absolute Taylor coefficients at order $j$ are at most $3^j$ in each component. Indeed, the quadratic products at order $j$ are sums of $j+1$ terms bounded by $3^j$. The bound for a linear term is $3^j$. The ODE recurrence divides by $j+1$, which proves the induction. The resulting convergent majorant gives a solution on the whole step by termwise substitution and uniqueness.

The code uses the convolution recurrence through degree 48 with the factor $\pm 1/32$ included. The remainder in either state coordinate throughout the step has magnitude at most

$$
E=\sum_{j=49}^{\infty}(3/32)^j=\frac{3^{49}}{32^{48}(32-3)}.
$$

Interval Horner evaluation on the entire step, enlarged by $[-E,E]$, verifies the chart box and controls the sign of $v$. If that sign is uncertain, the code checks the sign of the derivative of $\sigma v$ in nonnegative integration time for direction $\sigma=\pm1$. This derivative is $F_2$ in both directions. The code verifies strict departure, no premature hit, and a strictly transverse crossing in the final step. Bisection shrinks the final crossing interval only on a definite sign test. If a midpoint sign is inconclusive the code retains the whole current interval.

Since $\operatorname{div}F$ is affine, integrating it uses just the two integrals of the state coordinates and elapsed time. The checker integrates the degree-48 polynomials termwise from zero to $\xi$ and encloses the remaining error in each integral by $[-E,E]$, valid since $\xi\le1$. The step duration factor $1/32$ is applied to the full divergence integral. On the last step, both endpoint and integral evaluations use the entire validated crossing-time interval. Thus the reported signs and multiplier bounds allow for uncertainty in the initial point, trajectory, final time, and Taylor truncation.
