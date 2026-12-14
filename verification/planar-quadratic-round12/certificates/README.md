# Three hyperbolic positive limit cycles with four quadratic reaction channels

The two examples below certify three nested hyperbolic limit cycles apiece.
All rates are positive rationals. The only restriction on molecularity here is
that *reactants* have degree at most two, as in the class S(2). Both examples
use products of degree greater than three. Neither establishes four cycles.

Run `python3.12 -I -S verify.py`. The script uses only integer and rational
arithmetic, reconstructs both vector fields from their reactions, and prints
the full rates. Its checks run even with optimization enabled.

## Examples

For the four-reaction network set

$$
p=35/31,\quad r=17886999/866337491,\quad
\mu=0.00000000000032688,\quad
s=\frac{p(1+r+2\mu)}{1+r-30pr},\quad A=1+r+2\mu+30rs.
$$

| Reactant | Product | Rate |
|---|---|---|
| X | ∅ | $2A-s-1-r-2\mu$ |
| Y | 30X | $r$ |
| X+Y | ∅ | $1$ |
| 2X | 33X+35Y | $A/31$ |

The last product implements the rational ratio of increments $p$.
The field is $\dot x=-\ell x+30ry-xy+A x^2$,
$\dot y=-ry-xy+pA x^2$, with $\ell$ the first rate.
The equilibrium is $(1,s)$ and its Jacobian has trace $2\mu$.
The design perturbs a third-order focus to approximate the cubic
$36-49z+14z^2-z^3$ in the scaled drift. The proof uses the final rational
parameters directly.

The second example keeps the products small and makes all six cross
coefficients strictly positive. Use the exact decimals

$$
A=1.392707422083652358665,\quad C=0.017833764703472064406,
\quad \mu=0.000000000000000011894,\quad s=3/2,
$$

and put $r=(2A+2sC-s-1-2\mu+s^2 C/4)/(1+s)$.

| Reactant | Product | Rate |
|---|---|---|
| ∅ | X+Y | $s-A-3s^2 C/4$ |
| X | Y | $sr-s^2 C/4$ |
| Y | X | $r$ |
| X+Y | ∅ | $1$ |
| 2X | 3X+Y | $A$ |
| 2Y | X+4Y | $C/2$ |

Its equilibrium is also $(1,s)$. This example uses the fewest possible
channels under the stated strictness hypothesis, even for one cycle. Indeed,
positivity of the coefficients of $1,y,y^2$ in the first equation and
$1,x,x^2$ in the second requires reactants $\varnothing,X,Y,2X,2Y$.
Without $X+Y$ both off-diagonal derivatives are strictly positive throughout
the open quadrant. Such a flow preserves strict coordinate order, by the
linear comparison equation for the difference of two solutions. A simple
closed orbit would have two strictly ordered points on a line of slope one
through its interior. Iterating the positive time from the lesser point to
the greater gives a strictly increasing sequence on the orbit. This is
impossible since iterates of a rotation on the time circle have a subsequence
returning arbitrarily close to the initial point.

## Exact certification

For either equilibrium $(1,s)$ write its Jacobian as
$\left(\begin{smallmatrix}\mu+k&-m\\n&\mu-k\end{smallmatrix}\right)$.
Use $u=x-1$, $v=(m(y-s)-ku)/t$ and multiply the original time variable by
$t>0$. The new field is

$$
F=(-v,wu)+\lambda(u,v)+Q(u,v),\qquad
w=(mn-k^2)/t^2,\quad \lambda=\mu/t,
$$

where $Q$ is homogeneous quadratic. The parameters used are

| Channels | $t$ | $h$ | $R$ | $N$ | $\varepsilon$ |
|---|---|---|---|---|---|
| 4 | $61/100$ | $513/10^7$ | $49/2000$ | 20 | $97/1000$ |
| 6 | $6/25$ | $10^{-5}$ | $11/1000$ | 14 | $1/25$ |

Put $\rho^2=wu^2+v^2$, $z=\rho^2/h$, and $\delta=\lambda/18>0$.
The checks give $w\ge1$ and the whole closed disk $\rho\le R$ lies in
the positive quadrant. For a polynomial let $\|\cdot\|$ denote the sum
of absolute coefficients. On the punctured disk the angular numerator is
$\rho^2+u Q_2-v Q_1\ge\rho^2(1-R(\|Q_1\|+\|Q_2\|))>0$.

Construct two polynomials through degree $N$. The barrier
$H=\sum_{j=2}^N H_j$ starts at $H_2=\rho^2$. The divergence correction
$W=\sum_{j=1}^N W_j$ starts with $D W_1=-\operatorname{div}Q$,
where $D=-v\partial_u+wu\partial_v$. For either polynomial $G$, at every
subsequent degree $j$ the program solves and checks coefficient by coefficient

$$
D G_j + Q\cdot\nabla G_{j-1}=L_j\rho^j,
$$

with $L_j=0$ at odd degrees. At even degrees the coefficient of $u^j$ in
$G_j$ is fixed to zero. The two lists of $L_j$ need not agree.

For each homogeneous polynomial $U=\sum_{i=0}^j c_i u^{j-i}v^i$, use the
sharper inequality $|U|\le M(U)\rho^j$, where $M(U)$ rounds

$$
\sqrt{\sum_{i=0}^j \frac{c_i^2}{\binom{j}{i}w^{j-i}}}
$$

upwards to a multiple of $10^{-60}$ by integer square root. This follows
by Cauchy–Schwarz and the binomial expansion of $(wu^2+v^2)^j$.

For $G=H$ set $d=2$ and for $G=W$ set $d=0$. Define
$B_G=\sum_{j>d} j M(G_j) R^{j-d}$ using the terms up to $N$.
Euler's homogeneous polynomial identity yields, for $0<\rho\le R$,

$$
\left|T_G-\left(36+\sum_{i=1}^{(N-d)/2}
                L_{2i+d}(hz)^i/\delta\right)\right|
\le 18 B_G + \frac{M(Q\cdot\nabla G_N) R^{N+1-d}}{|\delta|},
$$

where $T_H=F\cdot\nabla H/(\delta\rho^2)$ and
$T_W=(\operatorname{div}F+F\cdot\nabla W)/\delta$. The error accounts
for the linear radial part acting on every correction and for the one
uncancelled top-degree term. The bounds are below $6$ and $3$, respectively.

On each ray $H$ increases strictly because $B_H<2$. Also
$|H/\rho^2-1|\le\varepsilon$ by the same norm bound without $j$.
Every positive level through the last finite edge in the table below is a smooth simple closed curve strictly
inside the disk. For a band $a\le H/h\le b$, the program bounds $z$ in
$[a/(1+\varepsilon),b/(1-\varepsilon)]\cap[0,R^2/h]$. After subtracting
the error from the signed polynomial above, it checks strict positivity of
every Bernstein coefficient on this rational interval. This suffices since
the Bernstein basis is nonnegative and sums to one. The signs certified on
the punctured disk are

| $H/h$ for 4 channels | $H/h$ for 6 channels | Quantity | Sign |
|---|---|---|---|
| $(0,0.70]$ | $(0,3/4]$ | $T_H$ | $+$ |
| $[0.70,1.45]$ | $[3/4,5/4]$ | $T_W$ | $-$ |
| $[1.45,3.15]$ | $[5/4,7/2]$ | $T_H$ | $-$ |
| $[3.15,4.95]$ | $[7/2,9/2]$ | $T_W$ | $+$ |
| $[4.95,8.32]$ | $[9/2,8]$ | $T_H$ | $+$ |
| $[8.32,10.5]$ | $[8,10]$ | $T_W$ | $-$ |
| $[10.5,\infty)$ | $[10,\infty)$ | $T_H$ | $-$ |

Each of the three $T_W$ bands traps trajectories, the second in reversed
time. The strictly signed angular speed on the compact annulus gives a
continuous one-turn return map on its radial interval. Both boundary points
map strictly inside, so each annulus contains a periodic orbit. Along any
periodic orbit $\int F\cdot\nabla W\,dt=0$. Its transverse multiplier is
$\exp(\int \operatorname{div}F\,dt)$, so each orbit is hyperbolic and
attracting in the trapping time direction. Two fixed points in one interval
would then require another fixed point between them without this attracting
crossing, which is impossible. The increasing return map also has no higher
periods. A periodic orbit cannot cross a strictly transverse closed level in
only one direction. The remaining bands have strictly monotone $H$.
Consequently exactly three periodic orbits lie wholly within the disk.
They are isolated, nested, and stable, unstable, stable from inside out.
This local argument makes no assertion about other orbits outside the disk.
