# Five reactions with at most five molecules in each product

Let

$$
w=10^{-45},\qquad h=1-w^2,\qquad d=1+10^{-42},\qquad v=1+wd.
$$

All quantities are exact rational numbers. Rounding $h$ or $v$ to one changes the dynamics.

| Reaction | Rate |
| --- | --- |
| $2X\to3X+Y$ | $1/4$ |
| $X+Y\to\varnothing$ | $1$ |
| $2Y\to X+4Y$ | $h$ |
| $Y\to\varnothing$ | $h(1+v)$ |
| $\varnothing\to Y$ | $hv$ |

With the project's mass-action convention, the two components of the velocity are

$$
P=(x/2-y)^2-w^2y^2,\qquad Q=P+h(y-1)(y-v).
$$

The example has isolated positive cycles surrounding the distinct equilibria $p=(2(1-w),1)$ and $q=(2v(1+w),v)$. Each cycle fits in the open box of coordinate radius $10^{-47}$ around its equilibrium.

The factorization gives all four equilibria by taking $y\in\{1,v\}$ and $x=2(1\pm w)y$. The Jacobian determinant is $h(x/2-y)(2y-1-v)$. Hence the other two points, $(2(1+w),1)$ and $(2v(1-w),v)$, are saddles. `Equilibria15.lean` verifies that these four points are all positive and exhaust the equilibria, and that $p$ and $q$ have nonreal eigenvalues with negative and positive real parts respectively.

## How to find the two cycles

The two factors of $P$ give nearly coincident straight lines. Use $u=(x/2-y)/w$, $z=(y-1)/w$ and rescale time by $\tau=w t$. Writing $A=u^2-(1+wz)^2$ gives

$$
\frac{du}{d\tau}=-\tfrac12 A-hz(z-d),
\qquad
\frac{dz}{d\tau}=A+hz(z-d).
$$

The marked equilibria become $(-1,0)$ and $(v,d)$. In these coordinates the field extends to $w=0$. At $w=0,d=1$, both Jacobians have trace zero and determinant one. At the displayed rational parameters the traces are $1-2w-hd<0$ and $hd-v-2wv>0$. This suggests searching for a small cycle at each mark.

## Exact certificate

`BarrierFive.lean` verifies both annuli directly in affine charts of the original field. Each chart gives a rational matrix $M$, a center $b$ and a field $G$ with $F(b+M\xi)=2^{-149}MG(\xi)$. Alex Gerko’s `FourCycles.Barriers` supplies the polynomial estimates and isolated-cycle theorem. The chart polynomial $H$ has degrees two through four, with quadratic part $R^2=\xi_1^2+(J/S)\xi_2^2$, where $1\le J/S\le4$.

Take $s=-1$ at $p$ and $s=1$ at $q$. The exact coefficients imply the following bounds for the derivative along $G$.

$$
s\dot H=\alpha R^2-\lambda R^4+\varepsilon,\qquad
7.10\cdot10^{-43}<\alpha<7.16\cdot10^{-43},\quad 1.22<\lambda<1.23,
$$

$$
|\varepsilon|\le 2\cdot10^{-90}R^2+2\cdot10^{-41}R^3+5\cdot10^{-41}R^4+317R^5.
$$

For $H=t^2$ in $0<R\le2\cdot10^{-14}$, Gerko’s estimates give $0.99t\le R\le1.01t$. Hence $s\dot H$ is positive on the inner level $t=10^{-22}$ and negative on the outer level $t=10^{-14}$. Lean verifies these signs with `Data.Good` and `Data.outward`. Strict trapping, transverse rotation and the analytic return map give an isolated periodic orbit in each annulus via `Data.nest_in_annulus`.

`NestTransport.lean` returns the cycles to the original coordinates and verifies the project's isolation condition. The two horizontal projections are disjoint. A vertical line outside the horizontal projection of a cycle misses it and is unbounded, so that line cannot contain any point of the cycle’s interior. This proves disjointness of the interiors as well.

In `Chemical.Nests.CapFive`, the theorems `exact`, `size`, `products` and `rational` certify the two separated cycles, the five reactions, the product bound and rational rates. The Python generator also checks the displayed numerical bounds with exact rational arithmetic. To compare its output to the Lean witness, run `python3 make-cap-five.py --check lean/BarrierFive.lean` with Python 3.9 or newer.
