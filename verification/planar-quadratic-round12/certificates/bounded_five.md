# A five-reaction quadratic system with three hyperbolic cycles

One network supports two independently verifiable statements.

* At explicit positive rational rates it has three nested, hyperbolic, positive limit cycles.
* At positive algebraic rates it has a weak focus of order three with a transverse three-parameter unfolding. Five reactions are minimal for this **transverse mechanism**. The minimum for three cycles by other mechanisms does not follow from this argument.

All reactants have molecularity at most two and all products have molecularity at most three. Run `python -I -B -S bounded_five.py` with the companion `verify.py` alongside the script. The checker uses exact arithmetic and the Python standard library.

## Network

With parameters $h,A,\mu$, write
$$
u=\frac{A/h+2A+h+2\mu}{h},\qquad D=1-A/h-uh.
$$

| Reactant | Product | Rate |
|---|---|---|
| $\varnothing$ | $X+Y$ | $A$ |
| $X$ | $2X$ | $D$ |
| $X+Y$ | $2Y$ | $1$ |
| $2X$ | $3X$ | $u$ |
| $2Y$ | $Y$ | $A+h$ |

The equations are
$$
\dot x=A+Dx-xy+ux^2,\qquad
\dot y=A+xy-(A+h)y^2.
$$
The point $(h,1)$ is an equilibrium. With $k=2A+h+\mu$ its Jacobian is
$$
\begin{pmatrix}\mu+k&-h\\1&\mu-k\end{pmatrix}.
$$
This choice treats the trace as one independent parameter, leaving two further parameters for the first two focal quantities.

## Explicit rational example

Set
$$
h=\frac{5129}{13434},\qquad
A=h\,\frac{100237415}{678881579},\qquad
\mu=-\frac{1}{4748006160350919214080}.
$$
The three cycles, from inside out, are **repelling, attracting, repelling**. This sign order matters because the trace in this example is negative.

The program reconstructs the polynomial field from the five reactions and checks the positive equilibrium. It applies the exact radial barrier and divergence correction in `verify.py`, described in its companion README. For clarity, the equilibrium coordinates here are $(h,1)$ and the squared-radius scale, called $h$ in the general checker, will be written $H_0=10^{-7}$. Use
$$
t=1/3,\quad \xi=x-h,\quad \eta=\frac{h(y-1)-k\xi}{t},
\quad w=\frac{h-k^2}{t^2},\quad
\rho^2=w\xi^2+\eta^2,\quad R=11/10000 .
$$
Use time $t$ times the original time. The program verifies $w\ge1$, positivity of both species on $\rho\le R$, and positive angular velocity away from the equilibrium. The barrier $H=\rho^2+O(\rho^3)$ and divergence correction $W$ have degree 14. Each positive $H/H_0$ level through 10 is a simple closed curve inside the chart, since $H$ increases on each ray and $|H/\rho^2-1|\le 1/25$.

For the rescaled field $F$, put $\Delta=\mu/(18t)<0$. The exact Bernstein tests with the remainder bounds in the companion README give the following signs.

| Range of $H/H_0$ | Quantity | Sign |
|---|---|---|
| $(0,3/4]$ | $F\cdot\nabla H/(\Delta\rho^2)$ | $+$ |
| $[3/4,5/4]$ | $(\operatorname{div}F+F\cdot\nabla W)/\Delta$ | $-$ |
| $[5/4,7/2]$ | $F\cdot\nabla H/(\Delta\rho^2)$ | $-$ |
| $[7/2,9/2]$ | $(\operatorname{div}F+F\cdot\nabla W)/\Delta$ | $+$ |
| $[9/2,8]$ | $F\cdot\nabla H/(\Delta\rho^2)$ | $+$ |
| $[8,10]$ | $(\operatorname{div}F+F\cdot\nabla W)/\Delta$ | $-$ |
| $[10,\infty)$ within the disk | $F\cdot\nabla H/(\Delta\rho^2)$ | $-$ |

The three intervening annuli therefore trap trajectories, the first and third in reversed time. Each has a one-turn map carrying its closed radial interval into its interior. Each contains a periodic orbit. The correction integrates to zero along such an orbit. The sign of the divergence integral gives the claimed strict transverse stability via the exponential formula for the return multiplier. In each trapping direction all fixed points are attracting, so the return map has exactly one fixed point in that annulus. The sign of the radial drift excludes periodic orbits elsewhere in the disk. This proof is local and independent of any global bound.

## Algebraic point and transversality

Now set $\mu=0$. Choose a real root in $(381/1000,382/1000)$ of
$$
J(h)=36h^5-42h^4-5h^3-40h^2-6h+9,
\qquad
A=\frac{h^2(1-h)(3h+2)}{9h^3+4h+3}.
$$
The opposite endpoint signs guarantee existence. The checker uses rational interval bounds to prove that all rates are positive and $w=h-k^2>0$ at these parameters. Here take $t=1$. In the $(\xi,\eta)$ coordinates the field is $(-\eta,w\xi)+Q$ with homogeneous quadratic part $Q$. In increasing order of powers of $\eta$, the two original components of the quadratic part in the new variables have coefficient vectors
$$
f=(u-k/h,-1/h,0),\qquad
g=\bigl(k/h-(A+h)(k/h)^2,\;1/h-2(A+h)k/h^2,\;-(A+h)/h^2\bigr).
$$
Thus $Q$ has components $f$ and $hg-kf$ in the new coordinates.

Let $H_2=w\xi^2+\eta^2$. For $j=3,\ldots,8$ solve the polynomial identities
$$
(-\eta\partial_\xi+w\xi\partial_\eta) H_j+Q\cdot\nabla H_{j-1}
=V_j\rho^j.
$$
At odd degree put $V_j=0$, and at even degree set the pure $\xi^j$ coefficient of $H_j$ to zero. The same coefficient solver as for the rational example checks every identity. For $H=H_2+\cdots+H_8$, this gives
$$
\dot H=V_4\rho^4+V_6\rho^6+V_8\rho^8+O(\rho^9).
$$

The algebraic verification uses degree-at-most-four representatives modulo $J$. It checks every inverse by multiplication, so no assumption of irreducibility is needed. Values are carried with two independent first derivatives in $h,A$. The displayed expression for $A$ fixes only its value at the base point. The two derivative inputs are $(1,0)$ for $h$ and $(0,1)$ for $A$. The program verifies
$$
V_4=V_6=0,\qquad V_8\ne0,\qquad
\det\frac{\partial(V_4,V_6)}{\partial(h,A)}\ne0
$$
by zero remainders and explicit inverses for the two nonzero residues. These checks hold at every root in the chosen interval.

To see the implication for a transverse section, use the radius $r=\rho$ on that section. If $V_{2j}$ is the first surviving term, then over one turn $\rho=r+O(r^2)$ and the return time is $2\pi/\sqrt w+O(r)$. Integrating $\dot H$ and using the section derivative $2r+O(r^2)$ shows that the first term of the displacement is
$$
\frac{\pi}{\sqrt w}V_{2j}r^{2j-1}.
$$
Thus the focus has order three. On the trace-zero surface the cubic return coefficient is a nonzero smooth multiple of $V_4$. On its zero set the quintic coefficient is a nonzero smooth multiple of $V_6$. The linear multiplier is $\exp(2\pi\mu/\sqrt w)$ with nonzero derivative in $\mu$ at zero. These facts and the checked determinant give three independent unfolding directions within the displayed rates.

## Why five is minimal for this unfolding

The parameter count agrees with [Banaji, Boros and Hofbauer (2024)](https://doi.org/10.1007/s11071-024-10068-1). A field whose reactants all have one common degree is homogeneous. A positive equilibrium would then lie on a ray of equilibria, precluding this focus. With two distinct reactant degrees, changing the time scale and applying a common positive spatial dilation normalize two rates locally, one at each degree. Indeed a rate of degree $j$ acquires a factor $c\lambda^{j-1}$ under $z=\lambda Z$ and a constant time scaling by $c$. The two logarithmic factor rows $(1,j-1)$ are independent. These operations preserve the vanishing of each successive focal coefficient on the preceding zero set. A network of $m$ reactions therefore has at most $m-2$ effective directions for the transverse unfolding. Three independent directions require $m\ge5$.

Product molecularity three is also minimal for this example's mechanism. If products and reactants both have degree at most two, write the field as $(P,Q)$ and denote the coefficients of $x^2$ in $P$ and $y^2$ in $Q$ by $p_{20},q_{02}$. Both are nonpositive. In the open quadrant
$$
\operatorname{div}\frac{(P,Q)}{xy}
=\frac{p_{20}}{y}+\frac{q_{02}}{x}
-\frac{P(0,y)}{x^2 y}-\frac{Q(x,0)}{xy^2}\le0.
$$
The expression is either strictly negative everywhere, which excludes periodic orbits by Green's theorem, or identically zero. In the latter case the weighted field has a first integral on the simply connected quadrant. Near a regular closed orbit the integral has nonvanishing gradient, so nearby regular levels are also closed and the orbit is not isolated. Thus bounded bimolecular products cannot give three limit cycles.
