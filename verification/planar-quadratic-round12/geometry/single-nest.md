# A sparse kinetic realization of one nest of quadratic limit cycles

This appendix proves an affine transport result independently of the [single-nest upper bound](../README.md).

## Result

Write $L_2$ for the supremum of the sizes of single nests of limit cycles of unrestricted real quadratic vector fields in the plane. A nest here means a set of mutually nested isolated periodic orbits. A positive cycle lies wholly in $(0,\infty)^2$. The reactant order of every reaction below is at most two.

**Theorem.** If an unrestricted quadratic field has $n$ nested limit cycles, each of the following classes contains a system with at least $n$ nested positive limit cycles.

1. Networks with at most **seven reactions**, product molecularities at most three and positive rational rates.
2. Networks with at most **six reactions**, arbitrary product molecularities and positive rational rates.

The two realizations may be different. For a generic real quadratic field and one chosen nest, the first construction preserves the field exactly up to an invertible affine change and possibly time reversal, using real rates. The rational conclusions allow arbitrarily small perturbations before and after the change of coordinates. The second construction may require arbitrarily large integer product coefficients.

Goel's Theorem A [1] bounds the total number by two if there is more than one occupied positive nest. His Section 4, using Galias and Tucker [2], gives a nest of three. Consequently **$S(2)=L_2$**, also if either of the two network restrictions above is imposed in the definition of $S(2)$. In particular a rational four-cycle example of order at most two exists if and only if some unrestricted real quadratic field has four nested cycles. The construction does not establish that either exists.

## 1. Preparing a nest

Each periodic orbit encloses an equilibrium by the planar index theorem. For completeness, the field along a regular simple periodic curve has tangent winding of absolute value one, whereas a nonvanishing field on the closed disk would give winding zero. An equilibrium inside the innermost chosen cycle is thus inside all the others. At such an equilibrium $p$, the derivative cannot have a real eigenvector $v$. Otherwise, with $F_2$ denoting the homogeneous quadratic part,
$$
\det(v,F(p+rv))=r^2\det(v,F_2(v)).
$$
The line is invariant or is crossed only in one direction. Both possibilities contradict a periodic orbit enclosing $p$. In particular the eigenvalues form a nonreal conjugate pair. There is no need to assume that their real parts are nonzero.

We can realize at least the chosen count in an open set of nearby quadratic fields. Choose disjoint thin tubular annuli about the selected cycles, each with a transverse arc at angle zero and an angular coordinate increasing along the original flow. These conditions persist near each cycle. Shrink the transverse intervals so all their one-turn trajectories remain in the respective annulus, also for nearby fields. A zero of the analytic one-turn displacement gives a periodic orbit winding once, with one crossing of the arc. Disjoint intervals carrying strict opposite signs at their endpoints give distinct isolated periodic orbits. Their graphs over the angle are nested, likewise across the annuli. Strict signs persist under small coefficient perturbations.

For an isolated cycle with displacement changing sign, one such interval already exists. Otherwise select endpoints on opposite sides of its fixed point at which the displacement has the same nonzero sign. Rotate the output field to $F_\theta=R_\theta F$ by a small constant angle. The derivative in $\theta$ of the displacement at the old fixed point is nonzero. Indeed, if $\gamma$ has period $T$, $J=R_{\pi/2}$ and $w$ is the parameter derivative of the trajectory starting at $\gamma(0)$, then $w'=DF(\gamma)w+JF(\gamma)$, $w(0)=0$. Hence
$$
\frac{d}{dt}\det(F(\gamma),w)
=\operatorname{div}F(\gamma)\det(F(\gamma),w)+\lVert F(\gamma)\rVert^2.
$$
The determinant is positive at $T$. The return-time correction is parallel to $F$ and the transverse coordinate has nonzero determinant factor. Therefore one sign of a small angle gives two sign brackets, one to either side of the old fixed point. Choose the angle sign that works for at least half of all the non-sign-changing cycles. The other cycles of that type can be discarded. The existing sign changes persist. Together this gives at least the original count, with disjoint brackets after slightly shortening any intervals sharing an endpoint. This argument uses only finitely many selected cycles and is the single-nest version of the rotation argument in [1].

## 2. Selecting a real direction at infinity

Write $F=(P,Q)$. Start in the open set just obtained. By an arbitrarily small perturbation we can suppose the binary cubic $C(v)=\det(v,F_2(v))$ has three simple complex projective roots, hence either one or three real roots. Its discriminant is a nonzero polynomial in the coefficients, as every binary cubic is obtainable in this form. In a frame with first axis a real root, the quadratic parts are
$$
P_2=a x^2+dxy+e y^2,\qquad Q_2=bxy+c y^2.
$$
Simplicity is $b-a\ne0$. The ratio $a/(a-b)$ is independent of the adapted frame and time direction. Indeed $F_2(v)=a v$ and the derivative of $F_2$ at $v$ acts by $b$ on the quotient by the line of $v$. Both coefficients scale together when the generator or time scale changes.

**If there are three real directions, choose one with $a/(a-b)<1$.** To see that one exists, start from any coordinates with vertical axis not a root. Put $C_*(s)=Q_2(1,s)-s P_2(1,s)$ in those coordinates. For the frame $((1,s_i),(0,1))$ associated with a root $s_i$, we have $a_i=P_2(1,s_i)$ and $b_i-a_i=C_*'(s_i)$. The partial fractions of $P_2(1,s)/C_*(s)$, which behaves as $-1/s$ at infinity, give
$$
\sum_i\frac{a_i}{a_i-b_i}=1 .
$$
In the one-real-direction case just choose that direction.

Arrange in addition $a b(2a-b)\ne0$. If necessary, perturb the coefficients of $x^2$ in $P$ and $xy$ in $Q$ slightly in the adapted frame. This preserves the direction, the number of real simple roots and any strict ratio inequality selected above. The coefficient of $x$ in $Q$ is now $b y+\kappa$. On $y=-\kappa/b$, the normal component is constant. Arrange that this constant is nonzero by a small perturbation to the constant term of $Q$. All these perturbations fit within the open set. Equivalently, the exceptional conditions can be avoided on an open dense set of fields, since simple roots vary continuously locally.

Translate this line to $y=0$. The selected cycles cannot meet it, since all crossings would have the same direction. They and the chosen enclosed equilibrium lie on the same side. Orient and scale $y$ so the equilibrium has height 1. Reverse time if necessary to give $Q(x,0)=m>0$. A shear $x_{\rm new}=x+(c/b)y$ in coordinates with current quadratic coefficient $c$ of $y^2$ in $Q$ removes that term. Translate $x$ to place the equilibrium at $(0,1)$, and reflect $x$ if needed to have $a-b>0$. Relabel the resulting coefficients. We have
$$
\begin{aligned}
P&=a x^2+dxy+e y^2+p x+q y+r, & r&=-q-e,\\
Q&=m-my+bxy, & m&>0,\quad a-b>0,\quad ab(2a-b)\ne0.
\end{aligned}
\tag{1}
$$
The earlier selection implies that if $b>0$ then there was precisely one real projective root. In that case
$$
W(t)=(a-b)t^2-dt+e>0\quad\text{for every real }t,
\qquad d^2<4(a-b)e ,
\tag{2}
$$
since $W(t)$ is the negative of the directional determinant at $(-t,1)$. The nonreal eigenvalues give
$$
(p+d+m)^2+4b(q+2e)<0 .
\tag{3}
$$

## 3. A sparse affine chart

Set $h=2a-b$ and take
$$
x=u+X-tY,\qquad y=Y,\qquad
U=d-ht,\qquad u=\frac{q-t(p+m)}{ht-d}
\tag{4}
$$
whenever the denominator is nonzero. Then
$$
\begin{aligned}
\dot X &= A+B X+aX^2+U XY+W Y^2,\\
\dot Y &= m+D Y+bXY+Z Y^2,
\end{aligned}
\qquad
\begin{aligned}
A&=a u^2+p u+r+tm, & B&=2au+p,\\
D&=bu-m, & Z&=-bt,\\
W&=(a-b)t^2-dt+e .
\end{aligned}
\tag{5}
$$
Indeed, the coefficient of $Y$ in $P+tQ$ is $Uu+q-t(p+m)=0$. We can also take finite limits of (4) when that identity remains true.

If $A,W\ge0$ and $u<t$, the chart is kinetic and retains the nest. Its face coefficients are nonnegative, its equilibrium is $(t-u,1)$, and every surrounding cycle meets a ray from that equilibrium to infinity wholly within the open positive quadrant. All future points remain in that quadrant. On a compact rectangle up to any proposed first exit, local Lipschitz continuity and the face signs give $\dot X\ge-KX$, $\dot Y\ge-KY$ for some finite $K$. Thus a finite first exit is impossible. Periodicity gives the whole cycle.

These conditions always hold for sufficiently large positive $t$, since $u$ is bounded then, $A\sim mt$ and $W\sim(a-b)t^2$. For the sharper reaction counts we will exploit other values of $t$.

## 4. Counting reactions

A monomial with exponent vector $\alpha$ and coefficient vector $k(\beta-\alpha)$ is the contribution of the reaction $\alpha\to\beta$ at rate $k>0$. Zero terms are omitted. In (5), the pure $X,Y,X^2$ monomials each require at most one reaction, adding or removing one corresponding molecule. These three reactions always have products of degree at most three. It remains to realize the constant, $XY$ and $Y^2$ vectors. Each individually takes at most two reactions with products of degree at most three via separate unit changes in each nonzero coordinate. Multiplying the first coordinate by $s>0$ scales the first entry of every vector by $s$, up to a common positive factor for that monomial. We use this to match reaction directions.

### Case I. $b>0$

Here $a>b>0$, and (2) holds. Choose the positive root $t$ of
$$
bt^2+dt=2e .
$$
It exists since $e>0$. Then $2W=t(ht-d)$, so $L=ht-d>0$. Put $\zeta=-q-2e$ and $f=p+d+m$. From (3), $\zeta>0$ and $f^2<4b\zeta$. Thus
$$
-Lu=\zeta+bt^2+ft>0.
$$
In particular $u<0<t$. Also $r=\zeta+e>0$. If $p\le0$, then $au^2+pu+r>0$. If $p>0$, the inequalities above and Cauchy–Schwarz give
$$
p=f-d-m <2\bigl(\sqrt{b\zeta}+\sqrt{(a-b)e}\bigr)
\le 2\sqrt{a(\zeta+e)} .
$$
Thus the same quadratic is everywhere positive. In both cases $A>0$.

The mixed and pure second-degree vectors in question are
$$
(U,b)=(-L,b),\qquad (W,Z)=(tL/2,-bt).
$$
After scaling the first coordinate by $s=b/L$, they are positive multiples of $(-1,1)$ and $(1,-2)$, respectively. Hence they require just $X+Y\to2Y$ and $2Y\to X$. With the two separate constant inflows this gives at most seven reactions. For the six-reaction conclusion, combine the two constant inflows after rational approximation as in Section 5.

### Case II. $b<0$

For large positive $t$, both constant entries and both $Y^2$ entries are positive. Set $s=(-b)/|U|$, so the mixed vector points along $(\operatorname{sgn}U,-1)$. Its reaction is $X+Y\to 2X$ or $X+Y\to\varnothing$. The positive pairs for the constant and $Y^2$ can each be combined after rational approximation if products are unrestricted. This gives six reactions.

For the seven-reaction realization with bounded products, decrease $t$ from infinity. More precisely, let $(T,\infty)$ be the unbounded component of the set
$$
t>0,\qquad U\ne0,\qquad A>0,\qquad W>0.
$$
Throughout this component $u<t$. The inequality holds for large $t$ and equality would force the first component at the equilibrium to equal $A+W>0$.

If $u$ has a finite limit at $T$, take the limiting coefficients. Here $u\le T$, $A,W\ge0$. Equality $u=T$ would require $A=W=0$, making the line $X=0$ invariant through the equilibrium, contrary to its nonreal eigenvalues. Thus $u<T$. At least one of $A,W,Z,U$ vanishes, since $T=0$ gives $Z=0$. If $U\ne0$, use $s=(-b)/|U|$ for the mixed vector. One of the constant and $Y^2$ vectors then takes at most one reaction, and the other at most two. If $U=0$, the mixed vector already has one nonzero entry. Combine the constants as $\varnothing\to X+Y$ by choosing $s=m/A$ when $A>0$, or use a single inflow if $A=0$. The $Y^2$ vector takes at most two reactions. Either way the total is at most seven.

The remaining possibility is a pole at $T$, where $U\to0$ and $|u|\to\infty$. Positivity of $A$ and $a\ne0$ force $a>0$. The continuous ratio
$$
R(t)=\frac{(-b)A}{m|U|}
$$
tends to infinity at $T$ and tends to $(-b)/(2a-b)<1$ at infinity. Choose $R(t)=1$. The scale $s=(-b)/|U|$ then both balances the mixed vector and makes the constants equal, leaving at most two reactions for $Y^2$. This completes the bounded-product construction.

## 5. Rationality and stability

The sign brackets from Section 1 persist under affine conjugacy. Under reversal of time, the local return map is inverted. Its displacement has the opposite sign at the old bracket endpoints where both maps are defined, since the map is increasing. Equivalently, one can pull an arbitrary small perturbation of the final field back by the fixed affine map and time sign. In either argument choose the annuli thin enough to stay inside the open quadrant around the retained cycles, shortening sign brackets around isolated sign-changing roots as necessary. The resulting strict signs persist, so sufficiently small perturbations of the final coefficients preserve the claimed count. For the seven-reaction construction simply approximate every positive rate by a positive rational, keeping reaction directions fixed.

For six reactions first approximate the rates of the pure terms and the already balanced pairs by positive rationals. Independently approximate both entries of every remaining positive pair by positive rationals. If a pair at reactant $\alpha$ is now $(j/N,k/N)$, with positive integers $j,k,N$, use the single reaction $\alpha\to\alpha+(j,k)$ with rate $1/N$. Here $\alpha=(0,0)$ or $(0,2)$. This keeps the fields arbitrarily close and gives the asserted rational six-reaction realization.

## 6. A rational affine chart for a fixed generic rational field

A separate refinement keeps the original dynamics exactly at the expense of the sparse reaction count. Suppose a generic field with a chosen nest is already rational, even if its real direction at infinity is irrational. Start from (1), pick a finite $u$ with
$$
H=Q_y(u,0)-P_x(u,0)=(b-2a)u-m-p>0
$$
and take rays $(1,0),(-1,\delta)$ from $(u,0)$ for sufficiently small $\delta>0$. The focus is inside. On the second ray the coefficients of $Q+\delta P$, in increasing powers of the ray parameter, are
$$
m+\delta P(u,0),\qquad \delta H+\delta^2P_y(u,0),\qquad
\delta(a-b)-\delta^2d+\delta^3e,
$$
all strictly positive. On the first ray the normal component is initially constant. Tilt the first ray to $(1,-\varepsilon)$ and change the vertex to $(u,c_0\varepsilon)$, where $bc_0>H$. Its normal component $Q+\varepsilon P$ has constant term tending to $m$, linear coefficient $\varepsilon(bc_0-H)+O(\varepsilon^2)$, and quadratic coefficient $\varepsilon(a-b)+O(\varepsilon^2)$. They are positive for sufficiently small $0<\varepsilon<\delta$. The second face stays strict by continuity. The actual coefficients divide by the positive determinant $\delta-\varepsilon$. The focus remains inside.

All six face coefficients and the two focus coordinates are now strictly positive. Approximate the **entire composite affine change** in the original coordinates by one with rational entries and nonzero determinant, preserving those strict inequalities and the time sign. The resulting transformed field is rational, retains the entire nest exactly by Section 3, and uses at most twelve unit-change reactions with products of degree at most three. This argument does not rely on persistence of any nonhyperbolic cycle.

## 7. Scope of the reaction count

Seven reactions are optimal for a generic exact affine representation when a uniform product bound is imposed. For a fixed bound there are finitely many templates with at most six reactions. For each, pulling its field back by an affine map $z\mapsto Mz+c$ uses at most six rates and six affine parameters. A positive constant time factor can be absorbed in the rates, and a time sign is a discrete choice. Normalize one nonzero matrix entry to $+1$ or $-1$ by multiplying $M,c$ by $\lambda>0$. Multiplying each rate of reactant degree $j$ by $\lambda^{1-j}$ cancels this change in $M^{-1}F(Mz+c)$. Thus each of finitely many charts gives twelve output coefficients as rational functions of at most eleven variables. They satisfy a nonzero polynomial relation by algebraic dependence. The finite union and its closure lie in a proper algebraic subset of coefficient space. This is an obstruction to generic exact representation or density with bounded products and six reactions. It gives no lower bound on the reaction count needed to attain a particular number of cycles.

## References

1. Dave Goel, [Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium](https://hexagonmath.org/pdf/2612.01344v1), Hexagon 2612.01344v1, 2026. See Theorem A and Sections 3–4.
2. Z. Galias and W. Tucker, *The Songling system has exactly four limit cycles*, Applied Mathematics and Computation 415 (2022), 126691.
