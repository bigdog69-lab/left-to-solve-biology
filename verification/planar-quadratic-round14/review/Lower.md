# Why two occupied nests require at least seven reactions

**Theorem.** A two-species mass-action network with positive rate constants, at most two molecules per reactant complex and at most three per product complex has at least seven reactions if it has two positive limit cycles with disjoint interiors.

We count each reaction once, including each occurrence of a shared reactant complex. A positive limit cycle is an isolated periodic orbit contained in the open positive quadrant. In the Lean statement `Separated`, the interior consists of points in bounded connected components of the complement. The argument works for arbitrary positive real rates. It requires no enumeration of networks and no assumption that a cycle is hyperbolic.

The proof has two parts. First, two occupied nests force a short list of coefficient constraints. Those constraints alone allow two positive equilibria with nonreal eigenvalues. The second part rules out a limit cycle around one of them.

## 1. Ordering the equilibria

Write the vector field as $F=(P,Q)$, with

$$
\begin{aligned}
P &= a x^2-bxy+c y^2+d x+e y+f,\\
Q &= g x^2-jxy+i y^2+h x+k y+\ell .
\end{aligned}
$$

For a source $mX+nY$ and product $M X+N Y$, the contribution is a positive scalar times $x^m y^n(M-m,N-n)$. Consequently

$$
c,e,f,g,h,\ell\ge 0 .
$$

These inequalities will be used even when some coefficients vanish.

Each periodic orbit of a planar quadratic field surrounds a unique equilibrium, whose Jacobian has nonreal eigenvalues. We use Alex Gerko's `periodic_orbit_mark` for this fact. The equilibrium surrounded by a positive orbit is positive, since a point on or beyond an axis has a ray to infinity avoiding the orbit. The disjoint interiors therefore supply two distinct positive equilibria.

For any such equilibrium $z$, the quadratic form

$$
R_z(v)=\det(v,DF(z)v)
$$

does not vanish on nonzero vectors, since a zero would give a real eigenvector. Its sign is that of $Q_x(z)$ and of $-P_y(z)$. Along the chord $v=q-p$ between two equilibria, quadraticity gives

$$
(DF(p)+DF(q))v=2(F(q)-F(p))=0 .
$$

Thus the two rotations are opposite. Name the points so that $R_p<0<R_q$ on nonzero vectors. In particular

$$
P_y(p)>0>P_y(q), \qquad Q_x(p)<0<Q_x(q).
$$

The coefficient signs already force $b,j>0$. We claim $p_y/p_x>q_y/q_x$. Otherwise, comparing

$$
\frac{P_y}{x}=-b+2c\frac yx+\frac e x,\qquad
\frac{Q_x}{y}=2g\frac xy-j+\frac h y
$$

at $p$ and $q$ would give both $p_x<q_x$ and $p_y>q_y$, a contradiction.

If $p_x>q_x$, this ratio order implies $p_y>q_y$. Interchanging the species and exchanging the names of the points restores the rotation signs and ratio order, now with $p_x<q_x$. We can therefore assume $p_x\le q_x$. At an equilibrium $z=(x,y)$ the homogeneous parts cancel to give

$$
\frac{R_z(z)}{xy}=d-k+e\frac yx-h\frac xy+\frac{2f}{x}-\frac{2\ell}{y}.
$$

The left side increases strictly from $p$ to $q$. Every term on the right except the last is nonincreasing. Hence $\ell>0$ and $p_y<q_y$. The ratio order now forces $p_x<q_x$ as well. Write

$$
p=(u,s),\quad q=(v,t),\qquad 0<u<v,\quad 0<s<t,\quad ut<vs.
$$

These arguments appear in `OrderedBase.lean` and `Ordered14.lean`. In `Marks14.lean` the two ordered points still have surrounding cycles. Indeed, swapping coordinates transports cycles, and the opposite-rotation argument allows at most two equilibria with nonreal eigenvalues in total. Positivity of the surrounding cycles also follows from the face signs and `weakPersistence`.

## 2. The reaction budget

Both $x^2$ coefficients are strictly positive. For $g$, compare $Q_x=2gx-jy+h$ at the ordered points. For $a$, subtraction of the two equilibrium equations gives

$$
a uv(v-u)+u(t-s)P_y(q)
=c\bigl(u(t-s)^2+s^2(v-u)\bigr)+es(v-u)+f(v-u).
$$

The right side is nonnegative and the second term on the left is negative. Hence $a>0$.

A single reaction with source $2X$ cannot supply both positive coefficients. Its product would need at least three copies of $X$ and one of $Y$. At least two such reactions are necessary. The mixed coefficients require a source $X+Y$, and $\ell>0$ requires an empty source. This accounts for four reactions.

At least one linear coefficient must be nonzero. If $d=e=h=k=0$, then $R_z(z)/x=2f y/x-2\ell$ at an equilibrium. This expression cannot increase from negative to positive as $y/x$ decreases. A source $X$ or $Y$ is therefore required.

Assume from now on that there are at most six reactions.

* **If $c=0$**, then $P_y(p)=e-bu>0$, so $e>0$. In $P(p)=a u^2+du+f+sP_y(p)=0$, we must have $d<0$. Both linear sources occur. There is no room for a $2Y$ source, so $i=0$.
* **If $c>0$**, a $2Y$ source is present. There are exactly six reactions. Besides the two $2X$ reactions, there is one each with source $X+Y$, the empty complex, $2Y$, and one linear source. The mixed reaction must have the empty product, so $j=b$. The $2Y$ reaction makes at least one $X$, leaving room for at most two $Y$ in its product, so $i\le0$.

In the second case we also have $d\ge0$ and $k\le e$. To check this, first suppose the only linear source is $X$. Then $e=k=0$. If $d\le0$, the expression

$$
\frac{R_z(z)}x=d y-hx+2f\frac yx-2\ell
$$

cannot increase from $p$ to $q$, which is impossible. Thus $d>0$. If the only linear source is $Y$, then $d=h=0$. Write its product as $M X+N Y$. The inequality $k>e$ would require $N-1>M$ with $M+N\le3$, so $M=0$ and $k>0=e$. The same contradiction follows from $R_z(z)/x=-k y+2f y/x-2\ell$.

The formal counting arguments are in `Counts14.lean`, `SixLower.lean`, `CountSix.lean` and `CountSixY.lean`. In particular, the reduction gives six as a lower bound for two positive equilibria with nonreal eigenvalues alone.

### Why the cycle hypothesis matters

The example in `SharpSix.lean` attains this equilibrium bound. It has

$$
P=\frac{36}{25}x^2-xy+\frac{y^2}{10}+\frac{24}{25}x,\qquad
Q=\frac{66}{35}x^2-xy+\frac{144}{35}.
$$

One realization uses $2X\to3X$, $2X\to2X+Y$, $X+Y\to\varnothing$, $2Y\to X+2Y$, $X\to2X$, and $\varnothing\to Y$, at respective rates $36/25$, $66/35$, $1$, $1/10$, $24/25$, and $144/35$.

The equilibria $(1,6)$ and $(6,12)$ have Jacobian discriminants $-1913/4375$ and $-14148/4375$ and traces $-79/25$ and $6/25$. At an equilibrium $\operatorname{div}(BF)=B\operatorname{tr}(DF)$ for any smooth multiplier $B$. The opposite traces preclude a strictly positive smooth multiplier with one sign of divergence throughout the quadrant. The next two arguments use more information about the orbit around $p$.

## 3. The strip when $c=0$

This argument needs only $i\le0$. Put $R=e/b$ and $H=P(R,0)$. Since $P_y=e-bx$, we have $u<R<v$ and $P(R,y)=H$ for all $y$. Moreover

$$
uv\bigl(a(v-u)-b(t-s)\bigr)=e(vs-ut)+f(v-u)>0 .
$$

On the line segment joining $p$ to $q$, the restriction of $P$ is a quadratic in $x$ with roots $u,v$ and leading coefficient $a-b(t-s)/(v-u)$. Evaluating it at $R$ gives

$$
H=-(R-u)(v-R)\left(a-b\frac{t-s}{v-u}\right)<0 .
$$

A cycle surrounding $p$ must have a point with $x<R$. It cannot cross the line $x=R$ because every crossing would go strictly to the left. Thus the cycle is contained in the simply connected strip $0<x<R$, $y>0$. The multiplier $1/[y(R-x)]$ gives

$$
\operatorname{div}\!\left(\frac{F}{y(R-x)}\right)
=\frac{-a+H/(R-x)^2}{y}
+\frac{i-(g x^2+h x+\ell)/y^2}{R-x}<0.
$$

The Bendixson–Dulac criterion excludes the cycle.

**Lean implementation.** `Edge14.lean` establishes $H<0$. In `Strip14.lean` the coordinates are exchanged to $(\xi,\eta)=(y,x)$. Gerko's nonvanishing radial slope on the height projection (`Frame.slope_ne`) excludes the level $\eta=R$ from the orbit. The proof reverses time so that the modified divergence is nonnegative. The following return-map argument in `StripFlux.lean` proves the needed Dulac exclusion using the formalized orbit theory.

Write $G$ for that reversed field and $w(\xi,\eta)=\xi(R-\eta)$. The mark is $(s,u)$. Gerko's punctured-disk theorem and chord confinement supply a return along the ray $(s+\rho,u)$ for each $0<\rho\le\rho_*$, where $\rho_*$ is the orbit's intersection with the ray. The return arcs stay in the strip because they lie on horizontal chords of the orbit. Write $T(\rho)>0$ for the returned radius, with $T(\rho_*)=\rho_*$. The normal velocity on the ray is proportional to $\rho$, with nonzero proportionality constant. The return derivative identity therefore reads

$$
T'(\rho)T(\rho)=\rho\exp\left(\int_{\rm arc}\operatorname{div}G\,dt\right).
$$

Since $\operatorname{div}(G/w)\ge0$, the integral dominates $\log w_{\rm end}-\log w_{\rm start}$. Let

$$
W(\rho)=\frac{\rho-s\log(s+\rho)}{R-u},\qquad
W'(\rho)=\frac{\rho}{w(s+\rho,u)}.
$$

It follows that $W(T(\rho))-W(\rho)$ is nondecreasing. It vanishes at $\rho_*$, and it is bounded below by $W(0)-W(\rho)$, which tends to zero as $\rho$ decreases to zero. Thus it vanishes identically. Strict increase of $W$ forces $T(\rho)=\rho$ for every such radius. This gives distinct periodic orbits arbitrarily close to the original intersection, contradicting isolation. The proof uses no assumption on the multiplier of the periodic orbit.

## 4. A vertical-slice proof when $c>0$

Here $a,b,c>0$, $d,e,f\ge0$, $j=b$, $i\le0$ and $k\le e$. We rule out any positive periodic orbit surrounding $p$ by constructing a function that decreases along it.

### The sign at a vertical tangent

Let $z(\tau)$ parametrize the orbit. The curvature numerator

$$
K(z)=\det(F(z),DF(z)F(z))
$$

never vanishes on a quadratic periodic orbit by Gerko's `Loop.curvature_ne`. To determine its sign, choose a nonzero direction $v_0$ for which the homogeneous quadratic part of $F$ is parallel to $v_0$ (`radial_frame`). Such a direction exists since the determinant of a vector with the homogeneous quadratic part is an odd cubic on the circle. Use height $\det(v_0,z)$. The slope of the normal velocity along each line of fixed height equals $R_z(v_0)$ and depends only on height. Gerko's `Frame.slope_ne` says this slope is nonzero on the closed height projection of the orbit. The projection contains the height of $p$, so the slope is negative throughout. At a minimum height the nonzero velocity is parallel to $v_0$, giving $K<0$ there and hence everywhere.

Wherever $P=0$ on the orbit, $K=-P_y Q^2<0$. Thus $P_y>0$ at every such point. This is `Ordered.turn` in `Turns14.lean`.

### A negative value lower on the slice

Let $(x_0,y_0)$ be a point of minimum $x$ on the orbit. There $P=0$ and $P_y>0$, so some $0<y_*<y_0$ has $P(x_0,y_*)<0$. The ray $w(x)=xy_*/x_0$ satisfies $P(x,w(x))<0$ for every $x\ge x_0$. Indeed, for $\lambda=x/x_0\ge1$,

$$
P(\lambda x_0,\lambda y_*)
=\lambda^2 P(x_0,y_*)-\lambda(\lambda-1)(d x_0+e y_*)-(\lambda^2-1)f<0.
$$

At every orbit point with $P=0$ we must have $y>w(x)$, because $P_y>0$ and $P$ is increasing above that root. If a point with $P>0$ had $y\le w(x)$, the continuous function $\min(P,w(x)-y)$ on the orbit would pass from negative at $(x_0,y_0)$ to nonnegative. A zero would require either $P=0$ with $w(x)\ge y$, or $w(x)=y$ with $P\ge0$. Both are impossible. This proves `Ordered.negative_below` in `Slice14.lean`.

### A decreasing function

Put $A(x)=a x^2+d x+f$, $B(x)=b x-e$, so $P=A-By+cy^2$. For an orbit point with $P\ne0$ there is a $w\in(0,y]$ with $P(x,w)\le0$, using $w=y$ if $P<0$. Since $A>0$ and $c>0$, it follows that $B>0$, $B^2\ge4cA$ and the upper root

$$
r(x)=\frac{B(x)+\sqrt{B(x)^2-4cA(x)}}{2c}
$$

satisfies $P(x,y)(y-r)>0$. Indeed, $P<0$ lies between the two roots, and $P>0$ with a lower nonpositive value lies above both. Factoring $P=(y-r)(c(y+r)-B)$ gives $c(y+r)>B$. Therefore

$$
2cx(2ax+d)\le 4cA\le B^2\le Bbx<c(y+r)bx .
$$

At the midpoint $m=(y+r)/2$, this gives $P_x(x,m)=2ax+d-bm<0$. Also $Q_y(x,m)=-bx+2im+k\le -B<0$.

Let $D(x,y)$ be the primitive in $y$ of the divergence, zero at $y=0$,

$$
D(x,y)=\bigl((2a-b)x+d+k\bigr)y+(i-b/2)y^2 .
$$

Since the divergence is affine, its average between $r$ and $y$ equals its value at $m$. Hence

$$
P(x,y)\bigl(D(x,y)-D(x,r)\bigr)
=P(x,y)(y-r)\operatorname{div} F(x,m)<0
$$

whenever $P\ne0$. This calculation is checked in `SliceRoots.lean` and `SliceSign.lean`.

For a globally continuous formula, extend $r$ by replacing the discriminant under the square root by its maximum with zero. This agrees with the upper root on all relevant slices. Define

$$
V(x,y)=\int_0^y P(x,s)\,ds
-\int_0^x\bigl(D(u,r(u))+Q(u,0)\bigr)\,du .
$$

Along the flow,

$$
\frac{d}{d\tau} V(z(\tau))
=P(x,y)\bigl(D(x,y)-D(x,r(x))\bigr).
$$

Only continuity of $r$ is needed for this derivative. The expression is nonpositive everywhere on the orbit and strictly negative wherever $P\ne0$. At a minimum of $y$ the velocity has $Q=0$ and therefore $P\ne0$ by regularity. A differentiable periodic function cannot be nonincreasing with a strictly negative derivative somewhere. This contradicts periodicity and finishes the exclusion.

The derivative calculation appears in `RootDrop.lean`, the periodicity argument in `Drop14.lean`, and their application in `RootExclusion.lean` as `Ordered.root_exclusion`.

The two cases exhaust the reaction budget. Thus six or fewer reactions cannot give two positive limit cycles with disjoint interiors.

The assembled proof is `Chemical.Nests.seven_lower_roots` in `SevenLower.lean`. The theorem `Chemical.Nests.seven_lower` uses the same reduction and strip exclusion with an alternative affine identity in the positive $c$ case. The seven-reaction witness completes `Chemical.Nests.minimum_seven`.
