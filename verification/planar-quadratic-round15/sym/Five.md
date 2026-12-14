# Five reactions with two hyperbolic limit cycles

The construction below gives one repelling and one attracting limit cycle for **every** $0<\mu\le10^{-10}$. This includes the specific value $\mu=10^{-42}$ used in the Lean certificate. We use the polynomial energy idea of Dave Goel, *Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium*, §5. Here one energy works throughout the family and at both equilibria. The estimates below can also be checked using Python 3 and the standard library by running `python3 five.py`.

## The network and the change of coordinates

Set

$$
w=\mu/1000,\qquad h=1-w^2,\qquad d=1+\mu,\qquad v=1+wd .
$$

All five rates are positive. They are rational for rational $\mu$. A reaction with source $mX+nY$ has flux equal to its listed rate times $x^my^n$.

| Reaction | Rate |
|---|---:|
| $2X\to 3X+Y$ | $1/4$ |
| $X+Y\to\varnothing$ | $1$ |
| $2Y\to X+4Y$ | $h$ |
| $Y\to\varnothing$ | $h(1+v)$ |
| $\varnothing\to Y$ | $hv$ |

To impose a product bound of four, replace the third reaction by $2Y\to X+2Y$ at rate $h$ and $2Y\to3Y$ at rate $2h$. This preserves the vector field and gives six reactions.

The equations factor as

$$
\dot x=P=(x/2-y)^2-w^2y^2,\qquad
\dot y=Q=P+h(y-1)(y-v).
$$

Use $x=2(1+w(X+Y))$, $y=1+wY$, and $\tau=wt$. The coordinate change has positive determinant $2w^2$. Write $A=X^2-(1+wY)^2$. The transformed equations are

$$
\frac{dX}{d\tau}=\tfrac12 A-V,\qquad
\frac{dY}{d\tau}=V=A+hY(Y-d).
$$

The equilibria $p=(-1,0)$ and $q=(v,d)$ have traces $1-hd-2w$ and $hd-v(1+2w)$ and determinants $hd$ and $vhd$. The two coordinate charts used next keep them about two units apart as $\mu$ tends to zero. In the limiting field the map $(X,Y)\mapsto(-X,1-Y)$ reverses time.

## One computation for both equilibria

Use local coordinates $(u,z)$, with the time direction specified in the table.

| Center | $X$ | $Y$ | Time variable |
|---|---:|---:|---:|
| $p$ | $-1+u$ | $-u-z$ | $\tau$ |
| $q$ | $v-u$ | $d+u+z$ | $-\tau$ |

In both rows the local velocity is $F=(U,W)=(A/2-V,-A/2)$ after substituting the indicated coordinates. At $\mu=0$ it becomes

$$
F_0=(-z-\tfrac32u^2-2uz-z^2,\ u-\tfrac12u^2).
$$

Write $L=U\partial_u+W\partial_z$ and $H=r^2=u^2+z^2$. Define

$$
\begin{aligned}
E={}&H+\mu(uz-u^2)-\tfrac53u^3+3u^2z+\tfrac83z^3\\
&-\tfrac54u^4-\tfrac{41}{8}u^3z-3u^2z^2-\tfrac78uz^3,\\
\phi={}&2u-3z-2u^2-\tfrac14uz .
\end{aligned}
$$

At zero parameter the cubic and quartic terms in $E$ remove all terms through degree four in $L E$ except $7H^2/8$. The quadratic correction in $\mu$ accounts for the leading damping. The following bounds include all perturbations and both time directions.

For a remainder $R=\sum c_{ijm}u^iz^j\mu^m$ in the table, every nonzero coefficient satisfies $i+j\ge n$ and $i+j+2m\ge k$. In the region $0<r\le2\sqrt\mu$, writing $\epsilon=\sqrt\mu\le10^{-5}$, we have

$$
\frac{|R|}{r^n\epsilon^{k-n}}\le
\sum_{i,j,m}|c_{ijm}|\,2^{i+j-n}(10^{-5})^{i+j+2m-k}.
$$

Collecting like terms gives the following upper bounds on the right side.

| Remainder | $n$ | $k$ | Both charts |
|---|---:|---:|---:|
| $E-H$ | 2 | 2 | $1/1000$ |
| $uE_u+zE_z-2H$ | 2 | 2 | $1/1000$ |
| $uW-zU-H$ | 2 | 2 | $1/1000$ |
| $LE+\mu H-7H^2/8$ | 2 | 4 | $1/20$ |
| $\operatorname{div}F-L\phi+\mu-7H/4$ | 0 | 2 | $1/20$ |

## Existence and isolation

The first two bounds show that $E$ is strictly increasing on each radial segment and $0.999H\le E\le1.001H$. Thus $E=\mu$ and $E=3\mu/2$ are smooth, nested closed curves in $0<r<2\sqrt\mu$. Write $K$ for the closed annulus they bound.

On its inner boundary $LE<0$ since $-1+1/20+7/(8\cdot0.999)<0$. On its outer boundary $LE>0$ since $-1-1/20+21/(16\cdot1.001)>0$. So **backward** local time traps trajectories in $K$. The angular estimate $uW-zU\ge0.999H$ excludes equilibria. Poincaré–Bendixson gives a periodic orbit in the interior of $K$, and the nonzero angular velocity ensures that it surrounds the chart origin.

Throughout $K$,

$$
\operatorname{div}F-L\phi\ge
\left(-1-\tfrac1{20}+\tfrac7{4\cdot1.001}\right)\mu>0.
$$

Integrating along the periodic orbit in forward local time eliminates $L\phi$. The nontrivial Floquet multiplier is therefore greater than one. The orbit is hyperbolic and repelling in local time. It repels in physical time at $p$ and attracts in physical time at $q$.

The enclosing disks $r\le2\sqrt\mu$ map to disjoint ellipses in $(X,Y)$, since their projections on $X$ have radius at most $2\cdot10^{-5}$ around $-1$ and $v$. On each ellipse and throughout its interior $|X|,|Y|<2$. Since $w\le10^{-13}$, both physical concentrations are strictly positive. The invertible affine change preserves disjointness of interiors. This proves the claimed two occupied nests.
