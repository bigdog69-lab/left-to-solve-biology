# A dyadic five-reaction example and a parameter interval

The following five reactions have two positive hyperbolic limit cycles with disjoint interiors for **every** $0<\mu\le2^{-10}$. One cycle attracts and the other repels. Set

$$
w=\mu/8,\qquad h=1-w^2,\qquad d=1+\mu,\qquad v=1+wd .
$$

This supplementary proof uses a different parameter relation from the fixed Lean example. The Lean certificate takes $\mu=10^{-42}$ and $w=\mu/1000$. The argument here uses exact rational polynomial bounds, reproducible by running `python3 wide.py` with Python 3.8 or newer and the standard library.

| Reaction | Rate | Rate at $\mu=2^{-10}$ |
|---|---:|---:|
| $2X\to3X+Y$ | $1/4$ | $1/4$ |
| $X+Y\to\varnothing$ | $1$ | $1$ |
| $2Y\to X+4Y$ | $h$ | $67108863/67108864$ |
| $Y\to\varnothing$ | $h(1+v)$ | $1125968676649983/562949953421312$ |
| $\varnothing\to Y$ | $hv$ | $563018731617279/562949953421312$ |

All rates are positive. Splitting the third reaction into $2Y\to X+2Y$ at rate $h$ and $2Y\to3Y$ at rate $2h$ preserves the field and gives six reactions with at most four molecules per product.

At the endpoint $w=2^{-13}$, $1-h=2^{-26}$ and $v=1+2^{-13}+2^{-23}$. Multiplying each rate, including $2h$, by $2^{49}$ gives a positive integer below $2^{51}$. Thus each rate is exactly representable in binary64. This statement concerns storage of the input rates alone. All proof calculations use rational arithmetic.

## Two coordinate charts

Using flux $k x^my^n$ for a reaction with source $mX+nY$ and rate $k$, the equations are

$$
\dot x=P=(x/2-y)^2-w^2y^2,\qquad
\dot y=Q=P+h(y-1)(y-v).
$$

Set $x=2(1+w(X+Y))$, $y=1+wY$ and $\tau=wt$. The coordinate change has determinant $2w^2>0$. Write $A=X^2-(1+wY)^2$. Direct substitution gives

$$
\frac{dX}{d\tau}=\frac A2-V,\qquad
\frac{dY}{d\tau}=V=A+hY(Y-d).
$$

In each row below, $(u,z)=(0,0)$ is an equilibrium. The constants $B$ and $\rho$ specify the damping scale and the domain of the polynomial estimates.

| Center in $(X,Y)$ | $X$ | $Y$ | Local time | $B$ | $\rho$ |
|---|---:|---:|---:|---:|---:|
| $p=(-1,0)$ | $-1+u$ | $-u-z$ | $\tau$ | $5/4$ | $7/4$ |
| $q=(v,d)$ | $v-u$ | $d+u+z$ | $-\tau$ | $5/8$ | $5/4$ |

After the indicated substitutions the local velocity in both charts is $F=(U,W)=(A/2-V,-A/2)$. Define

$$
H=r^2=u^2+z^2,\qquad T=B\mu,\qquad
L=U\partial_u+W\partial_z,\qquad D=U_u+W_z.
$$

The trace at the local origin is $-T+O(\mu^2)$. At $\mu=0$ the local field reduces to

$$
(-z-\tfrac32 u^2-2uz-z^2,\ u-\tfrac12u^2).
$$

## Polynomial estimates

We use the local energy method of Dave Goel, *Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium*, §5. In each chart we construct a degree-seven energy $E$ and a degree-five polynomial $\phi$ in the local coordinates. Both have polynomial dependence on $\mu$. The estimates on $0<r\le\rho\sqrt\mu$ are

$$
\begin{aligned}
|E-H| &<\tfrac8{25}H,\\
|uE_u+zE_z-2H| &<H,\\
|uW-zU-H| &<\tfrac15 H,\\
|LE+TE-\tfrac78E^2| &<\tfrac1{10}TH,\\
|D+L\phi+T-\tfrac74H| &<\tfrac1{40}T .
\end{aligned}
$$

The construction and finite arithmetic establishing these inequalities are given below.

## Annuli and stability

The energy vanishes at the origin and increases strictly along each ray. At the edge of the disk, $E>(17/25)\rho^2\mu>3T/2$ in both charts. Therefore the levels $E=9T/10$ and $E=3T/2$ are smooth nested closed curves. Let $K$ be their closed intervening annulus.

Since $H<25E/17$, we have

$$
\left|\frac{LE}{TE}+1-\frac{7E}{8T}\right|<\frac5{34}.
$$

At $E=9T/10$ the derivative is negative, and at $E=3T/2$ it is positive. Thus $K$ traps trajectories in backward local time. The angular estimate excludes equilibria there. By Poincaré–Bendixson a periodic orbit lies inside $K$. Its strictly increasing polar angle in forward local time implies that the orbit surrounds the origin.

On $K$, $H>25E/33\ge (25/33)(9/10)T$. Hence

$$
D+L\phi>
\left(-1-\frac1{40}+\frac74\frac{25}{33}\frac9{10}\right)T>0.
$$

Integration along the orbit eliminates $L\phi$. The nontrivial Floquet multiplier exceeds one in forward local time. This proves hyperbolicity and isolation. The cycle around $p$ repels in physical time, and the cycle around $q$ attracts because its chart reverses time.

The two chart disks map to ellipses with disjoint projections on the $X$ axis, of radii at most $7/128$ about $-1$ and $v$. Throughout these disks $|X|,|Y|<2$ and $w\le2^{-13}$, giving $x,y>0$. The affine change back to $(x,y)$ preserves disjointness of interiors.

## Reproducing the estimates

Here is a finite prescription for the two polynomials. The checker re-expands their derivatives and bounds the complete remainders, so its verification uses no assumption about convergence of a formal series.

Assign weights $1,1,2$ to $u,z,\mu$. The operator of weight zero in $L$ is $L_0=-z\partial_u+u\partial_z$. Start the energy at $H$ with residual $LE+TE-7E^2/8$. Start $\phi$ at zero with residual $D+L\phi$. Process weights in ascending order from one through seven for $E$ and through five for $\phi$.

For each term of the current weight $n+2m$ with $n>0$, collect the residual into

$$
\mu^m\sum_{j=0}^n a_j u^{n-j}z^j .
$$

Add a correction of this same form with coefficients $p_j$ to the polynomial under construction. Its contribution at the current weight comes from $L_0$ alone. Choose the coefficients to leave only a multiple of $H^{n/2}$ in even degree and zero in odd degree. The equations are

$$
(j+1)p_{j+1}-(n-j+1)p_{j-1}+a_j=b C_j,\qquad
p_{-1}=p_{n+1}=0,
$$

where $C_j=\binom{n/2}{j/2}$ when both $n,j$ are even and $C_j=0$ otherwise. For even $n$ set $p_0=0$ and solve for $b$. For odd $n$ set $b=0$ and solve for $p_0$. Forward substitution expresses $p_{n+1}$ as an affine function of the unknown. Evaluating at zero and one determines its root. The checker implements these steps in `eliminate`.

For each full remainder $R=\sum c_{ijm}u^iz^j\mu^m$ in the next table, every nonzero coefficient has $n=i+j\ge d_0$ and $n+2m\ge k_0$. Choose $M_{ij}$ by rounding $\sqrt{i^i j^j/n^n}$ up to the next millionth, with $0^0=1$. Maximizing on the unit circle gives $|u^iz^j|\le M_{ij}r^n$. Writing $\epsilon=\sqrt\mu\le1/32$ yields

$$
\frac{|R|}{r^{d_0}\epsilon^{k_0-d_0}}
\le \sum |c_{ijm}| M_{ij}\rho^{n-d_0}
             (1/32)^{n+2m-k_0}.
$$

The strict upper bounds below on this sum are checked by `check` using fractions and integer square roots. They give exactly the five estimates above.

| $R$ | $d_0$ | $k_0$ | At $p$ | At $q$ |
|---|---:|---:|---:|---:|
| $E-H$ | 2 | 2 | $8/25$ | $8/25$ |
| $uE_u+zE_z-2H$ | 2 | 2 | $1$ | $1$ |
| $uW-zU-H$ | 2 | 2 | $1/5$ | $1/5$ |
| $LE+TE-7E^2/8$ | 2 | 4 | $1/8$ | $1/16$ |
| $D+L\phi+T-7H/4$ | 0 | 2 | $1/32$ | $1/64$ |
