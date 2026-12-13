# Uniqueness of the Wilhelm–Heinrich cycle near onset and at high gain

**Partial result for [the project question](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle).** Assume all rates are positive. Set

$$
k=\kappa_1-\kappa_4,\quad S=\kappa_3+\kappa_5,\quad
\delta=\frac{k}{S}-1,\quad p=\frac{\kappa_3\kappa_5}{S^2},\quad
\lambda=\frac{k}{\max(\kappa_3,\kappa_5)}.
$$

The claimed interval $[1,1]$ counts nonconstant positive periodic orbits up to time translation **only in the union** of the following regions. In fact, the unique cycle in each case is hyperbolic and attracting.

| Part | Condition | Main argument |
|---|---|---|
| A | $0<\delta\le p/(5+32p)$ | Fourier bounds on the variational equation and a quartic identity |
| B | $0<p\le 1/1600$, $0<\delta\le 1/10000$ | Period, energy and fourth-moment estimates uniform as one filter slows down |
| C | $\lambda\ge100$ | A large pulse and a bound on the transverse multipliers over the rest of the period |

In particular, **every positive filter-rate ratio** is covered for $0<\delta\le10^{-4}$. Indeed $p/(5+32p)$ increases with $p$ and at $p=1/1600$ equals $1/8032>10^{-4}$. Thus the combined near-onset condition can also be written as $0<\delta\le\max\{10^{-4},p/(5+32p)\}$. At equal rates Part A gives $\delta\le1/52$. Part C holds at arbitrarily unequal rates. These estimates leave a gap. For example, equal rates with $k/S=2$ satisfy none of the conditions. We make no claim of a full solution.

### Rational boxes and replay

In coordinates $(u_3,u_5)=(\kappa_3/k,\kappa_5/k)$, write $t=u_3+u_5$. Then $\delta=1/t-1$, $p=u_3u_5/t^2$, $\lambda=1/\max(u_3,u_5)$. The following closed rational boxes illustrate the three results. The script checks their inclusion by endpoint bounds.

* A contains $[0.491,0.493]^2$.
* B contains $[0.00000025,0.0000005]\times[0.999996,0.999997]$.
* C contains $[0.005,0.01]^2$.

Run **python3 -I run.py** with Python 3.12. All numerical comparisons use integers or exact fractions. The script checks polynomial identities in Parts A and B, inequalities on whole parameter intervals, and the examples above. The analytic arguments below and [Smith's global convergence theorem](https://arxiv.org/pdf/1109.5204) are essential to the claim. This uses the verification contract's equivalent-argument option. We prove strict transverse stability of every possible cycle and use the connectedness of the complement of the equilibrium's stable manifold. No numerical search for individual cycles is needed. The analytic proof requires human review and has not been formalized in Lean.

### Related contributions

Part A extends [rahmanyoonus's desk candidate 4757](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1), independently checked by lucasfreund2-cmd in desk note 4955. Their width $p/100$ is multiplied by $100/(5+32p)$ in A, a factor of at least $100/13$. Part B keeps an explicit positive width even as $p$ tends to zero. Parts B and C build on ideas in sections 11 and 10 of the [large-gain manuscript](https://github.com/ipitchford/wilhelm-heinrich-large-gain), respectively. Part C lowers its sufficient threshold from $1000/\mu$ to $100$, with $\mu=\min(\kappa_3,\kappa_5)/\max(\kappa_3,\kappa_5)$. We give the arguments in full. Other relevant work includes RossRichardson's rate exchange (desk 1050 and 1202), [PR 126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126), [PR 209](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/209), [PR 210](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/210), [PR 355](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/355) and [PR 378](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/378).

Each part can be read independently. Variables, derivative conventions and local equation numbers are reset between parts.

## A. A wider region along the Hopf line

Write $S=\kappa_3+\kappa_5$, $b=\kappa_3/S$, $c=\kappa_5/S$, $m=(\kappa_1-\kappa_4)/S=1+\delta$ and $p=bc=\omega^2$. This part covers

$$
0<\varepsilon=\delta/p\le 1/(5+32p),\qquad 0<p\le1/4.
$$

We develop the argument of [rahmanyoonus-1, desk 4757](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1), which covers $\varepsilon\le 1/100$. We retain its positive system on minors, initial amplitude test and complex projection. The main changes are a Fourier estimate of the amplitude using the equation on minors, an averaged winding estimate, and an exact quartic identity with a centered energy error. The calculation targets an arbitrary cycle failing strict transverse stability.

### A1. Coordinates and the global argument

Use time $\tau=S t_{\rm original}$ with primes in this time. Multiply original concentrations $x,y,z$ respectively by $\kappa_4\kappa_2/(\kappa_3S),\ \kappa_2/S,\ \kappa_5\kappa_2/(\kappa_3S)$ to obtain

$$
X'=X(m-Y),\quad Y'=b(Z-Y),\quad Z'=c(X-Z).
$$

Take $b\le c$ without loss. The scalar filter equation $Y''+Y'+pY=pX$ permits exchanging $b,c$ by replacing $Z$ with $Y+Y'/c$. This solves a stable filter with input $X>0$ and rate $b$, so is positive at its minimum. The inverse uses $Y+Y'/b$.

By [H. L. Smith, Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204), with parameters $m,b,c$, each positive initial point outside the equilibrium's one-dimensional stable manifold converges to a nonconstant periodic orbit. The complement in the open orthant is nonempty and path connected. For each endpoint in the complement, the segments starting there that hit the manifold end in a null set. Indeed those ends lie on rays through the manifold, covered by countably many Lipschitz images of rectangles using compact smooth arcs and bounded radial parameters. Join two endpoints through a point outside both null sets, using convexity. If all cycles have transverse multipliers strictly inside the unit circle, their basins are open by local Poincaré stability and continuity of the flow. Disjoint open basins covering that complement imply uniqueness.

Use the least period $T$, period averages $\langle\cdot\rangle$ and RMS norms $\|\cdot\|$. From here $x=X-m$, $v=m-Y$ and $z_0=Z-m$ all have mean zero by the equations for $\log X,Y,Z$. Write $A=\langle v^2\rangle>0$, $H=1+4p$ and

$$
R=v''+pv=-v'-px,\qquad R'+R=-p(X-1)v.
$$

Pair the first identity with $v$, using $\langle Xv\rangle=0$, to get $\|v'\|^2=pA$ and $\langle Rv\rangle=0$. By parts $\langle Rv'\rangle=0$. Substituting $R=-v'-px$ into this orthogonality and integrating by parts gives $\langle Xv^2\rangle=A$, whence $\langle Rv^2\rangle=p\delta A$.

Let dots denote differentiation in $s=\omega\tau$, with period $\Theta=\omega T$. Define

$$
a=\sqrt{A/p},\quad L=\sqrt{A/\delta}=a/\sqrt{\varepsilon},\quad
U=v/\sqrt A,\quad V=\dot U,\quad g=\dot V+U=R/(p\sqrt A),\quad f=\|g\|.
$$

Then $\|U\|=\|V\|=1$, $g$ is orthogonal to both, and

$$
x=-a(V+\omega g),\quad
\|x\|=a\sqrt{1+pf^2},\quad
g+\omega\dot g=aU(V+\omega g)-\delta U,\quad
\langle U^2g\rangle=\delta/(\omega a).
\tag{A1}
$$

### A2. Bounds from failure of strict stability

Suppose some cycle has a transverse multiplier of modulus at least one. In $(\log X,Y,Z)$ the variational matrix has rows $(0,-1,0),(0,-b,b),(cX,0,-c)$. The minors of two variational columns in rows $12,13,23$, negating the last one, solve

$$
w_1'=-bw_1+bw_2,\qquad w_2'=-cw_2+w_3,\qquad w_3'=cXw_1-w_3.
$$

Variation of constants along the positive links gives a strictly positive period matrix. Its eigenvalues are the pairwise products of the original multipliers by triangularization and the exterior square. Since the tangent multiplier is one, the Perron eigenvalue $\rho$ is at least one. A positive solution from the Perron vector satisfies $w(\tau+T)=\rho w(\tau)$. Eliminate $w_2,w_3$ to get $(\partial_\tau+1)(\partial_\tau+c)(\partial_\tau+b)w_1=pXw_1$. Thus $r=w_1'/w_1>-b$ is periodic, with $\langle r\rangle\ge0$ and

$$
r''+2r'+(1+p)r+\tfrac32(r^2)' +(2+r)r^2=p(X-1).
\tag{A2}
$$

Use $K\le2+r$, starting at $2-2p\ge3/2$ since $b=p/c\le 2p$. The average gives $K\|r\|^2\le\langle(2+r)r^2\rangle\le p\delta$. In particular $\|r\|\le p\sqrt{\varepsilon/K}$.

Write $h$ for the convolution of the two probability densities $b e^{-b t}, c e^{-ct}$ on $t\ge0$, so the periodic filter gives $Y=h*X$ and
$F_0(s)=\int_0^\infty e^{-st}h(t)\,dt=p/(p+s+s^2)$.
Set $q=F_0(m)$. Since $X'/X\le m$ we have $Y\ge qX$, hence $(1/X)'\ge-m/X+q$. Integrating from $\tau-t$ to $\tau$ gives

$$
X(\tau-t)\ge\frac{X(\tau)e^{-mt}}{1-z(1-e^{-mt})},
\qquad z=q X(\tau)/m\le1.
$$

The last bound follows from $Y=m$ at the maximum of $X$. At that maximum, average this inequality using $h(t)\,dt$, applying Jensen's inequality to the reciprocal denominator under the probability density $e^{-mt}h(t)/q$. We obtain

$$
m\ge\frac{q X_{\max}}{1-z(1-F_0(2m)/q)},\qquad
X_{\max}\le M=\frac{m}{q(2-F_0(2m)/q)} .
$$

The same upper bound applies to $Y,Z$ by the filter equations. In particular

$$
p f^2\le J^2:=p\|(X-1)U\|^2
=\frac{\|R'\|^2+\|R\|^2}{pA}
\le p(M-1),
$$

using $\langle XU^2\rangle=1$. Both $v'=b(Y-Z)$ and $v''=bZ-b^2Y-pX$ have absolute value at most $bM$. Test (A2) against $v'$. The right side averages to $-pA$. The linear terms give $\langle rF\rangle$ with $F=v'+2pv+R'-2R$. Expanding using orthogonality and $\langle v'R'\rangle=-\|R\|^2$ gives $\|F\|^2=pHA+2\|R\|^2+\|R'\|^2$. The nonlinear terms after parts have absolute mean contribution at most $p\delta bM(1+3/(2K))\le p\delta B$, where $B=2pM/(1-2p)$ since $c\ge1-2p$. Cauchy–Schwarz gives

$$
L^2\le\ell L+B,\qquad
\ell=\sqrt{(H+2J^2)/K},\qquad L\le(\ell+\sqrt{\ell^2+4B})/2 .
\tag{A3}
$$

For later improvements of $K$, test (A2) against $r'$. This gives $\langle(2+3r)(r')^2\rangle=p\langle xr'\rangle$, hence $\|\dot r\|\le d:=\omega\|x\|/(3K-4)$. For a mean-zero periodic function of period $\Theta$ the sup norm is at most $C=\Theta/\sqrt{12}$ times the RMS norm of its derivative. This follows by integrating the derivative against the centered sawtooth $s/\Theta-1/2$ on a period starting at any given point. Also the square of such a function has total variation at least twice its maximum, since it vanishes somewhere. Apply both facts to $r-\langle r\rangle$ using Cauchy–Schwarz and $\langle r\rangle\ge0$ to improve the lower bound by

$$
K_{\rm new}=\max\left(K,2-\min\{Cd,\sqrt{\Theta p\sqrt{\varepsilon/K}\,d}\}\right).
\tag{A4}
$$

### A3. Fourier amplitude bound

Let $\nu=(2\pi/\Theta)^2$, and let $e_n$ be the squared RMS norm of the real $n$th harmonic of $U$, with $\lambda_n=n^2\nu$ for $n\ge1$. Parseval gives $\sum e_n=\sum\lambda_ne_n=1$, so $\nu\le1$ and $f^2=\sum(\lambda_n-1)^2e_n$. The squared modulus of the linear symbol in (A2) at $\tau$-frequency $\omega\sqrt{\lambda}$ is

$$
D(\lambda)=1+2p(1+\lambda)+p^2(1-\lambda)^2.
$$

The combined nonlinear terms at harmonic $n$ have RMS norm at most

$$
\sqrt2\,p\delta\sqrt{1+9p\lambda_n/(4K^2)}
\le\sqrt{2D(\lambda_n)/(1+2p)}\,p\delta .
$$

Indeed the complex coefficient is the average of $r^2(2+r+\tfrac32 i\omega\sqrt{\lambda_n})$ times a unit phase. Use $2+r\ge K$ and the averaged bound, then convert the complex coefficient to real harmonic RMS. The second bound uses $D(\lambda)-(1+2p)(1+p\lambda)=p(1-2p)\lambda+p^2(1-\lambda)^2\ge0$. By (A1) the squared harmonic RMS of $x$ is $a^2(\lambda_n+p(1-\lambda_n)^2)e_n$. Divide each harmonic equation by the modulus of the linear symbol, take the Euclidean norm over $1\le n\le N$ and use the triangle inequality and the bound on $\|r\|$. Dividing by $p\sqrt{\varepsilon}$ gives

$$
L\sqrt{\sum_{n=1}^N M_*(\lambda_n)e_n}
\le 1/\sqrt K + p\sqrt{2\varepsilon N/(1+2p)},\qquad
M_*(\lambda)=\frac{\lambda+p(1-\lambda)^2}{D(\lambda)}.
$$

This quotient is increasing for $\lambda\ge0$, since the derivative numerator is $1-5p^2+2p(1+2p)\lambda+p^2\lambda^2>0$. Bound the first moment below by assigning $\nu$ to the first $N$ modes and $(N+1)^2\nu$ to the rest. Therefore for any $0<\eta\le\nu$ with $(N+1)^2\eta>1$,

$$
L\le (1/\sqrt K + p\sqrt{2\varepsilon N/(1+2p)})
\sqrt{\frac{\eta N(N+2)}{M_*(\eta)((N+1)^2\eta-1)}}.
\tag{A5}
$$

**All frequencies.** Write $z=1+p(\lambda-1)$. By division

$$
M_*(\lambda)=\frac1H+\frac{1+2p}{H^2}(\lambda-1)
-\frac{p(\lambda-1)^2}{H^2}
\frac{(1+2p)z-p(5+12p)}{z^2+4p}.
$$

Completing a square gives $p[(1+2p)z-p(5+12p)]\le (1+2p)^2 z^2/(4(5+12p))$. Averaging over $e_n$ therefore yields

$$
\sum_{n\ge1} M_*(\lambda_n)e_n\ge
\Gamma=\frac1H-\frac{(1+2p)^2}{4(5+12p)H^2} f^2 .
$$

For $u^2=p\lambda$ one has $(4+p)D(\lambda)-4(1+u^2)^2=p(u^2-3-p)^2\ge0$. Since $K\ge3/2$, the squared norm of the nonlinear terms after division by the linear symbol is bounded by

$$
2p^2\delta^2(1+p/4)\sum_{n\ge1}\frac1{1+n^2 p\nu}
\le 2p^2\delta^2(1+p/4)\frac{\pi}{2\omega\sqrt\nu}
$$

using the integral on the positive half line. The same triangle inequality as (A5) gives, whenever $\Gamma>0$ and $\eta>0$,

$$
L\le\frac{1/\sqrt K+\sqrt{(1+p/4)\pi\varepsilon\omega^3/\sqrt\eta}}{\sqrt\Gamma}.
$$

**First frequency alone.** Let $r_1$ be the first harmonic of $r$, $z=r-r_1$, and $R_0=p\sqrt{\varepsilon/K}$. Write $R_*$ for the upper bound on $\|r-\langle r\rangle\|_\infty$ from (A4), the minimum inside its formula. Then $\|r\|\le R_0$ and $\|r\|_\infty\le R_*+p\delta$ by (A2). Since $r_1^2$ has no first harmonic and $r^2-r_1^2=(2r_1+z)z$, the RMS norm of the first harmonic of $r^2$ is at most $\sqrt2\|2r_1+z\|\|z\|\le\sqrt8 R_0\|z\|$. For $r^3$ the corresponding bound is $\sqrt2 (R_*+p\delta)R_0^2$ by the mean absolute value.

For $\eta>1/4$ put $D_*=1+2p(1+\eta)\le D(\nu)$ and $\xi^2=4+9p/4$, which bounds the squared symbol of $2+\tfrac32\partial_\tau$ on the first harmonic. After division by the linear symbol modulus, bound the sum $\|r_1\|+\sqrt8 R_0\xi\|z\|/\sqrt{D_*}$ by $R_0\sqrt{1+8R_0^2\xi^2/D_*}$ using orthogonality. Include the cubic bound, divide by $p\sqrt{\varepsilon}$ and use $e_1\ge(4\eta-1)/(3\eta)$ as in (A5). This gives

$$
L\le\left(\sqrt{\frac1K+\frac{8\varepsilon p^2\xi^2}{D_* K^2}}
+\frac{(R_*+p\delta)p}{K}\sqrt{\frac{2\varepsilon}{D_*}}\right)
\sqrt{\frac{3\eta}{M_*(\eta)(4\eta-1)}}.
$$

### A4. Winding and spectral feedback

Use the projection $W=\alpha+i\beta=x+v+i\omega(z_0/c-v/b)$. Differences $(\Delta X,-\Delta Z,\Delta Y)$ between two distinct phases or between cycle and equilibrium cannot have one weak sign. In reverse time their derivatives are

$$
(Y_1-m)\Delta X+X_2\Delta Y,\qquad c(\Delta X-\Delta Z),\qquad b(\Delta Y-\Delta Z).
$$

The positive couplings preserve nonnegativity and propagate strict positivity from any nonzero nonnegative triple, contradicting zero means and periodicity. Negation excludes the other sign. The kernel of the projection has $\Delta X=-\Delta v,\ \Delta Z=(c/b)\Delta v$, so the projected curve is a Jordan curve avoiding zero.

Write $h=v\beta/|W|^2$. If $xv\ge0$, then $|\alpha|\ge |v|$ and $|h|\le1/2$. Otherwise $z_0v\le0$ by the sign restriction, so $\beta$ has the opposite sign to $v$ and $|\beta|\ge\omega|v|/b\ge|v|$. Thus $-1\le h\le1/2$. Direct substitution gives

$$
W'=i\omega W+(\delta+x)v,\qquad
(1+p)x=\alpha+\omega\beta-R .
$$

For a continuous argument $\phi$ we have $\phi'=\omega-(\delta+x)h$. In the average of $(\alpha+\omega\beta)h=v(\cos\phi+\omega\sin\phi)\sin\phi$, subtract $\omega/2$ from the factor multiplying $v$ by its zero mean. The centered factor has absolute value at most $\sqrt{1+p}/2$. In the average of $Rh$ use $\langle R\rangle=0$ and $|h+1/4|\le3/4$. The winding number is at most one, so $\langle\phi'\rangle\le2\pi/T$. This proves

$$
\sqrt{\nu}\ \ge\
1-\frac{\omega\varepsilon}{2}
-a\left(\frac{1}{2\sqrt{1+p}}+\frac{3pf}{4(1+p)}\right).
\tag{A6}
$$

Since $(\lambda_n-\nu)(\lambda_n-4\nu)\ge0$, summation gives $f^2\ge(1-\nu)(4\nu-1)$. For a lower bound $\eta>1/4$ on $\nu$, improve it to at least $1-f^2/(4\eta-1)$. The first harmonic contributes at most $(1-\nu)^2$ to $f^2$, hence at most the fraction $\chi=\min(1,(1-\eta)/(4\eta-1))$ when $\eta>1/4$. For $\nu=1$ its contribution is zero, and for $\eta\le1/4$ use $\chi=1$. Thus with $D_0=1+p\eta(4-3\chi)$,

$$
D_0 f^2\le\|g+\omega\dot g\|^2
\le a^2\|U(V+\omega g)\|^2\le a^2 C^2(1+pf^2).
\tag{A7}
$$

Here the second inequality follows because the left side of the equation in (A1) for $g$ is orthogonal to $U$, and the last uses the sawtooth bound on $U$.

### A5. Energy and two polynomial identities

Set $E_0=U^2+V^2$. Its mean is 2 and $\dot E_0=2Vg$. Total variation bounds twice its range from above, so the range is at most $\Theta f$. Write $\sigma=\|E_0-2\|$. We have

$$
E_0\le Q=2+\Theta f,\quad \sigma\le S_0=\Theta f/2,\qquad
\langle E_0^2\rangle\le H_2=\min(4+S_0^2,2Q),
$$

using the midpoint of the range as a trial constant in the variance. For $\eta>1/4$ one may decrease $Q$ using

$$
\sqrt{E_0}\le\sqrt2+\frac{8\sqrt{\eta/3}}{4\eta-1}f.
$$

Indeed the vector $(U,V)$ has first harmonic of pointwise length at most $\sqrt2$ since $\nu\le1$. Each higher harmonic has length at most $\sqrt{2\lambda_n}\sqrt{e_n}$, with $\sqrt{\lambda_n}/(\lambda_n-1)\le4\sqrt{\nu}/(n(4\nu-1))$. Sum by Cauchy–Schwarz using $\sum_{n\ge2}1/n^2=\pi^2/6-1<2/3$ and monotonicity in $\nu$.

For $B_1=3UV^2-U^3,\ B_2=3VU^2-V^3$ one has $B_1^2+B_2^2=E_0^3$ and

$$
8U^2(V+\omega g)^2
=E_0^2+(B_1+4\omega B_2)g+8pU^2g^2
+\frac{d}{ds}(U^3 V-UV^3+\omega E_0^2).
$$

Average, apply Cauchy–Schwarz and (A7), and use $\langle E_0^3\rangle\le QH_2$. This yields

$$
\|U(V+\omega g)\|^2\le W_0=
\frac{H_2+\sqrt{1+16p}\,f\sqrt{QH_2}}{8}+pQf^2,
\qquad f\le aG,\quad G=\sqrt{W_0/D_0}.
\tag{A8}
$$

For the final identity use $u=aU,\ y=aV,\ z=ag$, $E=u^2+y^2$ and $k=3/4+2p$. Then $\dot u=y,\ \dot y=z-u,\ \omega\dot z=uy-z+\omega uz-\delta u$. Put

$$
\begin{aligned}
P={}&-[(1+2p)u^2+2\omega uy+2py^2]z
+\frac{1+2p}{4\omega}u^4-\frac{\omega}{2}y^4
+\frac{u^3y-uy^3}{4}\\
&+\frac{\omega E^2}{2}+\frac{\delta u^2y}{3\omega}-\frac{2\delta u^3}{3}.
\end{aligned}
$$

Direct differentiation gives

$$
\left(H+\frac{\delta}{3}\right)\frac{zu^2}{\omega}
=\frac{E^2}{4}+kEuz+2\omega z^2(u+2\omega y)
-\left(\frac23+2p\right)\frac{\delta}{\omega}uE+\dot P .
\tag{A9}
$$

The program expands both polynomial identities over the integers, multiplying (A9) by $12\omega^2$. The first identity is homogeneous in $(U,V,g)$ and may equally be checked with $(u,y,z)$.

By (A1), $\langle zu^2\rangle=\delta a^2/\omega$. Center $E$ by $2a^2$ when it multiplies $uz$ or $u$, both of mean zero. Bound $\sigma^2/4+k\sigma\|Ug\|$ by

$$
D_1=\min\left(\frac{S_0^2}4+kS_0\sqrt Q f,\
\frac{1+\sqrt{1+4\eta k^2}}{2\eta}Qf^2\right).
$$

The second bound uses the periodic Wirtinger inequality $\sigma\le 2\|Vg\|/\sqrt{\eta}$, the largest eigenvalue of the quadratic form $a_1^2/\eta+2k a_1a_2/\sqrt{\eta}$ and $\|Vg\|^2+\|Ug\|^2\le Qf^2$. For the term with $z^2$ use $|u+2\omega y|\le a\sqrt{HQ}$ and $f^2\le afG$. Averaging (A9), discarding $\delta/3$ on the left and dividing by $\varepsilon a^2 H$ now forces

$$
1\le q=\frac{L^2(1+D_1+2\omega\sqrt{HQ}\,fG)
+(2/3+2p)\omega\sqrt{\varepsilon}\,S_0 L}{H}.
\tag{A10}
$$

### A6. Uniform exclusion

The function **strip** uses closed slabs $[l,w]$ of $\omega$, including the limit $l=0$ but always assuming $\omega>0$. In the code $t=l^2$, $p=w^2$ are the lower and upper endpoints of the actual $bc$. We use $\varepsilon\le1/(5+32t)$ throughout a slab. Initialize with (A3) and $\omega f\le J$. Use $F_0(2m)/F_0(m)\le(p+m(m+1))/(t+6)$ with upper arguments in the numerator. In 44 passes take the best of (A5) for $N=1,2,4,8,16,32$ and both further frequency estimates where applicable, then use (A6), the first two spectral moments, (A4), (A7) and (A8). Every update is a one-sided deduction from bounds already proved. There is no assumption of fixed-point convergence.

The code variable **nu** is the lower bound $\eta$. Square the speed bound only if positive. Use $\Theta\le(44/7)/\sqrt{\eta}$, the lower endpoint for $p$ in $D_0$, and a lower numerator and upper denominator in $M_*(\eta)$. In (A10) use $1+4t$ in the denominator. For the all-frequency bound use upper factors in the subtracted term of $\Gamma$, $1/H$ rounded down by using the upper $H$, and $\pi<22/7$. In the first-frequency bound take $R_*$ from the preceding pass. All computed bounds are rational, with square roots rounded up by integer square root at scale $10^{12}$, **up** rounding up at that scale and its negated counterpart rounding down. Over 128 slabs the largest computed upper bound on $q$ is $0.944406456211<1$. This contradicts (A10), completing Part A.

## B. A uniform uniqueness region at extreme rate ratios

Write $S=\kappa_3+\kappa_5$, $b=\kappa_3/S$, $c=\kappa_5/S$, $p=bc=\omega^2$ and $m=(\kappa_1-\kappa_4)/S=1+\delta$. All rates are positive.

**Theorem.** Exactly one positive nonconstant periodic orbit, counted up to time translation, exists when

$$
0<\omega\le 1/40,\qquad 0<\delta\le 1/10000.
$$

The width in $\delta$ is independent of the smaller rate. In particular this treats the entire interval $0<\delta/p\le E$ for *any* fixed finite $E>0$ as soon as $p$ is sufficiently small, without restricting the orbit to a prescribed energy ball. It also covers unbounded values of $\delta/p$. The theorem is a partial result on the full parameter domain.

**Provenance.** The argument uses the positive compound and projection ideas of [rahmanyoonus, desk 4757](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1). The rate swap was noted by RossRichardson (desk 1050). The [large-gain manuscript, section 11](https://github.com/ipitchford/wilhelm-heinrich-large-gain) motivates the small-rate-ratio problem and the kinetic kurtosis inequality. Here we bound the period using individual excursions, control the energy on an arbitrary putative nonattracting orbit, and transfer the concavity estimate directly to that orbit. We rederive the estimates used below.

### B1. Reduction to one putative nonattracting cycle

Use time $t=S t_{\rm original}$ and divide the three original concentrations by $\kappa_3 S/(\kappa_4\kappa_2), S/\kappa_2,\kappa_3 S/(\kappa_5\kappa_2)$ respectively. In this section dots indicate derivatives in $t$. Then

$$
\dot X=X(m-Y),\quad \dot Y=b(Z-Y),\quad \dot Z=c(X-Z).
$$

Take $b\le c$, so $b=p/c\le 2p$. Indeed $\ddot Y+\dot Y+pY=pX$ and replacing $Z$ by $Y+\dot Y/c$ swaps the rates. The replacement solves the stable filter equation with rate $b$ and input $X$, hence is positive at its minimum on a cycle. The inverse uses the original filter rate.

By [H. L. Smith, Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204), every positive solution outside the one-dimensional stable manifold of $(m,m,m)$ converges to a nonconstant cycle. This complement is path connected. From a point outside the manifold the union of rays through its points is null for three-dimensional volume, by covering the manifold with countably many compact smooth arcs and using bounded ray parameter intervals. Connect any two points by two segments via an intermediate positive point outside the two null sets. Thus if all cycles have strictly contracting transverse multipliers, their disjoint open basins cover a nonempty connected set and there is exactly one cycle.

Suppose instead that an arbitrary cycle has a transverse multiplier of modulus at least one. Write $T$ for its least period, $v=m-Y$, $x=X-m$, $z=Z-m$, and $A=\langle v^2\rangle$. Use period means $\langle\cdot\rangle$ and RMS norms $\|\cdot\|$. All three deviations have mean zero by integrating the logarithmic derivative of $X$ and using the filters. We have $A>0$,

$$
R=\ddot v+pv=-\dot v-px,\qquad \dot R+R=-p(X-1)v.
$$

Pairing the first identity with $v$ gives $\|\dot v\|^2=pA$ since $\langle Xv\rangle=0$. Pairing the second with $v$ gives $\langle Xv^2\rangle=A$ since $R$ is orthogonal to $v$ and $\dot v$. With $M=\max X$ and $J^2=p\|(X-1)v\|^2/A$,

$$
J^2\le p(M-1),\quad \|\dot R\|^2+\|R\|^2=pJ^2 A,\quad
\|x\|^2\le (1+J^2)A/p.
$$

The variational matrix in $(\log X,Y,Z)$ has rows $(0,-1,0),(0,-b,b),(cX,0,-c)$. Its second compound acts on the minors in rows $12,13,23$ with the last sign reversed by

$$
\dot w_1=-bw_1+bw_2,\quad \dot w_2=-cw_2+w_3,\quad \dot w_3=cXw_1-w_3.
$$

The time-$T$ map is strictly positive by propagation along this directed loop. Its eigenvalues are the pairwise products of the variational multipliers, as seen by triangularizing and taking exterior squares. One original multiplier is one, so the compound Perron multiplier is at least one. From the positive Perron solution, $r=\dot w_1/w_1$ is periodic with $\langle r\rangle\ge0$ and $r>-b$. Put $K=2-b$. Eliminating the remaining two variables and dividing by $w_1$ gives

$$
\ddot r+2\dot r+(1+p)r+\tfrac32\tfrac{d}{dt}(r^2)+(2+r)r^2=p(X-1).
$$

Averaging yields $K\|r\|^2\le\langle(2+r)r^2\rangle\le p\delta$. Testing against $\dot v$ gives right side $-pA$ by parts. The linear terms on the left average to $\langle r F\rangle$ with $F=\dot v+2pv+\dot R-2R$. Expanding, using $\langle\dot v\dot R\rangle=-\|R\|^2$, gives $\|F\|^2=p(1+4p)A+2\|R\|^2+\|\dot R\|^2$. The nonlinear terms have mean bounded in absolute value by $p\delta B$, with $B=2bM$. Indeed $Y,Z\le M$ by the filter equations, so $|\dot v|,|\ddot v|\le bM$ using $\ddot v=bZ-b^2Y-pX$, and $1+3/(2K)\le2$. Cauchy–Schwarz gives

$$
L^2\le\sqrt{(1+4p+2J^2)/K}\,L+B,\qquad L=\sqrt{A/\delta}. \tag{1}
$$

For initialization $pM\le m(p+m(m+1))<2.01$. At a minimum of $Z/X$ use $\dot X/X\le m$ to get $Z/X\ge c/(c+m)$, and similarly $Y/X\ge p/((b+m)(c+m))$. Evaluate at a maximum of $X$ where $Y=m$. Thus $J^2<2.01$, $B\le4pM<8.04$ and (1) gives $L<4$.

### B2. A period estimate that does not require small normalized amplitude

From here on primes denote differentiation in $s=\omega t$. Write

$$
\Omega=\omega T,\quad q=v/\omega,\quad a=\|q\|=\|q'\|,\quad
h=q+\omega q',\quad H=\|h\|_\infty,\quad u=\omega H.
$$

Then $X'=Xq$, $h'=-x-\omega q$, $\|h\|^2=(1+p)a^2$ and $\|q\|_\infty\le H$ by evaluating at extrema. We claim

$$
\Omega\le12+8H. \tag{2}
$$

For the difference between the cycle and the equilibrium, or between distinct time translates of the cycle, the three numbers $(\Delta X,-\Delta Z,\Delta Y)$ cannot all be weakly positive or all weakly negative. In backward time the difference system has nonnegative off-diagonal entries with strictly positive coupling around the loop. A nonzero weakly positive difference would become strictly positive and stay so by variation of constants. This contradicts periodicity and the zero means of the differences. The other sign follows by negation.

Thus $(X,q)$ traces a simple closed curve by least periodicity. At $q=0$ the signs of $x$ and $q'$ are strictly opposite, by the sign restriction and $q'=-z/c$ there. All intersections with the ray $x>0,q=0$ are transverse and have the same direction. A Jordan curve has winding number at most one in absolute value, hence at most one such crossing. The negative ray has the same property. Since $q$ has both signs, there is exactly one rising and one falling interval of $X$.

The set $x\ge m/2$ is a single excursion if nonempty. Integrating $h'=-x-\omega q$ between its endpoints of equal $X$ gives length at most $4H/m$ since the integral of $q$ is zero. The same holds on $x\le -m/2$.

For the middle region $|x|\le m/2$ put $l=x+\omega q$. We have $h=cq-(b/\omega)z$, so $qh\le0$ with $q\ne0$ implies $xq>0$ by the sign restriction. Therefore at any zero of $h$ in a fixed-sign interval of $q$, $h'=-l$ has sign opposite to $q$. There is at most one such zero there. On the portion with $qh<0$, set $y=-h/q$. Then $y'=l/q+y(1+y)/\omega\ge\omega+y(1+y)/\omega$. Hence this portion has length at most

$$
\int_0^1\frac{\omega\,dy}{\omega^2+y}+\int_1^\infty\frac{\omega\,dy}{y^2}
=\omega\log(1+1/\omega^2)+\omega < 1/4.
$$

For the last bound use $1+1/\omega^2\le2/\omega^2$ and monotonicity of $-\omega\log\omega$ on this range.

On $qh>0$, the argument $\phi$ of $l-ih$ lies in one open half-plane. Since $l'=h+(X-1)q$ and $h'=-l$,

$$
\phi'=1+(X-1)qh/(l^2+h^2)\ge1-2|q|.
$$

Indeed the $\delta$ term contributes nonnegatively. For $xq\ge0$ use $|x|\le|l|$. For $xq<0$ we have $zq<0$, so $|h|\ge c|q|$ and $|x|\le |l|+(\omega/c)|h|\le2\sqrt{l^2+h^2}$. The middle region intersects each fixed-sign interval of $q$ in a single interval, and $\int |q|$ on it is at most $\log3$. Thus the total length in the middle is at most $2\pi+4\log3+2/4<12$. This proves (2).

Since $h'\le m+u$ and $h$ has mean zero, integrating $h^2h'$ from a zero to a positive maximum, or from a negative minimum to a zero, gives $H^3\le3\Omega(m+u)(1+p)a^2$. Consequently

$$
u^3\le3(12\omega+8u)(m+u)(1+p)\delta L^2. \tag{3}
$$

The ratio $u^3/((12\omega+8u)(m+u))$ is strictly increasing for positive $u$.

### B3. Energy and a near-concave profile

Write $\eta=\omega\Omega$ and $U(X)=X-m-m\log(X/m)$. The corrected energy

$$
G=\tfrac12h^2+U(X)+\omega xq+\tfrac12\omega^2 q^2
$$

has derivative $G'=\omega(X-1)q^2$. The drop over any subinterval of a period is at most $\omega\Omega a^2$, so its range is at most $\eta a^2$. Let $\xi=(\max G-\min G)/a^2\le\eta$. At a crossing $x=0$, $G\le(1+p)H^2/2$. At both extrema of $X$, $q=0$ and $U(X)\le G$. Thus at all points

$$
2U(X)\le C^2:=(1+p)H^2+2\xi a^2.
$$

Integration of $U'(X)=1-m/X$ gives $U(X)\ge x^2/(2\max(X,m))$. Therefore

$$
M\le 2m+C^2,\quad |x|\le C^2+\sqrt m C,
\quad m-\min X\le\sqrt m C,\quad
\delta\le \sqrt m C. \tag{4}
$$

The last inequality follows from $\langle X q^2\rangle=a^2$, so $\min X\le1$.

All terminating decimals denote rationals. Starting with the current bound on $L$, bound $u$ from (3) by substitution and monotonicity. By (2) and (4),

$$
pM\le 2mp+(1+p)u^2+2(12\omega+8u)\delta L^2.
$$

Then use $J^2\le pM$, $B\le4pM$, $K\ge2-2p$ in (1) to update $L$. The entries are upper bounds, computed from left to right.

| Initial $L$ | $u$ | $pM$ | Updated $L$ |
| ---: | ---: | ---: | ---: |
| 4 | 0.24 | 0.067 | 1.1 |
| 1.1 | 0.07 | 0.0064 | 0.75 |
| 0.75 | 0.05 | 0.0039 | 0.733 |

Thus

$$
u<0.05,\quad L<0.733,\quad \omega a=\sqrt{\delta}L\le0.00733. \tag{5}
$$

Set $R_0=H/a$. If $H\ge3$, the inequality preceding (3) gives $R_0^2\le3(12/3+8)(m+u)(1+p)<6.3^2$. Otherwise $H^2\le\Omega\|h\|\|h'\|$ by integrating the absolute derivative of $h^2$ around a period and using a zero. Use $\|h'\|\le a(\sqrt{1+J^2}+\omega)$, and $\Omega\le36$. In either case $R_0\le6.3$.

At an extremum of $h$ with $|h|=H$, $x=-\omega q$, so $G\ge (1-p)H^2/2$. At either the positive maximum or negative minimum of $q$, we have $h=q$ and $|x|\le 2.06u$. To verify the latter, solve the stable filter $q'+\omega q''=m-X-\omega q$ by averaging the right side over the past with density $e^{-t/\omega}/\omega$ in $s$-time. At $q'=0$ the average of $X$ is in $[m-u,m+u]$. Since $|(\log X)'|\le H$, that average lies between $X/(1+u)$ and $X/(1-u)$. This proves the bound. Thus $U(X)\le x^2/(2\min(X,m))\le 2.4u^2$ at the two extrema. Consequently $G\le q^2/2+5u^2$ there. Writing $Q_i$ for the maximum of $|q|$ on each of the two sign intervals, we get

$$
H^2\ge Q_i^2\ge(1-11p)H^2-2\xi a^2. \tag{6}
$$

On each closed sign interval form the function $q+\omega(q'+\log(X/m))$, subtract the linear interpolation of its endpoint values, then multiply by the sign of $q$ on the interior. Call the resulting nonnegative function $g$. Its second derivative is $-X|q|$, since $(q+\omega q')'=-x-\omega q$. Thus it is strictly concave on each interval, with zero endpoints.

Put $D=q''+q$. Then

$$
q'+\omega D=-x,\quad D+\omega D'=-(X-1)q=qq'+\omega qD-\delta q.
$$

In particular $\|D\|_\infty\le (C^2+2\sqrt m C)H$ by (4). The endpoints have $q=0$. Thus up to sign $g-\lvert q\rvert$ equals $\omega$ times $q^\prime+\log(X/m)$ minus its chord, with the same factor $\omega$ on both. Its absolute value is bounded by $\omega$ times the range of

$$
q'+\log(X/m)=-U(X)/m-\delta x/m-\omega D.
$$

If $C/a\le N$, then $\omega C\le 0.00733N$. We have $\bigl|g-\lvert q\rvert\bigr|\le e a$ for

$$
e=N\left[0.00733N/2+2\delta(0.00733N+\omega\sqrt m)
+2u(0.00733N+2\omega\sqrt m)\right]. \tag{7}
$$

The graph of $g$ dominates the tent joining its endpoints to its maximum on each interval. Thus $\|g\|\ge\min_i Q_i/\sqrt3-ea/\sqrt3$, whereas $\|g\|\le(1+e)a$. By (6),

$$
(1-11p)R_0^2\le (\sqrt3(1+e)+e)^2+2\xi .
$$

For a sharper bound on $\xi$, substitute $X-1=\delta-q'-\omega(q''+q)$ into $G'$ to get

$$
\left(G+\omega q^3/3+\omega^2 q'q^2\right)'
=\omega\delta q^2-\omega^2q^3+2\omega^2q(q')^2.
$$

Integrate between a maximum and a minimum of $G$. With $P=\max|q'|$, $Y_0=\omega^2P$ and $Q=\max|q|$ we obtain

$$
\xi\le\min\{\eta,\ \eta(\delta+3u)+(2u/3+2Y_0)R_0^2\}.
$$

Indeed $\omega Q\le u$ and $\|q\|=\|q'\|=a$. To estimate the boundary term, first take $N_0^2\ge(1+p)R_0^2+2\eta$ so $C/a\le N_0$. By the stable filter for $q'$ and (4) we have $P\le C^2+\sqrt m C+\omega H$, giving

$$
Y_0\le (0.00733 N_0)^2+0.00733\omega(\sqrt m N_0+\omega R_0).
$$

In each row of the table use $R_0\le R$, $u\le0.00733 R$ and $\eta\le12\omega+8u$. Bound $N_0,Y_0,\xi$ as above, take $N^2\ge(1+p)R^2+2\xi$, use (7), and then update $R$ by the tent estimate using $\sqrt3<1.733$. All entries are upper bounds.

| Initial $R$ | $N_0$ | $Y_0$ | $\xi$ | $N$ | $e$ | Updated $R$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6.3 | 6.41 | 0.0035 | 0.67 | 6.41 | 0.21 | 2.7 |
| 2.7 | 2.87 | 0.001 | 0.14 | 2.76 | 0.036 | 2 |
| 2 | 2.2 | 0.00068 | 0.064 | 2.04 | 0.020 | 1.85 |
| 1.85 | 2.06 | 0.00062 | 0.052 | 1.88 | 0.017 | 1.82 |
| 1.82 | 2.04 | 0.00062 | 0.05 | 1.85 | 0.016 | 1.82 |

In particular we can use $R=1.82$ and $u\le 0.00733 R<0.014$.

### B4. Fourth moment

On one sign interval normalize $g$ by its positive maximum $G_i$. Its distribution under uniform time has nondecreasing density on $(0,1)$, since each ascending inverse branch is convex and the descending inverse branch concave. There are no atoms, by strict concavity. The function $(1-y^2)(y^2-1/5)$ has zero integral on $[0,1]$ and a single sign change from negative to positive. Multiplying by the nondecreasing density therefore gives nonnegative integral (subtract its value at the sign change). Thus on that interval

$$
5\langle g^4\rangle_i\le6 G_i^2\langle g^2\rangle_i-G_i^4 .
$$

From (6), $|G_i-Q_i|\le ea$, so

$$
\max_i G_i^2-\min_i G_i^2\le a^2(11p R_0^2+2\xi+4eR_0+2e^2)<0.241a^2.
$$

Write $G_*^2=\min_i G_i^2$. Summing the inequalities with time weights gives

$$
5\langle g^4\rangle\le6(G_*^2+0.241a^2)\|g\|^2-G_*^4
\le9\|g\|^4+1.446a^2\|g\|^2.
$$

Taking fourth roots and using the triangle inequality for the normalized fourth-power norm yields

$$
\langle q^4\rangle/a^4
\le \left(\left[(9(1+e)^4+1.446(1+e)^2)/5\right]^{1/4}+e\right)^4 < 2.35 . \tag{8}
$$

### B5. Contradictory amplitude estimate

Let $\varepsilon=\delta/p$. From $q'+\omega D=-x$ and $\langle Xq^2\rangle=a^2$ we have $\langle D q^2\rangle=\omega\varepsilon a^2$. Multiply the second equation for $D$ in section B3 by $q^2$ and integrate by parts to get

$$
\varepsilon a^2=\langle(q^3+2qq')D\rangle-\omega\varepsilon\langle q^3\rangle.
$$

Substitute $D=qq'+\omega(qD-D')-\delta q$ first in the $2qq'$ term, use $3\langle q^2(q')^2\rangle=\langle q^4-q^3D\rangle$, then substitute again in the remaining $q^3D/3$ term. Integration by parts yields exactly

$$
\begin{aligned}
\varepsilon a^2={}&(2-\delta)\langle q^4\rangle/3-\omega\varepsilon\langle q^3\rangle\\
&+\omega\langle q^4D/3+3q^2q'D+2(q')^2D+2qq''D\rangle.
\end{aligned}
$$

Since $\langle Dq\rangle=0$, testing $D+\omega D'=qq'+\omega qD-\delta q$ against $D$ gives $(1-u)\|D\|^2\le Qa\|D\|$. Therefore $\|D\|\le d a^2$ for $d=R/(1-0.00733R)$. There is a further cancellation. Put $V=\langle q^2q'D\rangle=-\langle q(q')^3\rangle$ and $W=\langle(q')^2D\rangle=\langle(q')^2q\rangle$ by parts. Testing the same equation against $(q')^2$ gives

$$
m W=-V+\omega\langle q(q')^2D+2q'q''D\rangle.
$$

Thus $3V+2W=(3-2/m)V+(2\omega/m)\langle q(q')^2D+2q'q''D\rangle$. The program checks the last two integrations by parts as identities modulo total derivatives. After this substitution the following bounds apply to the second line of the amplitude identity after division by $a^4$. We use $Q\le Ra$ and the last row of the table.

* $|\langle q^4D\rangle|=|\langle q^5-4q^3(q')^2\rangle|\le Q(2.35a^4+4Q^2a^2)$ by (8). Its contribution is at most $\omega aR(2.35+4R^2)/3<0.070$.
* $|V|\le Q^2a\|D\|$. Its contribution is at most $(3-2/m)\omega aR^2d<0.045$.
* $|\langle q(q')^2D+2q'q''D\rangle|\le QPa\|D\|+2P\|D\|^2+2Qa\|D\|$ by $q''=D-q$. Its contribution is at most $2(Y_0 Rd+2Y_0d^2+2pRd)<0.022$.
* $\langle qq''D\rangle=\langle qD^2\rangle-\omega\varepsilon a^2\le Q\|D\|^2$. Its contribution is at most $2\omega aRd^2<0.091$.

Since $|\langle q^3\rangle|\le Qa^2$, by (8) we conclude

$$
\frac{1-0.014}{0.733^2}
\le (1-\omega Q)\frac{\varepsilon}{a^2}
\le\tfrac23(2.35)+0.070+0.045+0.022+0.091.
$$

The left side is larger than the right. Here $\varepsilon/a^2=1/L^2$ by definition. This contradiction excludes every nonattracting cycle, completing the proof.

## C. A single large-gain threshold at all positive filter rate ratios

### Claim and scope

For the [Wilhelm–Heinrich question](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle), let all five rate constants be positive. The interval $[1,1]$ counts nonconstant positive periodic orbits up to time translation in the region

$$
\lambda=\frac{\kappa_1-\kappa_4}{\max(\kappa_3,\kappa_5)}\ \ge\ 100 .
$$

There is exactly one such orbit throughout this region. Every cycle there is hyperbolic and attracting. The result is partial. For example, in the project's rescaled coordinates $u_i=\kappa_i/(\kappa_1-\kappa_4)$ for $i=3,5$, it includes the closed rational square $[1/200,1/100]^2$ and approaches either coordinate axis, with both rates strictly positive. We use the equivalent-argument option in the contract. The local return map at *every possible cycle* is strictly stable, which gives uniqueness by connectedness.

**Relation to earlier work.** Section 10 of the [unrefereed large-gain manuscript v3.1](https://github.com/ipitchford/wilhelm-heinrich-large-gain/blob/main/paper/sections/s10_largegain.tex) ([DOI](https://doi.org/10.5281/zenodo.23126164)) gives the sufficient condition $\lambda\ge 1000/\mu$ where $\mu=\min(\kappa_3,\kappa_5)/\max(\kappa_3,\kappa_5)$. We use its scaling, idea of a pulse estimate and two-norm comparison for the linear system. Our threshold removes the factor $1/\mu$ and lowers the constant from 1000 to 100. The main changes are a moment bound forcing a large slope, a depth estimate on the low part of the cycle, and a pulse estimate that allows nonzero mass outside a short crest. The details are proved below independently of the manuscript. Related project work includes [#126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126), [#378](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/378), and [rahmanyoonus's near-Hopf candidate](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1) on distinct parameter regions. We use the global convergence theorem of [H. L. Smith, Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204).

### C1. Coordinates, geometry and moment identities

Write $a=\max(\kappa_3,\kappa_5)$ and use time $t=a\,t_{\rm original}$. For original concentrations $(X,Y,Z)$ set

$$
x=\kappa_2\kappa_4\kappa_5 X/a^3,\qquad V=\kappa_2 Y/a,\qquad y=V'+\mu V,\qquad k=\mu\lambda.
$$

Indeed $(D+1)(D+\mu)V=x$ with $D=d/dt$, from the two original linear equations. Thus

$$
x'=(\lambda-V)x,\qquad y'=x-y,\qquad V'=y-\mu V.
$$

These coordinates are invertible and give $x,V,y>0$ on a positive periodic orbit (at a minimum of $y$, $y=x$). Fix any such nonconstant orbit with least period $T$. Set $p=(\log x)'=\lambda-V$, so $p<\lambda$, and $p'=k-\mu p-y$. The means of $p,x,y,V$ are $0,k,k,\lambda$ respectively.

There is just one crest and one trough of $x$ per period. Here are details for this geometric fact. The differences $(\Delta x,-\Delta y,\Delta V)$ between two distinct phases, or between the orbit and the equilibrium $(k,k,\lambda)$ in $(x,y,V)$, cannot be all nonnegative or all nonpositive at any time. In reversed time their derivatives are

$$
(V_1-\lambda)\Delta x+x_2\Delta V,\qquad
\Delta x-\Delta y,\qquad -\Delta y+\mu\Delta V .
$$

By variation of constants this system preserves the nonnegative cone and spreads strict positivity around its three positive links. A nonzero triple in that cone would contradict periodicity and zero means. Negation handles the other cone. This proves injectivity of the projection $(\log(x/k),p)$ on the phase circle. At $p=0$, $x=k$ is impossible and $y-k$ has the same strict sign as $x-k$. Thus $p'=k-y$ forces every crossing of the positive horizontal ray to be downward and every crossing of the negative ray upward. Both occur since $x$ has mean $k$ and is nonconstant. The winding number of a Jordan curve about a point off it is zero or $\pm1$. Counting transverse crossings gives exactly one of each. The projection is regular since $p=0$ implies $p'\ne 0$.

The equation $p''+(1+\mu)p'+\mu p=k-x$, multiplied in turn by $p,p',p^2$ and integrated over a period, gives

$$
\int(p')^2=\mu\int p^2,\qquad \int xp^2=(1+\mu)\int(p')^2,\qquad
(k-\mu(1+\mu))\int p^2=\mu\int p^3-2\int p(p')^2 .
$$

These follow by parts with $x'=xp$. Hence if $P=\max p/\lambda$ and $m=-\min p/\lambda$, then

$$
P+2m\ \ge\ 1-2/\lambda. \tag{1}
$$

### C2. Upper and lower bounds on depth

Take a level $r=\theta k$ with $0<\theta<1$. Define
$d=(\mu/\lambda)\log(r/x_{\min})$. If $d>0$, follow the ascent from the trough to $x=r$. This crossing exists since the maximum is at least $k$. Use scaled time $z=\mu t$ from the trough, and write $w=p/\lambda$, with $Z_*$ the scaled time of the crossing. Since $y(0)<k$ and $x\le r$, the filter gives
$y(t)\le r+(k-r)e^{-t}\le r+(k-r)e^{-z}$. Thus with $c=1-\theta$,

$$
w_z+w\ge c(1-e^{-z}),\qquad d=\int_0^{Z_*}w(z)\,dz .
$$

If $P\le A<c$, integrate backwards from $w(Z_*)\le A$ to obtain
$w(z)/c\le1+(A/c-1)e^{Z_*-z}+(Z_*-z)e^{-z}$. Hence

$$
d/c\le 2Z_*+(A/c-1)(e^{Z_*}-1)-1+e^{-Z_*}
\le F(A/c),\qquad F(v^2)=-2\log(1-v)-2v-v^2. \tag{2}
$$

Indeed the derivative of the middle expression in $Z_*$ is $e^{Z_*}(A/c-(1-e^{-Z_*})^2)$, giving the maximum at $-\log(1-\sqrt{A/c})$. The function $F$ increases on $(0,1)$.

For a lower bound, now measure $z=\mu t$ from a minimum of $p$. At that time $y=\mu V=k(1+m)$ since $p'=0$, and $x\le y$ since $p''=y-x\ge0$. Then $y(t)\ge y(0)e^{-t}$ yields

$$
V(t)\ge(1+m)\lambda e^{-z}\left(1+\int_0^z e^{v-v/\mu}\,dv\right).
$$

Integrate $p=\lambda-V$ up to any such time and use $x_{\min}\le x(t)$. For $0\le u\le\mu\le b\le 1$, $u<1$, we get

$$
d\ge (1+m)g(z,u)-z-\frac b\lambda\log\frac{1+m}{\theta},\qquad
g(z,u)=1-e^{-z}+\frac{u}{1-u}\big(1-e^{-z}-u(1-e^{-z/u})\big). \tag{3}
$$

Here $g$ is the integral from $0$ to $z$ of the last exponential times the parenthesis in the lower bound on $V$, with $\mu$ replaced by $u$. It is increasing in $u$ by the integral formula, and $g(z,0)=1-e^{-z}$. Our choices give $g>1/100$, so the right side of (3) increases with $m$.

### C3. How a steep ascent forces a deep trough

On the rising branch of $x$, the function $p$ has a single maximum. Indeed $e^t y'$ is strictly increasing since $y''+y'=x'>0$. Thus $(e^{\mu t}p')'=-e^{\mu t}y'$ can only change sign from positive to negative. Since $p'$ starts positive and ends negative, it has a unique zero there. Let $t_0$ be this maximum and $t_c$ the subsequent crest of $x$. Then $p$ decreases from $P\lambda$ to zero on $[t_0,t_c]$.

For $t_0\le t\le t_c$ put $J(t)=\int_0^{t-t_0}e^{-v}x(t-v)\,dv$. We have
$y(t)-J(t)=e^{-(t-t_0)}y(t_0)\le y(t_0)=\mu(\lambda-P\lambda)\le\mu(\lambda-p(t))$, so $J\ge-p'$. As $p$ decreases, $x(t-v)\le x(t)e^{-vp(t)}$ in the integral, giving $J\le x/(1+p)$ and therefore $J'=x-J\ge pJ\ge-pp'$. Integration gives

$$
y(t)\ge J(t)\ge \tfrac12(P^2\lambda^2-p(t)^2),\qquad
\mu T\ge P^2\lambda/2. \tag{4}
$$

The period bound follows by $J(t_c)\le\int_0^T x=kT$. At the crest, $V=\lambda$ and $y\ge P^2\lambda^2/2$. One time unit later, $y(t_c+s)\ge e^{-s}y(t_c)$ for $0\le s\le1$ gives
$V(t_c+1)\ge e^{-b}\lambda+H(b)y(t_c)$ where $H(b)=\int_0^1 e^{-b(1-s)-s}\,ds$, since $\mu\le b$. In particular

$$
1+m\ge e^{-b}+\tfrac12 P^2\lambda H(b),\quad
H(b)=\frac{e^{-b}-e^{-1}}{1-b}\ (b<1),\qquad H(1)=e^{-1}. \tag{5}
$$

### C4. Finite chain of implications

First set $\theta=1/20$. Use the following table. Each row covers $u<\mu\le b$. The last column gives successive strict lower bounds on $P$.

| $u$ | $b$ | $z$ for (3) | lower bounds |
|---|---|---|---|
| 0 | 0.2 | 0.35 | 0.15, 0.16, 0.19, 0.25 |
| 0.2 | 0.4 | 0.55 | 0.19, 0.25 |
| 0.4 | 0.6 | 0.70 | 0.22, 0.25 |
| 0.6 | 0.8 | 0.80 | 0.24, 0.25 |
| 0.8 | 1 | 0.90 | 0.25 |

For each row append $0.32, 0.40, 0.60, 0.80$. For the first value $A$ in a row, assume $P\le A$. Use $m\ge(1-2/100-A)/2$ from (1) in (3). At each subsequent value $A$, use (5) with the preceding lower bound on $P$ in (3). In every case (3) gives $d>c F(A/c)>0$, excluding $P\le A$ by (2). The checks use $\lambda=100$ since replacing a larger $\lambda$ by 100 only weakens the lower bounds.

Now take $r=\mu/16$, so $\theta=1/(16\lambda)$. Use (5) with $P>0.8$, $b=1$ and (3) with $u=0$, $z=2$. This yields $d>8$. For the log penalty in (3), $\log(16\lambda(1+m))/\lambda$ decreases in $\lambda\ge100$ at fixed $m>0$. Thus the endpoint still suffices. Since $w<1$ we have $Z_*\ge d>8$ on this ascent. Integrating the differential inequality for $w$ forwards gives

$$
w(Z_*)\ge (1-1/1600)\left(1-(1+Z_*)e^{-Z_*}\right)>0.99.
$$

In particular $P>0.99$ and $\mu T\ge0.49\lambda$ by (4). Every scalar comparison in this chain is checked by the supplied program.

### C5. A short crest with controlled tails

Keep $r=\mu/16$. Set $q=0.6$, $h=0.31$. Let $\tau$ be the time between $t_0$ and $t_c$ when $p=q\lambda$. From the rising crossing of $r$ through $\tau$ we have $p\ge q\lambda$ by the single maximum in §C3. At $\tau$, $V=(1-q)\lambda$ and $J(\tau)\ge h\lambda^2>\lambda$ by (4). Since $x(\tau)\ge J(\tau)$, there is a rising crossing $t_1$ of $x=\lambda$ between the rising crossing of $r$ and $\tau$.

For every $v\ge0$ we have $x(t-v)\ge x(t)e^{-\lambda v}$. Integrating the stable filters from the infinite past gives $y\ge x/(1+\lambda)$ and $V\ge x/((1+\lambda)(\mu+\lambda))$. At the crest this gives $x_{\max}\le\lambda(1+\lambda)^2$. Write $l=\log(1+\lambda)$, so $\tau-t_1\le 2l/(q\lambda)$ by the slope bound. Set $u_0=2.7l/\lambda$ and $t_2=\tau+u_0$. We have $l>4.5$ and $u_0<0.13$ since $l/\lambda$ decreases. For $0\le v\le u_0$, both filters decay at rates at most one, giving

$$
V(\tau+v)\ge e^{-v}((1-q)\lambda+v\,y(\tau))\ge0.87((1-q)\lambda+v h\lambda^2).
$$

In particular $V(t_2)>3\lambda$ and

$$
\log\frac{x(t_2)}{x(\tau)}\le 2.7l(1-0.87(1-q))-0.87h(2.7l)^2/2<-2l .
$$

Thus $x(t_2)<\lambda$. Since $p(t_2)<0$ and $t_2-t_1<6.1l/\lambda<T$, this interval contains the crest with $t_2$ on the falling branch.

For the next $1/(4\mu)$ time units, $V\ge V(t_2)e^{-1/4}>2\lambda$ so $p\le-\lambda$ and $x$ falls below $r$ if it has not already done so. Indeed $\mu\log(\lambda/r)=\mu\log(16\lambda/\mu)\le\log(16\lambda)<\lambda/4$ by monotonicity and the endpoint check. The mass up to this fall is at most $x(t_2)/\lambda<1$. Until the next rising crossing of $r$ we have $x\le r$ by unimodality. The rise from $r$ to $\lambda$ contributes at most $1/q$ since $x'\ge q\lambda x$. Thus, calling $[t_1,t_2]$ the crest interval,

$$
\tau_c:=t_2-t_1<6.1l/\lambda,\qquad \int_{\text{outside crest},\ x>r}x\le 1+1/q .
\tag{6}
$$

### C6. Uniform transverse contraction and uniqueness

In $(\log x,p,y)$ the variational system has matrix with rows $(0,1,0),(0,-\mu,-1),(x,0,-1)$. For any two solutions, their minors in rows $12,13,23$, with the last two negated, solve

$$
G_1'=-\mu G_1+G_2,\quad G_2'=-G_2+G_3,\quad G_3'=-(1+\mu)G_3+x G_1.
$$

This system has a strictly positive period matrix by variation of constants around its three positive links. Let $\rho$ be its Perron eigenvalue and use a corresponding strictly positive solution with $G(t+T)=\rho G(t)$. The eigenvalues of the period matrix are pairwise products of the original variational multipliers, by triangularizing over the complex numbers and taking the exterior square. One original multiplier is 1 from the tangent, so $\rho$ bounds the moduli of both transverse multipliers.

Off the crest put $\nu=3\mu/4$, $\alpha=1/(1-\nu)$, $\beta=\alpha/(1+\mu-\nu)$, so $\alpha\le 4$, $\beta\le16/5$ (the denominator $(1-3\mu/4)(1+\mu/4)$ decreases). The weighted sum $L=G_1+\alpha G_2+\beta G_3$ obeys

$$
L'=-\nu L+(\beta x-\mu+\nu)G_1\le(-\nu+\beta x\mathbf{1}_{x>r})L,
$$

since $\beta r\le\mu/5$. On the crest put $s=3\sqrt{\lambda}$ and $N=\max(s^2G_1,sG_2,G_3)$. Each term attaining the maximum has derivative at most $(s-\mu+x/s^2)N$ by the three equations. This gives the same bound on $N'$ almost everywhere by local Lipschitz continuity. Use $N\le s^2 L$ at entry and $L\le(s^{-2}+\alpha/s+\beta)N$ at exit. Integration over a period using (4), (6), and $\int x=kT$ gives

$$
\begin{aligned}
\log\rho &\le -\nu(T-\tau_c)+\beta(1+1/q)+(s-\mu)\tau_c+kT/s^2+\log(1+\alpha s+\beta s^2)\\
&\le -(3/4-1/9)\mu T+\tfrac{16}5(1+1/q)+18.3l/\sqrt{\lambda}+\log(31\lambda)\\
&\le -(3/4-1/9)\cdot0.49\lambda+\tfrac{16}5(1+1/q)+18.3l/\sqrt{\lambda}+\log(31\lambda)<0 .
\end{aligned}
$$

The last inequality follows at $\lambda=100$ from the program and throughout the half-line by dividing by $\lambda$ (each positive term then decreases). This proves strict transverse attraction of every positive cycle.

Smith's Theorem 1.1(c) applies since $\lambda>1+\mu$. In his notation the variables are $(x/\mu,V,y/\mu)$ with parameters $k_{\rm Smith}=\lambda$, $k_3=\mu$, $k_5=1$ (equivalently, his equations follow by substituting these variables directly). Every point of the open positive orthant outside the one-dimensional stable manifold of the equilibrium converges to a cycle. This complement is nonempty and path connected. Indeed for an endpoint outside the manifold, the possible other ends of segments meeting it lie on rays through the manifold. These have volume zero, being covered by countably many Lipschitz images of bounded rectangles, using compact smooth arcs of the manifold and bounded radial parameters. For two given endpoints choose a common intermediate point outside both null sets. The two segments remain in the convex orthant. By local Poincaré stability and continuity of the flow, every cycle has an open basin. These disjoint basins cover that connected complement, so exactly one cycle occurs. Periodic orbits correspond back to the original concentrations because $(D+\kappa_3/a)V$ solves a stable filter with positive input $x$, hence is positive on every such orbit.

### Replaying the scalar certificate

Run Python 3.12 in isolated mode on run.py. The program uses only integers and exact fractions. Every decimal in this proof denotes a rational number. A positive Taylor series for $e^x$ truncated at degree 48 gives a lower bound, with the remaining tail bounded above by the term of degree 49 divided by $1-x/50$ for $0\le x<50$. Reciprocals enclose negative exponentials. For each upper logarithm bound $B$, bisection maintains a lower bound for $e^B$ strictly above the argument.

In (3) the function of $n=1+m$ is increasing for $n\ge1$ since $g>1/100$. The program substitutes either the bound from (1) or a lower bound from (5) rounded down to a multiple of $10^{-6}$. The upper estimate (2) uses $v$ rounded above $\sqrt{A/c}$ to a multiple of $10^{-6}$, with $F$ increasing. The last sign check uses $\log(101)<4.7$, $\log(3100)<9$ and $\sqrt{100}=10$. Any failed test raises an error before the final JSON line. The analytic inequalities and cited convergence theorem are the mathematical part of the certificate. The script verifies the uniform numerical implications, with no trajectory sampling or assumed period.
