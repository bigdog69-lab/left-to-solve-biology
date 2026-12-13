# Uniqueness of the Wilhelm–Heinrich cycle for rates within a factor of two, near onset and at high gain

**Partial result for [the project question](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle).** Assume all rates are positive. Set

$$
k=\kappa_1-\kappa_4,\quad S=\kappa_3+\kappa_5,\quad
\delta=\frac{k}{S}-1,\quad p=\frac{\kappa_3\kappa_5}{S^2},\quad
\lambda=\frac{k}{\max(\kappa_3,\kappa_5)},\quad K=\frac{2k}{S}.
$$

**Main result of Round 4.** If $k>S$ and neither filter rate is more than twice the other, there is exactly one nonconstant positive periodic orbit up to time translation. It is hyperbolic and attracting. This covers **every gain above onset**, including the endpoints of the following ratio interval.

$$
\frac{1}{2}\le\frac{\kappa_3}{\kappa_5}\le2
\quad\Longleftrightarrow\quad
\eta=\left(\frac{\kappa_3-\kappa_5}{S}\right)^2\le\frac{1}{9}.
$$

The [previous revision](https://github.com/bigdog69-lab/left-to-solve-biology/tree/dd8404fd9682c1b10794ffa2ecd6eea5152137ae/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1) reached $9/10\le\kappa_3/\kappa_5\le10/9$. The main changes concern intermediate gains. Part D normalizes the frequency. Fixing the phase of the first harmonic frees a test coefficient and sharpens the adjoint estimate. Part E subdivides the rate interval, tracks the coupling between the two filter errors, and keeps two additional terms of the homogeneous response to control the tail. Both parts prove strict transverse stability for **any** possible cycle. The global argument in C7 then gives uniqueness.

The claimed interval $[1,1]$ counts nonconstant positive periodic orbits up to time translation **only in the union** of the following regions. In fact, the unique cycle in each case is hyperbolic and attracting.

| Part | Condition | Main argument |
|---|---|---|
| A | $0<\delta\le p/(5+32p)$ | Fourier bounds on the variational equation and a quartic identity |
| B | $0<p\le 1/1600$, $0<\delta\le 1/10000$ | Period, energy and fourth-moment estimates uniform as one filter slows down |
| C | $\lambda\ge7$ | A forced pulse and a uniform bound of $1/2$ on both transverse multiplier moduli |
| D | $\eta\le 1/9$, $2+1/28\le K\le 11/4$ | An angular estimate, two harmonics and bounds on all remaining modes |
| E | $\eta\le 1/9$, $11/4\le K\le 75/8$ | Validated enclosures of the dynamics and the system on minors |

### How the intervals meet

For $\eta\le1/9$, set $c=1-\eta=4p\ge8/9$. In the common coordinate $K=2+2\delta$, A extends to $2+c/(10+16c)\ge2+4/109>2+1/28$. D ends at $11/4$, where E begins. Finally $\lambda=K/(1+\sqrt\eta)$, so C starts by $K=7(1+1/3)=28/3<75/8$. All shared endpoints are included. Thus A, D, E and C together establish the main result.

In particular, **every positive filter-rate ratio** is covered for $0<\delta\le10^{-4}$. Indeed $p/(5+32p)$ increases with $p$ and at $p=1/1600$ equals $1/8032>10^{-4}$. Thus the combined near-onset condition can also be written as $0<\delta\le\max\{10^{-4},p/(5+32p)\}$. Part C also holds for every ratio. The original question remains open outside the union above. For example, the ratio $\kappa_3/\kappa_5=1/3$ with $k/S=2$ lies in none of these regions.

### Rational boxes and replay

In coordinates $(u_3,u_5)=(\kappa_3/k,\kappa_5/k)$, write $t=u_3+u_5$. Then $\delta=1/t-1$, $p=u_3u_5/t^2$, $\lambda=1/\max(u_3,u_5)$. The following closed rational boxes illustrate the five parts. The script checks their inclusion by endpoint bounds.

* A contains $[0.491,0.493]^2$.
* B contains $[0.00000025,0.0000005]\times[0.999996,0.999997]$.
* C contains $[1/10,1/7]^2$.
* D contains $[0.38,0.40]^2$.
* E contains $[0.24,0.26]^2$, including equal rates at $k/S=2$.
* E also contains $[1/6,1/5]\times[3/10,1/3]$. At the corner $(1/6,1/3)$ we have $\kappa_3/\kappa_5=1/2$ and $k/S=2$, a case left open by Round 3.

Run **python3 -I run.py** under Python 3.12 with NumPy as in the project environment. NumPy is used only for integer and Boolean arrays in Part E. All numerical comparisons use integers or exact fractions. The new checks include 4,104 phase inequalities, 1,200 frequency and rate rectangles, and 352,382 boxes on the common section. Each check bounds a whole interval or box, with explicit interpolation bounds between angular nodes. The script checks polynomial identities in Parts A and B, inequalities on whole parameter intervals, and the examples above. The analytic arguments below and [Smith's global convergence theorem](https://arxiv.org/pdf/1109.5204) are essential to the claim. This uses the verification contract's equivalent-argument option. We prove strict transverse stability of every possible cycle and use the connectedness of the complement of the equilibrium's stable manifold. No numerical search for individual cycles is needed. The analytic proof requires human review and has not been formalized in Lean.

### Related contributions

Part A extends [rahmanyoonus's desk candidate 4757](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1), independently checked by lucasfreund2-cmd in desk note 4955. Their width $p/100$ is multiplied by $100/(5+32p)$ in A, a factor of at least $100/13$. Part B keeps an explicit positive width even as $p$ tends to zero. Parts B and C build on ideas in sections 11 and 10 of the [large-gain manuscript](https://github.com/ipitchford/wilhelm-heinrich-large-gain), respectively. Part C lowers its sufficient threshold from $1000/\mu$ to $7$, with $\mu=\min(\kappa_3,\kappa_5)/\max(\kappa_3,\kappa_5)$. We give the arguments in full. Other relevant work includes RossRichardson's rate exchange (desk 1050 and 1202), [PR 126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126), [PR 209](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/209), [PR 210](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/210), [PR 355](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/355) and [PR 378](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/378).

Parts D and E refer back to the geometry and global argument in Part C. Variables, derivative conventions and local equation numbers are reset between parts.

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

## C. Uniqueness and a transverse multiplier bound at gain at least seven

**Theorem.** For all positive rates with

$$
\lambda=\frac{\kappa_1-\kappa_4}{\max(\kappa_3,\kappa_5)}\ge7
$$

there is exactly one nonconstant positive periodic orbit up to time shift. Both transverse Floquet multipliers have modulus **less than $1/2$**. This bounds the spectrum at every cycle. It does not assert a Lipschitz constant of $1/2$ for a return map on an entire trapping region.

The [earlier version of this contribution](https://github.com/bigdog69-lab/left-to-solve-biology/tree/79d698cb20514acdb4711279792f702a32bc6b8c/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1) had threshold 100. As in [the large-gain manuscript, Section 10](https://github.com/ipitchford/wilhelm-heinrich-large-gain/blob/main/paper/sections/s10_largegain.tex), the argument controls the growth of a positive linear system through a pulse. Here the main steps are an identity for the logarithmic derivative of $V$ over the whole cycle, a lower barrier during the rise, a bound on the subsequent decay and a validated enclosure of the linear system through the crest.

Sections C2–C4 prove that **every** possible cycle reaches at least 98% of the maximum possible logarithmic growth rate. This locates a crossing with uniform bounds on the other coordinates. Sections C5–C6 enclose the resulting pulse, compare it to the rest of the period and prove attraction. The final step uses Smith's convergence theorem and connectedness. The arithmetic is self-contained in **run.py**, and the analytic reductions follow below. All terminating decimals in the estimates are exact rational numbers.

### C1. Coordinates, geometry and moment identities

Write $a=\max(\kappa_3,\kappa_5)$ and $\mu=\min(\kappa_3,\kappa_5)/a$. Use time $t=a\,t_{\rm original}$. For original concentrations $(X,Y,Z)$ set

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

We integrate over one period unless specified. Define

$$
P=\max p/\lambda,\qquad m=-\min p/\lambda,\qquad n=1+m=\max V/\lambda.
$$

Both $m$ and $P$ are positive, and $P<1$. Multiplying $p''+(1+\mu)p'+\mu p=k-x$ by $p,p'$ in turn and using $x'=xp$ gives

$$
\int (p')^2=\mu\int p^2,\qquad \int xp^2=(1+\mu)\int(p')^2.
$$

### C2. A direct lower bound on peak growth

Put $u=V'/V$ and $h=x/V$. The filter equations give

$$
h=u'+u^2+(1+\mu)u+\mu,\qquad h'=(\lambda-V-u)h.
$$

Integrate over a period. Since $\int Vh=\int x=\mu\int V=\mu\lambda T$ and $\int u=0$, the second identity and then the first give

$$
\int uh=\lambda\int h-\int Vh=\lambda\int u^2,
\qquad \int uh=\int u^3+(1+\mu)\int u^2.
$$

Thus $\lambda-1-\mu$ is the average of $u$ with weight $u^2$. Since $V$ is nonconstant, this is strictly less than $\max u$. Also $V$ is a positive linear filter of $x$. Applying the same filter to $x'\le\lambda P x$ gives $V'\le\lambda P V$. Consequently

$$
P>1-\frac{1+\mu}{\lambda}.
$$

### C3. A lower bound on peak inhibition from the maximum growth rate

Assume $P\ge A\ge2/5$, $\lambda\ge L\ge6$, $0<\mu\le b\le1$, $AL\ge3$, and $4L^2A(1-A)\ge b$. Here $P=\max p/\lambda$ and $1+m=\max V/\lambda$. The function **slope_bound** supplies a lower bound on $1+m$.

#### From the maximum growth rate to the crest of x

In time $s=\lambda t$, put

$$
U=V/\lambda,\quad B=y/\lambda^2,\quad C=x/\lambda^3,\qquad
h=\mu/\lambda,\quad j=1/\lambda,\quad d=h+j,\quad e=hj .
$$

Primes here refer to $s$. The bare coefficient $e$ denotes $hj$ in this rising-branch estimate. Exponentials use the natural base throughout. Then

$$
U'=B-hU,\qquad B'=C-jB,\qquad C'=(1-U)C .
$$

In this section $b$ is an upper bound on $\mu$. At maximum $p$, we have $U=1-P$, $r=U'=0$ and $C>eU$ since $U''>0$. Indeed on the rising branch $e^{js}B'$ is strictly increasing. The derivative of $e^{hs}U'$ has the sign of $B'$, and $U'$ goes from negative to positive there. Thus the zero is unique and occurs where $B'>0$.

From that minimum of $U$ to the following crest of $x$, $U$ increases to 1. On the part $1-A\le U\le1$ use $v=U-(1-A)$ as independent variable. The identity $C=r'+dr+eU$ gives

$$
\big(C-(1-U)r-eU\big)'=r^2+\big(d(1-U)-e\big)r+eU(1-U).
$$

The expression on the left before differentiation is positive at the minimum of $U$, and increases up to $v=0$ since $dA\ge e$. Thus on $0<v\le A$ we have

$$
C(v)>e(1-A)+(A-v)r(v)+d(Av-v^2/2)
+\int_0^v\left(r(w)+\frac{e(A-w)(1-A+w)}{r(w)}\right)dw .
$$

Here $r>0$ for $v>0$. If $r(0)=0$ the integral converges by the time parametrization.

Set $\beta=(2+(1+b)/(AL))/8\le1/3$ and $W(v)=Av-\beta v^2$. We claim $r>W$ for $v>0$. This holds initially even if $r(0)=0$, since $r'>0$ and $v'=0$ at maximum $p$. Up to a first contact, the integrand above is at least $W(w)+e(1-w/A)$. To prove this divide by $A^2$, put $D=r(w)/A^2$, $u=w/A$, $t=e(1-u)/A^2$ and $q=(1-A)/A\ge t/4$. We need

$$
D+t(q+u)/D\ge u-\beta u^2+t,\qquad D\ge u-\beta u^2.
$$

If $D\le u$, the second summand is at least $t$. If $D\ge u\ge t$, use $(D-u)(1-t/D)\ge0$. If $u<t$, use $2\sqrt{t(q+u)}\ge u+t$ since $4tq\ge(t-u)^2$.

At a first contact $r=W$ substitute this integral bound in $r\,dr/dv=C-dr-eU$. We obtain

$$
r\frac{dr}{dv}-W\frac{dW}{dv}>
Av^2\left[2\beta-\frac12+\frac dA\left(\beta-\frac12\right)-\frac{e}{2A^2}\right]
+\beta\left(\frac23-2\beta\right)v^3\ge0.
$$

Indeed $e\le d^2/4$ and $8\beta\ge2+d/A$, so the bracket is at least $(2+d/A)(\beta-(2+d/A)/8)$. This strictly positive difference contradicts first contact. Evaluating the bounds on $r$ and $C$ at the crest (subscript $c$) gives

$$
r_c=B_c-h\ge R=(1-\beta)A^2,\qquad
C_c\ge c_\mu(\lambda):=D_* A^3+\frac{(1+\mu)A^2}{2\lambda}+\frac{\mu(1-A/2)}{\lambda^2},
\qquad D_*=\frac12-\frac{\beta}{3}.
$$

#### After the crest

Now count $s$ from the crest. Since $C\le C_c$ for all time, $B\le B_c+C_c s$ for $s\ge0$. Comparison in $U'+hU=B$ gives $U\le1+r_c s+C_c s^2/2$. Therefore

$$
C(s)\ge C_c\exp(-r_c s^2/2-C_c s^3/6).
$$

Define $H_\mu(t)=\int_0^t\exp(-\mu(t-u)-u)\,du$. This is nonnegative and increasing on $[0,1]$, as is seen by substituting $u=tv$ and differentiating $t\exp(-t(\mu(1-v)+v))$. At $s=\lambda$ the filter equations give

$$
1+m\ \ge\ U(\lambda)
=e^{-\mu}+\lambda B_c H_\mu(1)
+\lambda\int_0^\lambda H_\mu(1-s/\lambda)C(s)\,ds .
$$

Insert the lower bound on $C(s)$. The resulting right side increases with $C_c$, by the change of variable $w=C_c^{1/3}s$ in the integral. Its prefactor, integration domain and both variable factors in the integrand are nondecreasing. With $C_c$ replaced by $c=c_\mu(\lambda)$, the right side also increases with $r_c$. Its derivative divided by $\lambda$ is at least

$$
H_\mu(1)\left[1-\int_0^\infty (cs^2/2)e^{-cs^3/6}\,ds\right]=0 .
$$

Hence we may insert $R$ for $r_c$. Since $e^{-\mu}+\mu H_\mu(1)=e^{-1}+H_\mu(1)$, we obtain

$$
1+m\ \ge\ e^{-1}+(1+\lambda R)H_\mu(1)
+\lambda c\int_0^\lambda H_\mu(1-s/\lambda)e^{-R s^2/2-cs^3/6}\,ds .
$$

It suffices to evaluate at $\lambda=L$. Indeed $c$ decreases and $\lambda c$ increases, as the program checks $D_*A^3>(1-A/2)/L^2$. The other factors and domain are nondecreasing. At $\lambda=L$ the right side decreases with $\mu$. To see this, $\partial_\mu H_\mu(1)\le-H_\mu(1)/2$ because the weight $e^{-\mu v-(1-v)}$ on $0\le v\le1$ is increasing, so its weighted mean of $v$ is at least $1/2$. In the integral only the prefactor $Lc$ increases with $\mu$. The total derivative is therefore at most

$$
H_\mu(1)\left[-(1+LR)/2+
\left(A^2/2+(1-A/2)/L\right)\sqrt{\pi/(2R)}\right]<0
$$

by the Gaussian integral and a rational check with $\pi<22/7$. Use $\mu=b$.

#### Reproducing the integral bound

For $z=(1+b)/2$ and $\tau=(1-b)^2/24$,

$$
H_b(x)\ge x e^{-zx}(1+\tau x^2)
$$

by pairing the integrand about its midpoint and using $\cosh t\ge1+t^2/2$. Discard the part of the integral beyond $s=5$. Use 20 equal subintervals on $[0,5]$. On each interval put $x=1-s/L$ and replace the factor $1+\tau x^2$ by its right endpoint value. For the remaining integral let $W_i=\int x s^i\,ds$ on that interval. Jensen's inequality with density $x/W_0$ gives

$$
\int x \exp(-zx-Rs^2/2-cs^3/6)\,ds
\ge W_0 \exp\left(-\frac{z(W_0-W_1/L)+R W_2/2+cW_3/6}{W_0}\right).
$$

To bound $e^{-t}$ from below for $0\le t\le32$, evaluate the Taylor polynomial through degree 9 at $-t/32$, then square five times, rounding down at scale $10^{10}$ each time. The result for $1+m$ is rounded down to a multiple of $10^{-5}$.

### C4. Forcing a steep ascent

#### Attenuation before minimum slope

Place time zero at $p=-m\lambda$, write $n=1+m$, and take $\mu\le b\le1$. Then $V(0)=n\lambda$ and $y(0)=kn$ since $p'(0)=0$. For $t\ge0$ one has $y(-t)\le kn e^t$. Integrating the $V$ equation backward now gives

$$
\frac{V(-t)}{n\lambda}\ge B(t)
=e^{\mu t}-\mu\int_0^t e^{\mu(t-s)+s}\,ds
\ge 1-b+b(1-t)e^t.
$$

Indeed $B(0)=1$ and $B'(t)=-\mu\int_0^t e^{\mu(t-s)+s}\,ds\ge-bt e^t$.
Thus for $H(t)=(1-b)t+b[(2-t)e^t-2]$,

$$
x(-t)\ge x(0)\exp\big(\lambda(nH(t)-t)\big).
$$

Average over $1/2\le t\le1$. The mean of $t$ is $0.75$ and the mean of $(2-t)e^t-2$ is $4e-5\sqrt e-2>0.629$. Jensen's inequality applied to the periodic filter therefore gives

$$
kn=\int_0^\infty e^{-t}x(-t)\,dt
\ge\tfrac12 x(0)\exp\big(\lambda((0.75-0.121b)n-0.75)-0.75\big).
$$

In particular, using $\log 2<0.694$,

$$
x(0)/k\le n\exp\big(1.444-\lambda((0.75-0.121b)n-0.75)\big).
$$

#### The response after a maximum of $V$

Assume $u\le\mu\le b$, $0\le u<b\le1$, $n\ge N>1$, $\lambda\ge L$. From the same origin $p(0)=-m\lambda$, now measure positive time in units $z=\mu t$. Define

$$
H(z,b)=e^{-z}\left(1+\int_0^z e^{v-v/b}\,dv\right)
=\frac{e^{-z}-b e^{-z/b}}{1-b},
\qquad
g(z,u)=\int_0^z H(v,u)\,dv
=1-e^{-z}+\frac{u}{1-u}\left(1-e^{-z}-u(1-e^{-z/u})\right)
$$

with continuous endpoint values $H(z,1)=(1+z)e^{-z}$, $H(z,0)=e^{-z}$ and $g(z,0)=1-e^{-z}$. Both functions are increasing in their rate argument by integration. For fixed rate $H$ decreases in time, so $g$ is concave in time.

The linear filters initialized at $y(0)=kn$, $V(0)=n\lambda$ have zero-input response $V(z/\mu)/\lambda=nH(z,\mu)$. With the actual input $x>0$ this is a lower bound. Integrating the log derivative of $x$ and using the attenuation estimate gives

$$
\frac{x(z/\mu)}{k}\le n\exp\left(1.444-\lambda\left[(0.75-0.121b)n-0.75+
\frac{n g(z,\mu)-z}{\mu}\right]\right).
$$

For a proposed lower bound $A$ on $P$ put $D=L[(0.75-0.121b)N-0.75]-1.444$ and $h=\min(D,10)$. We use the following sufficient test with a rational witness $Z$.

$$
h\ge1,\quad Z\ge2,\quad
L[N g(Z,u)-Z]+u(D-h)\ge0,\quad N[H(Z,b)+e^{-h}]<1-A.
\tag{R}
$$

To see why this works uniformly for arbitrarily large $n$, write $r=n/N\ge1$. The expression in square brackets inside the exponent of the bound for $x$ is concave in $z$. At the two endpoints of $0\le z\le rZ$ it is at least $r(h+1.444)/L$. Indeed at the right endpoint $n g(rZ,\mu)-rZ\ge r[N g(Z,u)-Z]\ge-r u(D-h)/L$, and $u/\mu\le1$. At the left endpoint the last term vanishes. Hence the input $x/k$ on this entire interval is at most $n e^{-rh}\le N e^{-h}$. The positive filters have unit steady gain from $x/k$ to $V/\lambda$. Thus at $z=rZ$,

$$
V(rZ/\mu)/\lambda\le nH(rZ,b)+N e^{-h}\le N[H(Z,b)+e^{-h}]<1-A .
$$

Here $zH(z,b)$ is decreasing for $z\ge2$. For $0<b<1$ this follows on differentiation from $(z-b)/(z-1)\le e^{z(1/b-1)}$, by $1+x\le e^x$, and for $b=1$ by direct differentiation. This proves $P>A$.

#### Finite chain

Take $L=7$ and $[u,b]=[i/10,(i+1)/10]$ for $0\le i\le9$, with $\mu>0$. Section C2 gives $P>0.70$. Use the preceding lower bound on $P$ in C3 to obtain $N$ and apply (R) to the next target. In each interval we verify the chain

$$
P>0.70\ \Longrightarrow\ P>0.82\ \Longrightarrow\ P>0.91
\Longrightarrow\ P>0.96\ \Longrightarrow\ P>0.98.
$$

The four columns of **witnesses** in **check_slope** specify the values of $100 Z$ for these implications in increasing order of target. All 40 pairs of inequalities are checked directly. When evaluating $g$ or $H$, the program may replace $e^{-x}$ by zero for $x\ge32$ only where a lower bound is required.

The function **exp_bounds** uses a Taylor sum through degree 48 at a nonnegative argument $x<50$. The sum is a lower bound. For an upper bound add the term of degree 49 divided by $1-x/50$, since successive ratios in that tail are at most $x/50$. Taking reciprocals reverses the bounds for negative exponents.

### C5. A validated enclosure for the pulse

We now know $P>0.98$ at $\lambda\ge7$. In the fast time $\sigma=\lambda t$ set

$$
a=1/\lambda,\quad b=\mu/\lambda,\quad
u=x/\lambda^3,\quad v=y/\lambda^2,\quad w=V/\lambda,\quad
\dot u=(1-w)u,\quad \dot v=u-av,\quad \dot w=v-bw.
$$

Dots refer to $\sigma$. Here $0<b\le a\le1/7$, $\min w=1-P$ and $\int u\,d\sigma=\mu T/\lambda$ over a period. This is the scaling of Section C3 with $(u,v,w)=(C,B,U)$.

#### Locating the pulse

The inequality $\dot u/u\le1$ gives $u(\sigma-s)\ge u(\sigma)e^{-s}$ for $s\ge0$. Integrate the filters over the past to get $v\ge u/(1+a)$ and $w\ge u/((1+a)(1+b))$. At the maximum of $p$, $w<1/50$ and $v=bw$, so $u\le(1+a)b/50<0.01$. Follow the rise from there until the first of $w=0.1$ or $u=0.01$. At least one must occur before the crest. While $w\le0.1$ we have $\dot u\ge q_* u$ with $q_*=0.9$. Variation of constants therefore gives

$$
v\le b/50+\frac{u}{q_*+a},\qquad
w\le 1/50+\frac{u}{(q_*+a)(q_*+b)} .
\tag{P1}
$$

The constant pair $(b/50,1/50)$ bounds the homogeneous response to the initial state of the filters. Each convolution of the growing input contributes its displayed denominator. Since $1/50+1/81<1/30$, the crossing of $u=0.01$ occurs first. Choose it as $\sigma=0$.

Write $R=\lambda/7\ge1$, $d=(5/2)\log R$ and $r=\mu/100$. Our pulse interval is $[-7-d,12+d]$. Since $\dot w\ge-bw$, we have $w(\sigma)\le w(0)e^{-b\sigma}$ for $\sigma\le0$. Thus $w<0.1$ on $[-7-d,0]$, since $b(7+d)\le1$ and $\exp(1)<3$. In addition, tracing the rise back from zero, $x$ must reach $r$ before $w$ reaches $0.1$. Otherwise the elapsed time back to $w=0.1$ would be at most $\log(\lambda^3/\mu)/q_*$, and

$$
\frac b{q_*}\log(\lambda^3/\mu)\le\frac{\log(7^3)}{6.3}<1
$$

by monotonicity in $\lambda,\mu$. This would give $w<0.1$ at that very point. At the trough $w=1$, so the crossing of $r$ exists. On both intervals $u(\sigma)\le0.01e^{q_*\sigma}$.

#### What the arithmetic verifies

Partition $[0,1/7]^2$ into closed rectangles of side $1/84$, keeping the 78 with the interval for $b$ at or below that for $a$. Write their endpoints $a_\pm,b_\pm$. Set $R_0=1/(7a_+)\le R$ and choose $B=10$ if $b_+\ge a_-$, $B=1/(1-0.9 b_+/a_-)$ otherwise. For any nonnegative vector $Z$ consider the comparison system and two linear forms

$$
\dot Z =
\begin{pmatrix}0&1&0\\0&0&1\\u&0&-a_-\end{pmatrix}Z,\qquad
M(Z)=Z_1+7Z_2+49Z_3,\qquad E(Z)=Z_1+B(7Z_2+49Z_3).
$$

On each rectangle **check_pulse** computes $F_0>1$ and $C>0$ satisfying

$$
\begin{aligned}
&\int_0^{12}u\,d\sigma\ge F_0,\qquad w(12)>3.5,\qquad u(12)<10^{-5},\\
&E(Z(12))\le C M(Z(-7)),\qquad
 C R_0^3<\exp(6.3F_0R_0-0.72).
\end{aligned}
\tag{P2}
$$

The inequalities apply uniformly. No initial data other than $u(0)=0.01$ and the bounds just proved for $v(0),w(0)$ enter the calculation.

#### Reproducing the enclosures

Use step $h=1/500$. At each mesh point start with $u_-\le u\le u_+$ and similarly for $v,w$. Over the entire next step use

$$
\begin{aligned}
\bar u&=u_+/(1-h),& \bar v&=v_++h\bar u,& \bar w&=w_++h\bar v,\\
\underline u&=u_-(1-h\bar w),&
\underline v&=v_-(1-ha_+),&\underline w&=w_-(1-hb_+).
\end{aligned}
$$

The first line drops nonnegative losses and uses $e^h\le1/(1-h)$. The second uses $1+s\le e^s$ and positivity. At the new endpoint enclose $u$ by

$$
u_-(1+h(1-\bar w))\le u_{\rm new}\le u_+/(1-h(1-\underline w)).
$$

This follows by integration of the log derivative and $1+s\le e^s\le1/(1-s)$ for $s<1$. The endpoint bounds for $v$ are $(v_-+h\underline u)(1-ha_+)$ and $v_+/(1+ha_-)+h\bar u$ by variation of constants. Those for $w$ use $b$ and input $v$. Sum $h\underline u$ for the area lower bound.

For the linear system let $z$ bound $u$ above throughout a step. Take $\bar u$ on $[0,12]$. On $[-7,0]$ use the right endpoint of the increasing majorant $0.01e^{q_*\sigma}$, enclosing successive earlier values by division by $1+q_* h$. For a first comparison take the matrix $A(z)$ with input $z$ and bottom right entry zero. It is nonnegative and $A(z)^3=zI$. Since $h^3z<1$, the geometric series dominates the exponential series, so $(I-hA(z))^{-1}$ bounds the step matrix throughout the step, entrywise. For old components $(l,m,n)$ the resulting bounds are

$$
l_*=\frac{l+hm+h^2n}{1-h^3z},\qquad n_*=n+hz l_*,\qquad m_*=m+hn_*.
$$

At the endpoint keep $l_*,m_*$ and improve the third upper bound to $n/(1+ha_-)+hz l_*$ by variation of constants with the actual loss $a_-$. Apply the rule to the three coordinate vectors scaled to have $M=1$. The largest resulting upper bound on $E$ suffices for $C$ by positivity and linearity. All steps round outward on the grid of spacing $1/(588\cdot10^{14})$. The program reuses the three columns propagated up to zero for rectangles with the same $a_-$. It verifies the exponential inequality in (P2) with a degree-40 Taylor sum from below at a positive argument.

#### Controlling the rest of the period

By the mean-zero property of $p$, $\int(p')^2=\mu\int p^2$ and the periodic Wirtinger inequality, $T\ge 2\pi/\sqrt{\mu}$. Thus $19+2d<\lambda T$ since $19+5\log R<42R$. In particular (P2) gives $\mu T\ge F_0\lambda$. For the next $1/(2b)$ fast time units after $\sigma=12$ we have $w\ge w(12)e^{-1/2}>2$, so $u$ decays at least at rate one. This time exceeds $d$ and suffices for $x$ to fall below $r$ since

$$
\log(10^{-5}\lambda^3/r)\le 3\log(R/\mu)< 7R/(2\mu)=1/(2b).
$$

The crest lies in $(0,12)$ by the signs of $1-w$ and the single-crest property. Outside the pulse the part with $x>r$ therefore lies in the decaying and growing tails just estimated. Returning to time $t$ gives

$$
10\int_{\text{outside pulse},\ x>r} x\,dt
\le10\lambda^2\left(\frac{0.01e^{-q_*(7+d)}}{q_*}+10^{-5}e^{-d}\right)<0.02,
\tag{P3}
$$

using $e^{6.3}>500$ and $R^2e^{-q_*d}\le1$.

### C6. A uniform bound on the two transverse multipliers

In coordinates $(\log x,p,y)$ the variational matrix has rows $(0,1,0),(0,-\mu,-1),(x,0,-1)$. The minors of two variational columns in rows $12,13,23$, with the last two negated, solve

$$
G_1'=-\mu G_1+G_2,\quad G_2'=-G_2+G_3,\quad
G_3'=-(1+\mu)G_3+xG_1 .
$$

Primes denote differentiation in $t$. The period matrix is strictly positive by variation of constants around the three positive links. Its eigenvalues are pairwise products of the original multipliers, by triangularization over the complex numbers and passage to the exterior square. Since the tangent multiplier is one, the Perron eigenvalue $\rho$ bounds the absolute values of both transverse multipliers. Use a positive solution satisfying $G(t+T)=\rho G(t)$.

Set $\nu=0.9\mu,\ \alpha=1/(1-\nu),\ \beta=\alpha/(1+\mu-\nu)$. Both weights lie in $[1,B]$ since $\mu=b/a\le1$, $\mu\le b_+/a_-$ when $a_->0$, and $(1-0.9\mu)(1+0.1\mu)\le1$. Write $H=e^{\nu t}G$ and $L_*=H_1+\alpha H_2+\beta H_3$. Outside the pulse

$$
L_*'=(\beta x-\mu+\nu)H_1\le 10 x\mathbf{1}_{x>r} L_* .
$$

On the pulse set $Z=(H_1,H_2/\lambda,H_3/\lambda^2)$. In fast time the diagonal entries are $-(\mu-\nu)/\lambda,-(1-\nu)/\lambda,-(1+\mu-\nu)/\lambda$. The linear system of Section C5 dominates this one entrywise, including the third diagonal entry since $(1+\mu-\nu)/\lambda\ge a_-$, and both systems have nonnegative off-diagonal entries. Thus (P2) applies by comparison. At pulse entry $M(Z)\le L_*$ and at exit $L_*\le R^2 E(Z)$. The two extensions of duration $d$ on either side of $[-7,12]$ have $u\le10^{-4}$ by the tail bounds. Direct substitution gives $\dot M\le M/7$ on the first extension and $\dot E\le E/7$ on the second, since $49 B\cdot10^{-4}<1/7$. Combining (P2) and (P3) over one period gives

$$
\begin{aligned}
\log\rho &\le -\nu T+\log C+2\log R+2d/7+0.02\\
&\le -6.3 F_0 R+\log C+3\log R+0.02<-0.7.
\end{aligned}
$$

The second line decreases on $R\ge R_0\ge1$ and its value at $R_0$ is less than $-0.7$ by (P2). Hence $\rho<e^{-0.7}<1/2$.

### C7. From stability to uniqueness

[Smith's Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204) applies since $\lambda>1+\mu$. In his notation the variables are $(x/\mu,V,y/\mu)$ with parameters $k_{\rm Smith}=\lambda$, $k_3=\mu$, $k_5=1$ (equivalently, his equations follow by substituting these variables directly). Every point of the open positive orthant outside the one-dimensional stable manifold of the equilibrium converges to a cycle. This complement is nonempty and path connected. Indeed for an endpoint outside the manifold, the possible other ends of segments meeting it lie on rays through the manifold. These have volume zero, being covered by countably many Lipschitz images of bounded rectangles, using compact smooth arcs of the manifold and bounded radial parameters. For two given endpoints choose a common intermediate point outside both null sets. The two segments remain in the convex orthant. By local Poincaré stability and continuity of the flow, every cycle has an open basin. These disjoint basins cover that connected complement, so exactly one cycle occurs. With $a$ denoting the larger original filter rate as in C1, periodic orbits correspond back to the original concentrations because $(D+\kappa_3/a)V$ solves a stable filter with positive input $x$, hence is positive on every such orbit.

## D. Rates within a factor of two through normalized gain 2.75

Put $a_0=S/2$, $K=k/a_0$, $c=\kappa_3\kappa_5/a_0^2$, $r=\sqrt c$. In this section assume

$$
8/9\le c\le1,\qquad 1/28\le d=K-2\le D=3/4.
$$

Part A reaches $d=c/(10+16c)\ge4/109>1/28$ here. To cover unequal rates we measure frequency and the logarithmic derivative of a positive solution of the system on minors in units of $r$. This keeps the energy identity and its cutoff between the first and second harmonics independent of the rates. A free imaginary coefficient on the first harmonic sharpens the resulting inequality.

### D1. Tangent and adjoint

Let $\alpha,\beta$ be the larger and smaller of $\kappa_3/a_0,\kappa_5/a_0$, so $\alpha+\beta=2$, $\alpha\beta=c$. Use time $t=a_0t_{\rm original}$, $x=\kappa_2\kappa_4\kappa_5 X/(c a_0^3)$, $V=\kappa_2 Y/a_0$, $y=V'+\beta V$ and $p=K-V$. Then

$$
x'=px,\qquad y'=cx-\alpha y,\qquad V'=y-\beta V.
$$

In time $\alpha t$ the variables $(cx/\alpha^3,y/\alpha^2,V/\alpha)$ have the C1 equations with $\lambda=K/\alpha$, $\mu=\beta/\alpha$. Fix any nonconstant positive cycle of least period $T$ and write $\langle\cdot\rangle$ for period averages. By C1, $p$ has exactly two transverse zeros per period. Moreover,

$$
p''+2p'+cp=c(K-x),\quad p'''+2p''+cp'+cxp=0,\quad
c\langle p^2\rangle=\langle(p')^2\rangle.
$$

Suppose a transverse multiplier has modulus at least one. As in C6, the signed minors in $(\log x,p,y)$ satisfy

$$
G_1'=-\beta G_1+G_2,\quad G_2'=-\alpha G_2+G_3,\quad G_3'=-2G_3+cxG_1.
$$

Their system has a strictly positive solution of multiplier $\rho\ge1$. Its first coordinate $W$ satisfies $(\partial_t^2+2\partial_t+c)(\partial_t+2)W=cxW$. Thus $q=W'/W>-\beta$ is periodic with $\langle q\rangle\ge0$. Set $Q=q/r>-1$ and use dots for differentiation in $\tau=rt$. Expanding the equation for $W$ gives

$$
\begin{aligned}
x-2&=r\ddot Q+4\dot Q+(r+4/r)Q+\tfrac32 r\,\tfrac{d}{d\tau}(Q^2)+(4+rQ)Q^2,\\
d&=(r+4/r)\langle Q\rangle+\langle(4+rQ)Q^2\rangle .
\end{aligned}
\tag{D1}
$$

The function $z=e^{2t}W$ solves $z'''-2z''+cz'-cxz=0$. Differentiating $zp''+(2z-z')p'+(z''-2z'+cz)p$ gives zero. Its multiplier $e^{2T}\rho$ exceeds one, so this constant vanishes. Dividing by $z$ yields

$$
p''-q p'+[c+2q+q^2+q']p=0.
$$

With $U=\dot p+Qp$ we have $\dot p=U-Qp$, $\dot U=2QU-(1+2Q/r+3Q^2)p$. Write $\theta$ for a continuous argument of $(p,-U)$. It increases by $2\pi$ per period since $p$ has exactly two transverse zeros and $\dot\theta=1$ there. Directly,

$$
\dot\theta=F_r(2\theta,Q),\qquad
F_r(s,Q)=1+((1+\cos s)/r+1.5\sin s)Q+1.5(1+\cos s)Q^2.
$$

### D2. A frequency bound

Use $r_0=47/50\le r\le1$. Define $J(s)=1+10^{-5}\sum_{j=1}^6(a_j\cos js+b_j\sin js)$ with the six integer pairs in **phase** in **check_harmonic**. We verify

$$
J(s)F_r(s,Q)+0.17446[(4+rQ)Q^2-D]-1.05586Q>0.6
\tag{D2}
$$

for $Q\ge-1$ and every $s$. The expression is affine in $r$ and $1/r$ treated independently, so the four endpoint combinations suffice. At the nodes $(\cos s,\sin s)=\pm(1-t^2,2t)/(1+t^2)$, $t=i/256$, $-256\le i\le256$, the code checks the cubic inequality with an extra margin $0.0005(1+Q^2)$. Adjacent angles differ by at most $1/128$. Summing absolute coefficients gives $|J|<2$, $|J'|<2$, $|J''|<6$. Also $|F_r|\le6(1+Q^2)$ and $|F_r'|,|F_r''|\le3(1+Q^2)$ for angle derivatives. Hence $|(JF_r)''|\le54(1+Q^2)$. Linear interpolation costs at most this bound times $(1/128)^2/8$, within the margin.

The average of $J(2\theta)\dot\theta$ is the normalized frequency $v=2\pi/(rT)$ by integration. The remaining terms on the left of (D2) average to a nonpositive number by (D1). Thus $v>0.6$. Also $v\le1$ by the energy identity for $p$ and its zero mean.

### D3. Eliminate the higher harmonics

Let $x_j=\langle x e^{-ijv\tau}\rangle$ and define

$$
A_j=\frac1{r(1-j^2v^2)+2ijv},\qquad
g_j=(j^2v^2-1)|A_j|^2,\qquad G=-g_1 .
$$

For $j\ne0$, the Fourier coefficient of $p/r$ is $-A_j x_j$. By Parseval,

$$
\sum_{j\ge2}g_j|x_j|^2=G|x_1|^2 .
$$

Each $g_j$ on the left is positive. Thus $x_1\ne0$ by nonconstancy, and we shift time to make $x_1>0$ real. Put $B_j=A_{-j}+A_{j+1}$. The first harmonic of $\dot x=(p/r)x$, with $x_0=K$, gives

$$
(iv+K A_1)x_1=-\sum_{j\ge1} B_j x_{j+1}\overline{x_j}.
\tag{D3}
$$

All series converge absolutely by smoothness. For $j\ge2$ set

$$
c_j=\frac{|B_j|^2}{g_jg_{j+1}}
=4r^2+\frac{(2j+1)^2v^4r^2+4v^2}{(j^2v^2-1)((j+1)^2v^2-1)}.
$$

These constants increase with $r$ and decrease with $v$ and $j$, as seen by dividing the fraction by $v^4$ or by $j^2(j+1)^2$. Choose $R,T_j>0$ with $T_j+c_j/(4T_{j+1})\le R$ for $j\ge2$, taking $T_j=T_8$ beyond index eight. With $u_j=\sqrt{g_j}|x_j|$, bound each $\sqrt{c_j}u_j u_{j+1}$ by $c_j u_j^2/(4T_{j+1})+T_{j+1}u_{j+1}^2$. The sum for $j\ge2$ is at most $RG x_1^2-T_2 g_2|x_2|^2$.

Multiply (D3) by $E=e+if$ with $|E|\le1$, $e,f\ge0$, take real parts and retain a term $\operatorname{Re}(b_2 x_2)x_1$ from the first summand. Complete the square in $|x_2|$ for the remainder and divide by $x_1$. Since $x_1$ is real, this proves

$$
\operatorname{Re}[E(iv+K A_1)]\le\operatorname{Re}(b_1 x_1+b_2 x_2),\qquad
\operatorname{Re} b_1\ge RG+\frac{|E B_1+b_2|^2}{4 T_2 g_2}.
\tag{D4}
$$

Here the condition on $b_1$ suffices for the inequality and $\operatorname{Im}b_1$ is free.

### D4. Bounds on a closed rectangle

The program covers $[0.6,1]\times[0.94,1]$ in $(v,r)$ by 1,200 rectangles $[l,u]\times[P,Q_*]$ of widths $0.002,0.01$. Denote the midpoints by $m,r_*$ and half-widths by $\delta_v,\delta_r$. Choices in **check** are witnesses. Evaluate $c_j$ at $(l,Q_*)$, check $T_8(R-T_8)\ge c_8/4$, then use $T_j=R-c_j/(4T_{j+1})$. For $G$ use its maximum at $(l,P)$ and for $g_2$ use the lower bound $(4l^2-1)/(Q_*^2(4u^2-1)^2+16u^2)$. Set $b_2=-hE B_1(m,r_*)$, $0\le h\le1$. Then $|E B_1+b_2|$ is bounded by

$$
(1-h)|B_1(m,r_*)|+\frac{3\delta_r}{16l^2}
+\delta_v\left(\frac{2\sqrt{1+u^2}}{P^2(1-l^2)^2+4l^2}
+\frac{4\sqrt{1+4u^2}}{P^2(1-4l^2)^2+16l^2}\right).
$$

Indeed $|\partial_r A_j|\le |1-j^2v^2|/(4j^2v^2)$, and $|\partial_v A_j|=2|j|\sqrt{1+r^2j^2v^2}\,|A_j|^2$ with $|A_j|$ decreasing in $v$. Set $\operatorname{Re}b_1$ using these upper estimates in (D4).

For a lower bound on the left of (D4) take $2n-uf+nd$ where

$$
n=e\operatorname{Re}A_1(u,P)-f\operatorname{Im}A_1(u,Q_*).
$$

Indeed $\operatorname{Re}A_1$ increases with $r$ since $r(1-v^2)<2v$, while $-\operatorname{Im}A_1$ decreases with $r$. Both decrease with $v$, using $r^2(1-v^2)(1+3v^2)-4v^2\le(1-3v^2)(1+v^2)<0$ for the latter.

### D5. An upper bound from the adjoint

Write $D_j=r(1-j^2v^2)+4/r+4ijv$. By (D1), the right side of (D4) is the average of

$$
L(v,r,s,Q)=\operatorname{Re}\sum_{j=1}^2 b_j e^{-ijs}
\left[D_j Q+(4+rQ+1.5ijrv)Q^2\right],\qquad s=v\tau.
$$

Choose $H>0$, $0\le m_1\le5H$ as in the code. The average of $m_1 Q+H(4+rQ)Q^2$ is at most $Hd$ by (D1) since $r+4/r\ge5$. At 128 equally spaced angles starting at zero we bound from above the cubic

$$
L(m,r_*,s,Q)-m_1 Q-H(4+r_*Q)Q^2\qquad (Q\ge-1).
$$

Let $S_*$ be the mean of the node bounds. Use upper bounds $A,B$ for $|b_1|,|b_2|$, and $M=\sqrt{D/3}$. We have $\langle Q^2\rangle\le M^2$, $\langle |Q|\rangle\le M$ and $\langle |Q|^3\rangle\le D/r_0$ by (D1). Replacing $v,r$ by the midpoints in the cubic coefficients, keeping $s=v\tau$, costs at most

$$
\begin{aligned}
\varepsilon_1={}&\delta_v[(5A+12B)M+(A/2+B)D]\\
&+\delta_r[(4.6A+7.6B)M+(A/2+B)D+(A+B+H)D/r_0].
\end{aligned}
$$

Indeed $|\partial_vD_j|\le5,12$ and $|\partial_rD_j|\le4.6,7.6$ respectively for $j=1,2$. Linear interpolation of the node bounds averages to $S_*$. For $e^{-ijs}$ the interpolation error is at most $j^2(2\pi/128)^2/8$. Including angular rounding use $0.00032j^2$. Since $|D_1|\le6.5$, $|D_2|\le10$ and $|4+r_*Q+1.5ijr_*m|\le(1+j/2)(4+r_*Q)$, the angular error can be bounded using the **actual** $r$ as follows. Interpolate the cubic at actual $v,r$ first using the same inequalities there and (D1), then apply the midpoint error above at both adjacent nodes for each $Q$. Including coefficient rounding, the additional average error is at most

$$
\varepsilon_2=0.00032[(6.5A+40B)M+(1.5A+8B)D]+10^{-8}.
$$

On every rectangle the checker verifies

$$
2n-uf+\min_{1/28\le d\le D}(n-H)d>S_*+\varepsilon_1+\varepsilon_2.
$$

This contradicts (D4). Every cycle is therefore strictly transversely stable. Section C7 gives uniqueness.

### D6. Arithmetic details

For a cubic $Aq-Bq^2-Cq^3$ with $C>0$ the routine **upper** checks $q=-1$ and the larger derivative root when applicable. With $\Delta=B^2+3AC>0$ the value at this root is $(2\Delta\sqrt\Delta-3B\Delta+B^3)/(27C^2)$. An upper square root is used. An extra evaluation at a stationary point outside the domain can only increase the bound.

Use the scale $N=10^{12}$. The routine takes integer coefficients at scale $N^2$ and returns an upward-rounded bound at scale $N$. In D2, $A$ rounds up, $B,C$ down at scale $N$ before multiplication by $N$ again. This bounds the cubic from above for nonnegative arguments. On $[-1,0]$ add $2/N$ to cover possible losses from the linear and cubic terms.

In **grid**, five half-angle steps starting at $\cos(\pi/2)$ produce the cosine of $2\pi/128$ within $5/N$ since the half-angle map has derivative below one. The sine from the positive square root is within $200/N$ using the checked lower bound $0.04$. Successive complex multiplications with component rounding give errors below $10^{-7}$ for the first and second harmonics at all 128 nodes. Each step multiplies the previous error by at most $1+10^{-9}$ and adds at most $3\cdot10^{-10}$. This fits the angular allowance above. Each of the three cubic coefficients in D5 also uses at most five scalar coefficients individually rounded down at scale $N$, multiplying numbers of magnitude below two. Their total average error is at most $10(M+M^2+D/r_0)/N<10^{-8}$.

## E. Enclosing the intermediate interval for rates within a factor of two

**Theorem.** For $11/4\le K\le75/8$ and $0\le\eta\le1/9$, the positive cycle is unique and strictly transversely stable. We use the same gain $K$ and normalized time as in D, with $\gamma$ denoting the parameter called $c$ there. Here $y$ is defined using the unit rate to keep the estimates uniform.

Set $a=(\kappa_3+\kappa_5)/2$, $t=a\,t_{\rm original}$,

$$
K=(\kappa_1-\kappa_4)/a,\qquad
\gamma=\kappa_3\kappa_5/a^2,\qquad
\eta=1-\gamma=\left(\frac{\kappa_3-\kappa_5}{\kappa_3+\kappa_5}\right)^2.
$$

We divide $[0,1/9]$ into $n$ equal intervals $[\eta_-,\eta_+]=[i_0/H,(i_0+1)/H]$ with $H=9n$, $0\le i_0<n$. We use $2<K\le75/8$ in the estimates below. For original concentrations $(X,Y,Z)$ set $V=\kappa_2 Y/a$, $x=\kappa_2\kappa_4\kappa_5 X/(a^3\gamma)$ and $y=V'+V$. Thus

$$
x'=(K-V)x,\quad y'=\gamma x+\eta V-y,\quad V'=y-V,\qquad
V''+2V'+\gamma V=\gamma x.
$$

These coordinates are invertible and $y$ is positive on a positive cycle by its filter equation. Fix any such nonconstant cycle with period $T$ minimal. The means of $x,y,V$ are all $K$. The single crest and trough of $x$ follow by C1 since the reverse-time equation for $-\Delta y$ now has right side $\gamma\Delta x-\Delta y+\eta\Delta V$, preserving all the positive links. With $p=K-V$, multiplication of $p''+2p'+\gamma p=\gamma(K-x)$ by $p$ and integration gives $\int(p')^2=\gamma\int p^2$, so $T\ge 2\pi/\sqrt\gamma$ by Wirtinger.

We also have $\min V<2$. Indeed for $u=V'/V$ and $h=\gamma x/V$ we have $h=u'+u^2+2u+\gamma$ and $h'=(K-V-u)h$. As in C2, integrating gives $\int u^3=(K-2)\int u^2$. Thus $\max u>K-2$. Since $V$ is a positive linear filter of $x$ by factorization with rates $1\pm\sqrt{\eta}$, we have $V'\le(\max p)V$. This proves the claim. The same filter gives $V\ge\gamma x/(K^2+2K+\gamma)$ by integrating $x(t-s)\ge x(t)e^{-K s}$ for $s\ge0$. Hence $x<1152$ by evaluation at its crest, where $V=K$. The two filter outputs are bounded by the same constant.

### E1. A common section and a stopping test

Since $\min x\le\min V<2$ and the mean of $x$ is $K>2$, there is a unique rising crossing of $x=2$. Put time zero there. Then $V(0)<K$ and $y(0)<2$. To see the second inequality, $w=V'$ goes from negative to positive on the rising branch and has just one zero there. Indeed $e^{(1+\sqrt\eta)t}(w'+(1-\sqrt\eta)w)$ is strictly increasing by the factored filter equation and $x'>0$, so $e^{(1-\sqrt\eta)t}w$ can only decrease and then increase, or increase throughout. The falling branch gives the opposite pattern. Thus the zero on the rise is the global minimum of $V$. If this is at or before the section, $y=V<2$ at that minimum and the pair stays below 2 up to the section by comparison while $x\le2$. Otherwise $y(0)<V(0)$. If also $y(0)\ge2$, both outputs would stay at least 2 until the crest since $x\ge2$, a contradiction.

Alongside the orbit solve the positive system from $G(0)=(1,1,1)$,

$$
G'_1=-G_1+G_2,\quad G'_2=\eta G_1-G_2+\gamma G_3,\quad G'_3=x G_1-2G_3.
$$

In coordinates $(\log x,p,y)$ this is the system for minors in rows $12,13,23$ of two variational solutions with the last two minors multiplied by $-1,-1/\gamma$ respectively. If at some $0<t<T$ we verify $x(t)<2$ and $\max_i G_i(t)<1$, this proves strict transverse stability. Indeed $x\le2$ on $[t,T]$ by the single-crest property. A constant triple with equal positive components is then an upper solution. Hence $\max_i G_i(T)<1$, bounding the infinity norm of the positive period matrix by its largest row sum. C6 relates this bound to both transverse multipliers. We will either certify this test or exclude the section box for a periodic orbit. This suffices for uniqueness by the connectedness argument of C7 applied in the original positive orthant, using Smith's theorem with filter rates $1\pm\sqrt\eta$ and gain $K$.

### E2. Restricting the section in backward time

Use closed intervals $[l,u]$ for $K$, $[b,c]$ for $V(0)$ and $[y_-,y_+]$ for $y(0)$. Initially $0\le b\le l$ on the common grid, discarding cells entirely above $V(0)<K$. The following comparisons reduce the third interval, initially $[0,u]$. In backward time $s=-t$ define

$$
X=e^{-s}x(-s)/128,\qquad Y=e^{-s}y(-s)/64,\qquad Z=e^{-s}V(-s)/32 .
$$

Then $X'=(32e^s Z-K-1)X$, $Y'=-2\gamma X-\eta Z/2$, $Z'=-2Y$. All three are positive and $X<9$. Consider a proposed bound $R$. The function **back** tests the two hypotheses $y(0)\ge R$ and $y(0)\le R$ separately. Use steps $h=1/64$ up to $s=3$. In the following rules the variables on the right denote one-sided bounds.

* For $y(0)\ge R$, start with upper $X=2/128$, lower $Y=R/64$ and upper $Z=c/32$. Put $a=h(32 e^{s+h} Z-l-1)$. An upper bound $J$ for the new $X$ is $\min(9,X(1+a+a^2))$ if $a\le1$, and 9 otherwise. Indeed $Z$ decreases and $e^a\le 1+a+a^2$ for $-1\le a\le1$ by Taylor's formula or the positive series at 1. The whole-step upper bound is $\max(X,J)$. Use lower $Y_{\rm new}=\max(0,Y-2h(1-\eta_-)\max(X,J)-h\eta_+Z/2)$, then upper $Z_{\rm new}=Z-2hY_{\rm new}$. A negative upper bound excludes the hypothesis.
* For $y(0)\le R$, start with lower $X=2/128$, upper $Y=R/64$ and lower $Z=b/32$. Now $a=h(32e^s\max(0,Z-2hY)-u-1)$ bounds the integrated growth rate from below. Use lower $J=\min(9,X(1+a))$ and whole-step lower $\min(X,J)$, upper $Y_{\rm new}=Y-2h(1-\eta_+)\min(X,J)-h\eta_-\max(0,Z-2hY)/2$ and lower $Z_{\rm new}=\max(0,Z-2hY)$. A negative upper bound again excludes the hypothesis.

In both cases the growth-rate comparison is pointwise with the constant $a/h$, justifying the intermediate extrema. Bisection retains each certified exclusion. Failure to exclude carries no assumption of existence. Empty intersections and boxes with $y_-\ge2$ may be discarded.

The function **boxes** uses nine bisections in each direction and clips the remaining upper endpoint to 2. It divides the retained $y(0)$ interval into equal pieces. Each resulting box covers the entire corresponding $\eta$ interval. The table gives the common mesh for $K,V(0)$ and the number of boxes that go on to forward integration, summed over the $n$ rate intervals. All intervals are closed.

| Gain $K$ | Mesh | Pieces in $y(0)$ | $n$ | Boxes | Completion |
|---|---|---|---|---|---|
| $[11/4,3]$ | $1/64$ | 4 | 12 | 118,664 | E5 |
| $[3,7/2]$ | $1/64$ | 4 | 8 | 170,716 | E5 |
| $[7/2,4]$ | $1/32$ | 4 | 8 | 46,856 | E6 |
| $[4,6]$ | $1/16$ | 2 | 4 | 14,178 | E6 |
| $[6,75/8]$ | $1/8$ | 1 | 2 | 1,968 | E6 |

### E3. Enclosing the forward trajectory

In **pulse** each time step of length $1/32$ uses local time $0\le\tau\le1$. Set $X=x/128$, $Y=y/64$, $V_s=V/32$, $L=K/32$, $W=L-V_s$ and $Q=\log(x/2)$. The equations in $\tau$ are

$$
\dot X=WX,\quad \dot Y=(2X-Y+\eta(V_s/2-2X))/32,\quad
\dot V_s=(2Y-V_s)/32,\quad \dot Q=W .
$$

Use four independent parameters in $[-1,1]$ to describe the initial box by midpoints and half widths, including $\eta=(2i_0+1+\xi)/(2H)$ with $\xi$ the fourth parameter. Represent each state by an affine form in these parameters plus an error of known absolute radius. Let $|A|$ be the sum of the absolute values of all five coefficients, $r(A)$ the sum omitting the constant, and $A^+$ its constant plus $r(A)$. All initial forms are exact.

On each step build polynomials of degree five in $\tau$ with affine coefficients. Start from the current forms. For each $i=0,\ldots,4$ take the coefficient of degree $i$ of the right side, keep its constant and linear terms in the parameters, and divide by $i+1$. This gives the coefficient of degree $i+1$. Write $X_j,W_j,\ldots$ for the resulting coefficients and $\widehat X,\widehat W,\ldots$ for their sums at the new endpoint. The approximation is centered at these new forms on the next step.

Here and below the grid denominator is $D=2^{28}$. Each newly computed coefficient of an affine form is rounded to nearest within $1/(2D)$. The resulting loss in the integrated absolute differential defect is at most $13/D$ per component, since there are five nonconstant time coefficients with five entries each and $\int_0^1 j\tau^{j-1}d\tau=1$. The integrated defects have bounds

$$
\begin{aligned}
S_x&=13/D+\tfrac16\sum_{j+k\ge5}|X_j||W_k|
                  +\left(\sum_j r(X_j)\right)\left(\sum_j r(W_j)\right),\\
S_{y,0}&=13/D+|2X_5-Y_5|/192,\qquad S_v=13/D+|2Y_5-(V_s)_5|/192,\\
S_q&=13/D+|W_5|/6 .
\end{aligned}
$$

Indeed omitted terms of degree at least five in time integrate with factor at most $1/6$. The product of the two sums of radii covers the discarded parameter products in the first equation. The extra terms for $Y$ are included below. In these sums the indices run from 0 through 5.

For the approximate $X$ use the whole-step absolute bound $M=\max(|X_0|,|\widehat X|)+\sum_{j\ge2}|X_j|$. For the approximate $W$ use the upper bound $w$ given by the larger endpoint constant plus $\sum_j r(W_j)+\sum_{j\ge2}|W_j|$. Both follow by subtracting the linear interpolation of the endpoints and using $|\tau^j-\tau|\le1$.

Let $r_x,r_y,r_v,r_q$ be the incoming absolute error bounds. For the perturbation term put $K_j=(V_s)_j-4X_j$. The extra term in $\dot Y$ is $(2i_0+1+\xi)(V_s-4X)/(128H)$. Thus the polynomial recurrence takes the affine part by multiplying $K_j$ by $2i_0+1$ and adding its constant term to the coefficient of the fourth parameter. We use

$$
S_y=S_{y,0}+\frac{1}{128H}\left(\sum_{j=0}^4 r(K_j)+(2i_0+2)|K_5|\right).
$$

The sum bounds the discarded quadratic terms $\xi(K_j-\mathrm{const}(K_j))$. The last term bounds the unretained degree-five contribution.

On any initial subinterval of the step, let $t_x,t_y,t_v$ denote the suprema of absolute errors. In the $Y$ equation the coefficients of $X,V_s$ are $(1-\eta)/16,\eta/64$, bounded above by $1/16,1/512$. By variation of constants in the filter equations,

$$
t_y\le r_y+S_y+t_x/16+t_v/512,\qquad t_v\le r_v+S_v+t_y/16 .
$$

Solving these inequalities gives $t_y\le y_1+16t_x/255$, $t_v\le v_1+t_x/255$, where

$$
y_1=\frac{8192}{8191}\left(r_y+S_y+(r_v+S_v)/512\right),\qquad
v_1=r_v+S_v+y_1/16 .
$$

Indeed $512/8191<16/255$. For the first equation the upper right derivative of the absolute error is at most $(w+t_v)$ times that error plus $M t_v$ and the absolute differential defect. Put $t_x^*=r_x+1/4$ and $v^*=v_1+t_x^*/255$. Up to first contact with $t_x^*$, integrate the inequality, taking suprema and using $t_v\le v^*$ in the coefficient of the first error. This gives

$$
t_x\le\frac{r_x+S_x+M v_1}{1-\max(0,w+v^*)-M/255}.
$$

The denominator is checked positive and the result strictly below $t_x^*$, excluding contact. Now use the filter bounds above with this upper bound for $t_x$. At the endpoint put $d=1-w-t_v>0$ using the upper estimate for $t_v$. Variation of constants, using $e^z\le1/(1-z)$ for $z<1$, gives the new radii

$$
\frac{r_x}{d}+\frac{S_x+M t_v}{\min(1,d)},\qquad
\frac{32r_y}{33}+S_y+t_x/16+t_v/512,\qquad
\frac{32r_v}{33}+S_v+t_y/16,\qquad r_q+S_q+t_v .
$$

### E4. Enclosing the positive system

Use scaled components $(m,n,p)=(G_1/64,G_2/64,G_3/256)$. For an upper bound $a\le6$ on $X$ throughout the step, in particular $a=M+t_x$ in E3, positivity permits the constant comparison operator

$$
(m,n,p)\longmapsto -\tfrac1{16}(m,n,p)+A(m,n,p),\qquad
A(m,n,p)=((m+n)/32,(n+4(1-\eta)p+\eta m)/32,a m).
$$

The function **comp** uses $e^{-1/16}\sum_{j\ge0} A^j/j!$. For each term it applies $A$ to the preceding componentwise upper bound, maximizing the second component over the two endpoints of the $\eta$ interval before dividing by the term index. This works by positivity for each fixed $\eta$. In the norm $\max(|m|,|n|/8,|p|/16)$ the operator $A$ has norm at most $12/32$. Evaluate terms through degree five with upward rounding. The remainder in that norm is at most the norm of the fifth term times $(12/192)/(1-12/224)$. Add the corresponding componentwise bounds before multiplying by the exponential.

### E5. Direct completion

For the lower part of the interval the affine integration continues for at most 256 steps, to time 8. Initially $T>6.25$ is known. At every step starting at or after 6.25 test whether $T$ could occur anywhere on the closed step. Necessary conditions are simultaneous attainment of $x=2$, $V\ge b$ and $y\ge y_-$. A whole-step upper bound $a$ on $X$ is already available. Dropping losses in the filter equations gives whole-step bounds $Y\le Y_{\rm start}^+ +r_y +a/16+4\eta_+/32$ and $V_s\le(V_s)_{\rm start}^+ +r_v+Y_{\rm upper}/16$ with $Y_{\rm upper}$ any such whole-step bound, rounded up. The added term bounds the perturbation's positive input $\eta V_s/64$ since $V_s\le L+\sum_j|W_j|+v^*<8$. The test may use the larger whole-step radii in place of the incoming radii.

Whenever a necessary condition fails, the certified lower bound on $T$ extends past the step. At any such endpoint we can apply E1. We can also exclude a cycle if a point with $x<2$ was followed, still before $T$, by a point with $x>2$. This would contradict the unique rising crossing. Once $x<2$ has been verified at a previous or current endpoint, the two filter tests at the end of E6 also apply because $x\le2$ up to $T$. Entries for which the computation has already terminated can be masked in the subsequent array operations.

### E6. Completion by bounding the tail

For the upper part use the affine construction until $t_0=4<T$, then take at most 224 further steps of length $1/32$. In this paragraph subscripts 0 denote values at $t_0$ in the unscaled coordinates of E1. We verify $x_0<2$ and $V_0\ge y_0$. For $s\ge0$ the filter system without the nonnegative $\gamma x$ input gives a lower bound on $V(t_0+s)$. Multiplying its homogeneous solution by $e^s$ leaves a power series with nonnegative coefficients from the matrix with rows $(0,1),(\eta,0)$ in the order $V,y$. Truncating yields

$$
V(t_0+s)\ge h(s)=e^{-s}[(1+\eta_-s^2/2)V_0+(s+\eta_-s^3/6)y_0].
$$

This lower bound decreases since

$$
e^s h'(s)=(-1+\eta_-s-\eta_-s^2/2)(V_0-y_0)
-[(1-\eta_-)s+\eta_-s^3/6]y_0\le0 .
$$

Write $I_j(s)=1-e^{-s}\sum_{i=0}^j s^i/i!$. Integration gives

$$
\log(x(t_0+s)/2)\le
Q_0+sK-(I_0+\eta_- I_2)V_0-(I_1+\eta_- I_3)y_0 .
$$

The right side is convex in $s$ because its derivative is $K-h(s)$. Thus we can use the larger of the two endpoint bounds from this formula over the entire step. At the first left endpoint we use the direct bound on $x_0$, valid because the right side there is exactly $Q_0$.

For this calculation evaluate the displayed right side as an affine form, retaining the shared parameters and adding the corresponding weighted error radii. Use an upper bound for $e^{-s}$ to bound each $I_j$ from below, clipping at zero when necessary. The resulting weights on $-V_0,-y_0$ are nonnegative lower bounds, sufficient since $V_0,y_0$ are positive. The fixed-point products for the five coefficients of each of the two filter terms are rounded before restoring their factors 32 and 64. The allowance $500/D$ exceeds the total error $5(32+64)/D$. Exponentiation is needed only for a negative upper bound. For $t_0+s\le6.25$ we already have $x\le2$ from E1. On each later step an upper bound strictly below 2 certifies $T$ still lies beyond that step by continuity, since $x(T)=2$. A box still active when this test fails would cause the checker to reject the calculation.

Use the resulting whole-step bound $x\le A$ in E4 and propagate upper bounds on the two filters by comparison with constant input. Here the input to the first filter is $\gamma x+\eta V$. If $x\le A\le2$ and the current upper bounds are $y,V$, use $F=A+\eta_+\max(y,V,2)$. Indeed both outputs stay below that maximum throughout the step by the constant supersolution. For $h=1/32$ the formulas in physical units are

$$
y_{\rm new}=e^{-h}y+(1-e^{-h})F,\qquad
V_{\rm new}=e^{-h}(V+h y)+(1-(1+h)e^{-h})F.
$$

In addition to E1 the following tests exclude return to the initial section. If at a verified time between $t_0$ and $T$ both filter outputs are below $b\ge2$, they stay below $b$ up to $T$ because $x\le2$. More generally write $d=\max(0,l-b)=l-b$ by the grid restriction in E2. If

$$
\max(y(t),V(t))+2/(1+d)^2+\eta_+ b<b ,
$$

let $t+s\le T$ be the first subsequent attainment of $V=b$. On this interval $(\log x)'\ge d$ and $x(t+s)\le2$. The contribution of the input $\gamma x+\eta V$ to $V(t+s)$ is at most $2\int_0^s r e^{-(1+d)r}dr+\eta_+ b\le2/(1+d)^2+\eta_+ b$. The homogeneous contribution is bounded by $\max(y(t),V(t))$, a contradiction.

### E7. Arithmetic details

Array comparisons use integers. Floors and ceilings in the code always round the bounds outward, except for the polynomial coefficients whose rounding errors are included in E3 and E6. Array entries are signed 64-bit integers representing multiples of $1/D$. The initial grid and bisection coordinates scale exactly. The positive exponential constants $e^{k/64}$ for $-4\le k\le192$ are enclosed using exact fractions. For the degree-31 Taylor polynomial add and subtract the absolute value of the last term, sufficient by the geometric tail ratio $3/32$. Check that both bounds lie in a single closed grid interval of width $1/D$. For a variable nonpositive argument, **expo** raises it if necessary to $-128$, divides by 128 rounding up, and uses the degree-four Taylor polynomial on $[-1,0]$ from above. Horner steps round in alternating directions because the argument is nonpositive. Seven upward-rounded squarings finish the upper bound.

For clarity, here is a range check for the fixed-point operations. In addition to the following estimates the program checks bounds during the computation. A raw product of magnitudes less than $128D^2=2^{63}$ is safe.

* In E2, $0\le X\le9$, $0\le Y\le10/64$, $0\le Z\le10/32$ for the clipped comparison variables. Exponential constants are below 21. The growth-factor product uses at most $21(10/32)D^2$. The update of $X$ uses at most $9(1+3.3)D^2$ in the lower estimate and $27D^2$ in the upper one with the argument clipped to 1. Negative upper bounds exclude the hypothesis before clipping.
* In E3 the running sums $\sum|X_j|$ and $\sum|W_j|$ are checked at most 6 before each convolution and after the last one. The raw sum including both copies of the constant term before correction is bounded by $72D^2$, and each absolute convolution or product of radii by $36D^2$. The $Y$ form starts each step with norm at most 4. Its higher coefficients use linear arithmetic and have norm at most 1 by the recurrence, with $H\le108$ and $|(V_s)_j|<7$. Additions for $Q$ involve at most 256 steps, each of norm at most $6+13/D$.
* In the error calculation $r_x,r_y,r_v,S_x<1$, $S_y,S_v<1/32$, $y_1<1.04$ and $v_1,v^*,t_v<1.2$ using $t_x<r_x+1/4$. We have $M\le12$ before the check $M\le6$. Products with $M$ are below $15D^2$ and the numerators of divisions after rescaling are below $18D^2$. Both denominators for the first component exceed $1/5$.
* The inputs to E4 lie between 0 and 3 with $a\le6$. For the three components, the degree-one bounds are $(0.188,0.47,18)$, degree two at most $(0.011,1.133,0.565)$ and each of degrees three through five below $0.04$ componentwise by the recurrence, rounding outward. The first component never exceeds 3 in an individual term, so products with $a$ are at most $18D^2$. The complete sums including the remainder are below 23, hence multiplying by the decay factor is safe.
* In E6 the incoming filter forms have norm at most 4 and their radii at most 2. Filter weights lie in $[0,10/9]$. Products for the affine estimate therefore fit below $5D^2$, with the constants 32 and 64 applied after division. The filter updates start with scaled values in $[0,4]$, and the scaled input is at most $1/64+8/36+1/D<1/4$ including rounding. Products lie below $5D^2$. In E5 and E6 the test involving $(1+d)^{-2}$ uses two successive upward-rounded divisions with rescaled numerators at most $2D^2$.

### E8. Conclusion

All 352,382 boxes pass. Each either excludes a periodic orbit with the prescribed crossing or gives the strict stability bound of E1 for every such orbit. In the latter case the upper bounds on the three components of $G$ at the stopping time are on grids of spacings $64/2^{28}$, $64/2^{28}$ and $256/2^{28}$. Thus both transverse multiplier moduli are at most $1-2^{-22}$ throughout Part E. This is a spectral bound at each cycle. The global basin argument gives the claimed count.
