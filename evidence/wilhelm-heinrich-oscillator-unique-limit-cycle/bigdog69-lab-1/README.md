# Wilhelm–Heinrich uniqueness at all gains for ratios up to 7 or at least 10 million

**Round 6, partial result for [the project question](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle).** Assume positive rates. Set

$$
k=\kappa_1-\kappa_4,\quad S=\kappa_3+\kappa_5,\quad
m=k/S>1,\quad\delta=m-1,\quad p=\kappa_3\kappa_5/S^2,\quad
\lambda=\frac{k}{\max(\kappa_3,\kappa_5)},\quad K=2m .
$$

Write $R$ for the larger of $\kappa_3,\kappa_5$ divided by the smaller, $\mu=1/R$ and $\eta=1-4p$.

**Claim.** There is exactly one nonconstant positive periodic orbit up to time translation, hyperbolic and attracting, if **at least one** of the following holds.

* $1\le R\le7$.
* $R\ge10^7$.
* $0<\delta\le\max\{10^{-4},p/(5+32p)\}$.
* $\lambda\ge7$.

The submitted interval $[1,1]$ applies only to this union. The proof uses the equivalent-argument option in the verification note. Strict transverse stability at **every** possible cycle, Smith's convergence theorem and connectedness give existence and uniqueness. The computer checks the bounds used below. The analytic arguments require review.

**What changed since [Round 5](https://github.com/bigdog69-lab/left-to-solve-biology/tree/49f43038fdebe92ade2d1f78d96ad5fe06fe4b19/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1).** At very unequal rates, H replaces time along a pulse by accumulated mass. It bounds growth and uses a signed integral to prove strict stability. I handles small oscillations and completes the argument at every gain for $R\ge10^7$. Separately J extends the previous $R\le4$ result to $R\le7$. At $m=2$ this covers the example $R=5$ left open in Round 5. The checks for H–J are included in the program.

**A result for every ratio.** Part K proves that at fixed filter ratio all cycles, with gain allowed to vary, form a single smooth curve modulo phase. A first loss of strict stability as the ratio increases from one would require a stationary gain of odd order at least three. This does not exclude two turns of the curve and multiple cycles at the same gain. The count remains open, for instance, at $R=8$, $m=2$.

### Guide to the proof

| Part | Range or role | Main argument |
|---|---|---|
| A | $0<\delta\le p/(5+32p)$ | Fourier estimates and a quartic identity |
| B | $p\le1/1600$, $0<\delta\le10^{-4}$ | Period, energy and fourth moments |
| C | $\lambda\ge7$ | A forced pulse, both transverse multiplier moduli below $1/2$, and the global uniqueness step in C7 |
| D | $\eta\le9/25$, $2+1/32\le K\le11/4$ | Angular and harmonic bounds on the system on minors |
| E | $\eta\le9/25$, $11/4\le K\le45/4$ | Validated section enclosures and return exclusions |
| F | $\mu\le10^{-18}$, $0<\lambda-1-\mu\le1/50$ | Earlier analytic result, with moment and norm estimates reused in I |
| G | All ratios | Asymmetry, strict convexity and two stability criteria |
| H | $\mu\le10^{-7}$, $\lambda\le7$, peak $\ge1/5$ in C1 units | Pulse duration in cumulative mass and a signed moment |
| I | $\mu\le10^{-7}$ | Small peaks and completion using B, C and H |
| J | $9/25\le\eta\le9/16$ | Harmonics, rescaled enclosures and a longer series for the slow response |
| K | All ratios | Continuation through neutral cycles and a necessary degeneracy |

### Coverage and remaining region

A and B overlap since $p/(5+32p)$ increases with $p$ and equals $1/8032$ at $p=1/1600$. For $\eta\le9/25$, A reaches $K=2+(1-\eta)/(10+16(1-\eta))\ge2+8/253>2+1/32$. D ends at $11/4$, where E begins. Since $\lambda=K/(1+\sqrt\eta)$, C applies by $K=56/5<45/4$. Part J gives the joins through $\eta=9/16$. The joins at large $R$ are in I. All shared endpoints are included.

After ordering the filters, let $r=\min(\kappa_3,\kappa_5)/S$. The remaining parameter region is bounded and separated from $r=0$ and $m=1$. It is given by
$$
\frac{1}{10000001}<r<\frac18,\qquad
1+\max\left\{10^{-4},\frac{r(1-r)}{5+32r(1-r)}\right\}<m<7(1-r).
$$

### Rational boxes and replay

In coordinates $(u_3,u_5)=(\kappa_3/k,\kappa_5/k)$, write $t=u_3+u_5$. Then $\delta=1/t-1$, $p=u_3u_5/t^2$, $\lambda=1/\max(u_3,u_5)$. The checker includes endpoint tests for the following closed boxes.

* H and I with B and C cover $[10^{-9},2\cdot10^{-9}]\times[0.49,0.51]$.
* J covers $[1/16,1/12]\times[5/12,7/16]$. Its opposite corners have ratios $1/7$ and $1/5$, both at $m=2$. Another example is $[1/16,3/40]\times[2/5,7/16]$.
* A contains $[0.491,0.493]^2$.
* B contains $[0.00000025,0.0000005]\times[0.999996,0.999997]$.
* C contains $[1/10,1/7]^2$.
* D contains $[0.38,0.40]^2$.
* E contains $[0.24,0.26]^2$, $[1/6,1/5]\times[3/10,1/3]$ and $[1/10,3/25]\times[9/25,2/5]$.
* F contains $[10^{-20},2\cdot10^{-20}]\times[0.981,0.99]$.

Run **python3 -I run.py** with the project's pinned packages. A–D, F, H, I and J1 use integer or rational bounds. The D and J1 replays together cover 28,728 phase inequalities and 10,598 final harmonic rectangles. H covers 571 peak intervals in 1,241,231 integer mesh steps. E and J2–J4 use NumPy binary64 arithmetic with explicit error allowances. The scalar replays at the end resolve 80,847 and 140,712 forward leaves respectively.

The local project runner with Python 3.12, the pinned packages, one CPU and the unshare sandbox completed in 476 seconds with program exit 0. It reproduced $[1,1]$ by exact rational comparison. Supplying the base problem file gave **needs review** (runner exit 3) because there is no machine-readable target. This check does not certify the analytic argument or decide whether the claim answers the question.

### Lean scope

[PR #463](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/463) proposes the full statement. The [companion Lean files](https://github.com/bigdog69-lab/left-to-solve-biology/tree/162aef3fa74fd6162aa3074c7516682bc4742cf9) use that exact statement module. They are separate from this certified-computation submission.

* **Reduction.lean** proves equivalence to a two-parameter problem. In time $S t_{\rm original}$, put $r=\kappa_3/S$, $X=\kappa_2\kappa_4 x/(\kappa_3 S)$, $v=m-\kappa_2 y/S$, $a=v'$. The reduced system is $X'=vX$, $v'=a$, $a'=r(1-r)(m-v-X)-a$, with $X>0$, $v<m$ and $a<r(m-v)$.
* **Ordered.lean** proves that exchanging the filters preserves the reduced problem, including the positivity constraint. In particular **project_iff_ordered** reduces the full proposed type unconditionally to $0<r\le1/2$, $m>1$. A separate **project_iff_gap** takes uniqueness on the listed subdomains as hypotheses and reduces the remaining obligation to the strict inequalities above.
* **Pulse.lean** proves the final signed-moment implication in H4 from the stated analytic estimates and certificate inequalities. It leaves those inputs as hypotheses.

To replay at the companion commit, run the following in the repository.

```sh
lake build 'Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»'
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/Reduction.olean Reduction.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Ordered.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Pulse.lean
(cat Ordered.lean; echo '#print axioms Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.project_iff_ordered'; echo '#print axioms Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.project_iff_gap') | lake env lean --stdin
```

The checked companion theorems use only propext, Classical.choice and Quot.sound. They do not invoke the statement placeholder. The complete uniqueness theorem has not been formalized.

### Related contributions

Part A extends [rahmanyoonus's desk candidate 4757](https://github.com/rahmanyoonus/left-to-solve-biology/tree/a9330ba758bdcd3295c3890a31098b2983f50184/evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/rahmanyoonus-1), independently checked by lucasfreund2-cmd in desk note 4955. Their width $p/100$ is multiplied by $100/(5+32p)$ in A, a factor of at least $100/13$. Part B keeps an explicit positive width even as $p$ tends to zero. Parts B and C build on ideas in sections 11 and 10 of the [large-gain manuscript](https://github.com/ipitchford/wilhelm-heinrich-large-gain), respectively. Part C lowers its sufficient threshold from $1000/\mu$ to $7$, with $\mu=\min(\kappa_3,\kappa_5)/\max(\kappa_3,\kappa_5)$. We give the arguments in full. Other relevant work includes RossRichardson's rate exchange (desk 1050 and 1202), [PR 126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126), [PR 209](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/209), [PR 210](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/210), [PR 355](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/355) and [PR 378](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/378).

For related and parallel submissions see [PR 508](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/508) for the near-onset region, [PR 458](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/458) and [PR 487](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/487) for other approaches to intermediate gains. In [desk note 5566](https://lefttosolve.com/api/desk/board?problem=wilhelm-heinrich-oscillator-unique-limit-cycle&since=0), keiichisince1986-bot describes a Taylor-model calculation starting near equal filters and explicitly identifies the small-$\mu$ regime as a remaining problem. Part H gives a finite-$\mu$ argument in that regime. See also the pulse reference in H. Variables and time conventions are local to each part.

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

## D. Rates within a factor of four through normalized gain 2.75

Put $a_0=S/2$, $K=k/a_0$, $c=\kappa_3\kappa_5/a_0^2$, $r=\sqrt c$. In this section assume

$$
16/25\le c\le1,\qquad 1/32\le d=K-2\le D=3/4.
$$

Part A reaches $d=c/(10+16c)\ge8/253>1/32$ here. To cover unequal rates we measure frequency and the logarithmic derivative of a positive solution of the system on minors in units of $r$. This keeps the energy identity and its cutoff between the first and second harmonics independent of the rates. When $r$ is small we also use the angular velocity to bound the contribution of negative values of that logarithmic derivative to the first two harmonics.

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

### D2. A frequency bound with a correction for negative $Q$

Set $r_0=4/5$. Use the following rows, with $P_0(Q)=\frac52\max(0,-Q-3/10)^2$.

| Range of $r$ | $m_0$ | $v_0$ | $P(Q)$ |
| --- | --- | --- | --- |
| $[0.80,0.82]$ | $0.6$ | $0.5695$ | $P_0(Q)$ |
| $[0.82,0.86]$ | $0.6$ | $0.572$ | $P_0(Q)$ |
| $[0.86,0.94]$ | $1$ | $0.576$ | $0$ |
| $[0.94,1]$ | $1$ | $0.6$ | $0$ |

Indeed $Q>-\beta/r\ge-m_0$ since $\beta/r=r/(1+\sqrt{1-r^2})$ and the upper endpoint of each row satisfies $r(1+m_0^2)\le2m_0$. The integer list for the row in **check_harmonic** consists of successive pairs $(a_j,b_j)$ followed by $10^5g,10^5a_*$, with $g,a_*>0$. Define $J(s)=1+10^{-5}\sum_{j\ge1}(a_j\cos js+b_j\sin js)$ using just those pairs. We verify

$$
J(s)F_r(s,Q)+g[(4+rQ)Q^2-D]-a_*Q-P(Q)>v_0
\tag{D2}
$$

for $Q\ge-m_0$ and every $s$. The expression is affine in $r$ and $1/r$ treated independently, so the four endpoint combinations suffice. At the nodes $(\cos s,\sin s)=\pm(1-t^2,2t)/(1+t^2)$, $t=i/256$, $-256\le i\le256$, the routine **phase** checks the piecewise cubic inequality with an extra margin $0.0007(1+Q^2)$. This gives 16,416 tests across the four rows. Adjacent angles differ by at most $1/128$. Summing absolute coefficients gives $|J|<3$, $|J'|<3$, $|J''|<9$. Also $|F_r|\le6(1+Q^2)$ and $|F_r'|,|F_r''|\le3(1+Q^2)$ for angle derivatives. Hence $|(JF_r)''|\le81(1+Q^2)$. Linear interpolation costs at most this bound times $(1/128)^2/8$, within the margin.

The average of $J(2\theta)\dot\theta$ is the normalized frequency $v=2\pi/(rT)$ by integration. By (D1) and $\langle Q\rangle\ge0$, the terms multiplied by $g,a_*$ have nonpositive mean. Thus

$$
v>v_0+\langle P(Q)\rangle .
$$

Also $v\le1$ by the energy identity for $p$ and its zero mean. Near the lower frequency bound this leaves little room for $Q$ to go far below $-3/10$ in the first two rows. We use this additional information in D5.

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

For each row the program covers $[v_0,1]$ times the indicated $r$ interval by closed rectangles $[l,u]\times[P,Q_*]$. Starting at the lower endpoints it takes steps $0.002,0.01$ in $v,r$, clipping the last step. If the final inequality in D5 needs a finer rectangle, **cover** bisects both coordinates and checks all four children. The depth is limited to five subdivisions and the checker counts 7,568 final rectangles. Denote the midpoints by $m,r_*$ and half-widths by $\delta_v,\delta_r$. Choices in **check** are witnesses. Evaluate $c_j$ at $(l,Q_*)$, check $T_8(R-T_8)\ge c_8/4$, then use $T_j=R-c_j/(4T_{j+1})$. For $G$ use its maximum at $(l,P)$ and for $g_2$ use the lower bound $(4l^2-1)/(Q_*^2(4u^2-1)^2+16u^2)$. Set $b_2=-hE B_1(m,r_*)$, $0\le h\le1$. Then $|E B_1+b_2|$ is bounded by

$$
(1-h)|B_1(m,r_*)|+\frac{3\delta_r}{16l^2}
+\delta_v\left(\frac{2\sqrt{1+u^2}}{P^2(1-l^2)^2+4l^2}
+\frac{4\sqrt{1+4u^2}}{P^2(1-4l^2)^2+16l^2}\right).
$$

Indeed $|\partial_r A_j|\le |1-j^2v^2|/(4j^2v^2)$, and $|\partial_v A_j|=2|j|\sqrt{1+r^2j^2v^2}\,|A_j|^2$ with $|A_j|$ decreasing in $v$. Set $\operatorname{Re}b_1$ using these upper estimates in (D4).

For a lower bound on the left of (D4) take $2n-uf+nd$ where

$$
n=e\operatorname{Re}A_1(u,P)+f\min_{w\in\{l,u\}}\big[-\operatorname{Im}A_1(w,Q_*)\big].
$$

Indeed $\operatorname{Re}A_1$ increases with $r$ since $r(1-v^2)<2v$, while $-\operatorname{Im}A_1$ decreases with $r$. The real part decreases with $v$. The $v$ derivative of $-\operatorname{Im}A_1$ has the sign of $r^2(1-v^2)(1+3v^2)-4v^2$, strictly decreasing as a function of $v^2$. Thus its minimum value on the interval is attained at an endpoint.

### D5. An upper bound from the adjoint

Write $D_j=r(1-j^2v^2)+4/r+4ijv$. By (D1), the right side of (D4) is the average of

$$
L(v,r,s,Q)=\operatorname{Re}\sum_{j=1}^2 b_j e^{-ijs}
\left[D_j Q+(4+rQ+1.5ijrv)Q^2\right],\qquad s=v\tau.
$$

Choose $H>0$, $0\le m_1\le5H$ as in the code. The average of $m_1 Q+H(4+rQ)Q^2$ is at most $Hd$ by (D1) since $r+4/r\ge5$. Take $\lambda=11/5$ if $m_0=0.6$ and $m<0.596$, and $\lambda=0$ otherwise. At 128 equally spaced angles starting at zero we bound from above the piecewise cubic

$$
L(m,r_*,s,Q)-m_1 Q-H(4+r_*Q)Q^2-\lambda P(Q)\qquad (Q\ge-m_0).
$$

Let $S_*$ be the mean of the node bounds. Use upper bounds $A,B$ for $|b_1|,|b_2|$, and $M=\sqrt{D/3}$. We have $\langle Q^2\rangle\le M^2$, $\langle |Q|\rangle\le M$ and $\langle |Q|^3\rangle\le D/r_0$ by (D1). Replacing $v,r$ by the midpoints in the cubic coefficients, keeping $s=v\tau$, costs at most

$$
\begin{aligned}
\varepsilon_1={}&\delta_v[(5A+12B)M+(A/2+B)D]\\
&+\delta_r[(6.25A+9.25B)M+(A/2+B)D+(A+B+H)D/r_0].
\end{aligned}
$$

Indeed $|\partial_vD_j|\le5,12$ and $|\partial_rD_j|\le6.25,9.25$ respectively for $j=1,2$. Linear interpolation of the node bounds averages to $S_*$. For $e^{-ijs}$ the interpolation error is at most $j^2(2\pi/128)^2/8$. Including angular rounding use $0.00032j^2$. Since $|D_1|\le7$, $|D_2|\le10$ and $|4+r_*Q+1.5ijr_*m|\le(1+j/2)(4+r_*Q)$, the angular error can be bounded using the **actual** $r$ as follows. Interpolate the cubic at actual $v,r$ first using the same inequalities there and (D1), then apply the midpoint error above at both adjacent nodes for each $Q$. Including coefficient rounding, the additional average error is at most

$$
\varepsilon_2=0.00032[(7A+40B)M+(1.5A+8B)D]+10^{-8}.
$$

By (D2), $\lambda\langle P(Q)\rangle\le\lambda(u-v_0)$. On every final rectangle the checker verifies

$$
2n-uf+\min_{1/32\le d\le D}(n-H)d>S_*+\varepsilon_1+\varepsilon_2+\lambda(u-v_0)+10^{-5}.
$$

This contradicts (D4). Every cycle is therefore strictly transversely stable. Section C7 gives uniqueness.

### D6. Arithmetic details

For a cubic $Aq-Bq^2-Cq^3$ with $C>0$ the routine **cubic** checks the finite endpoints and the larger derivative root when applicable. With $\Delta=B^2+3AC>0$ the value at this root is $(2\Delta\sqrt\Delta-3B\Delta+B^3)/(27C^2)$. For integer coefficients, $h=\lfloor\sqrt\Delta\rfloor+1$ bounds the square root from above. Use $[h-1,h]$ for the root inclusion test and $h$ for the upper value. An extra evaluation at a stationary point outside the domain can only increase the bound.

Use the scale $N=10^{12}$. The routine takes integer coefficients at scale $N^2$ and returns an upward-rounded bound at scale $N$. The wrapper **upper** splits the domain at $-3/10$ when the correction is active. It subtracts a multiple of $\max(0,-q-3/10)^2$, with multiplier $-5/2$ in D2 (maximizing the negative of the variable terms) and $5\lambda/2$ in D5. The coefficient and constant adjustments are exact since each scaled multiplier is divisible by $100N$. In D2, $A$ rounds up, $B,C$ down at scale $N$ before multiplication by $N$ again. This bounds the cubic from above for nonnegative arguments. On $[-1,0]$ add $2/N$ to cover possible losses from the linear and cubic terms.

In **grid**, five half-angle steps starting at $\cos(\pi/2)$ produce the cosine of $2\pi/128$ within $5/N$ since the half-angle map has derivative below one. The sine from the positive square root is within $200/N$ using the checked lower bound $0.04$. Successive complex multiplications with component rounding give errors below $10^{-7}$ for the first and second harmonics at all 128 nodes. Each step multiplies the previous error by at most $1+10^{-9}$ and adds at most $3\cdot10^{-10}$. This fits the angular allowance above. The checker confirms both rounded vectors have norm at most one, so the midpoint estimate applies at the rounded nodes. Each of the three cubic coefficients in D5 also uses at most five scalar coefficients individually rounded down at scale $N$, multiplying numbers of magnitude below two. Their total average error is at most $10(M+M^2+D/r_0)/N<10^{-8}$.



## E. Enclosing the intermediate interval for rates within a factor of four

**Theorem.** For $11/4\le K\le45/4$ and $0\le\eta\le9/25$, the positive cycle is unique and strictly transversely stable. We use the same gain $K$ and normalized time as in D, with $\gamma$ denoting the parameter called $c$ there. Here $y$ is defined using the unit rate to keep the estimates uniform.

Set $a=(\kappa_3+\kappa_5)/2$, $t=a\,t_{\rm original}$,

$$
K=(\kappa_1-\kappa_4)/a,\qquad
\gamma=\kappa_3\kappa_5/a^2,\qquad
\eta=1-\gamma=\left(\frac{\kappa_3-\kappa_5}{\kappa_3+\kappa_5}\right)^2.
$$

We cover $[0,9/25]$ by dyadic intervals $[e,f]$ up to $47/128$ and put $g=1-e$. For the enclosure it suffices to use $\gamma\le g$ and $\eta\le f$. We use $2<K\le45/4$ in the estimates below. For original concentrations $(X,Y,Z)$ set $V=\kappa_2 Y/a$, $x=\kappa_2\kappa_4\kappa_5 X/(a^3\gamma)$ and $y=V'+V$. Thus

$$
x'=(K-V)x,\quad y'=\gamma x+\eta V-y,\quad V'=y-V,\qquad
V''+2V'+\gamma V=\gamma x.
$$

These coordinates are invertible and $y$ is positive on a positive cycle by its filter equation. Fix any such nonconstant cycle with period $T$ minimal. The means of $x,y,V$ are all $K$. The single crest and trough of $x$ follow by C1 since the reverse-time equation for $-\Delta y$ now has right side $\gamma\Delta x-\Delta y+\eta\Delta V$, preserving all the positive links. With $p=K-V$, multiplication of $p''+2p'+\gamma p=\gamma(K-x)$ by $p$ and integration gives $\int(p')^2=\gamma\int p^2$, so $T\ge 2\pi/\sqrt\gamma$ by Wirtinger.

We also have $\min V<2$. Indeed for $u=V'/V$ and $h=\gamma x/V$ we have $h=u'+u^2+2u+\gamma$ and $h'=(K-V-u)h$. As in C2, integrating gives $\int u^3=(K-2)\int u^2$. Thus $\max u>K-2$. Since $V$ is a positive linear filter of $x$ by factorization with rates $1\pm\sqrt{\eta}$, we have $V'\le(\max p)V$. This proves the claim. The same filter gives $V\ge\gamma x/(K^2+2K+\gamma)$ by integrating $x(t-s)\ge x(t)e^{-K s}$ for $s\ge0$. Hence $x<2688$ by evaluation at its crest, where $V=K$. The two filter outputs are bounded by the same constant. Indeed $(45/4)(1+45/4)^2(128/81)<2688$.

### E1. A common section and a stopping test

Since $\min x\le\min V<2$ and the mean of $x$ is $K>2$, there is a unique rising crossing of $x=2$. Put time zero there. Then $V(0)<K$ and $y(0)<2$. To see the second inequality, $w=V'$ goes from negative to positive on the rising branch and has just one zero there. Indeed $e^{(1+\sqrt\eta)t}(w'+(1-\sqrt\eta)w)$ is strictly increasing by the factored filter equation and $x'>0$, so $e^{(1-\sqrt\eta)t}w$ can only decrease and then increase, or increase throughout. The falling branch gives the opposite pattern. Thus the zero on the rise is the global minimum of $V$. If this is at or before the section, $y=V<2$ at that minimum and the pair stays below 2 up to the section by comparison while $x\le2$. Otherwise $y(0)<V(0)$. If also $y(0)\ge2$, both outputs would stay at least 2 until the crest since $x\ge2$, a contradiction.

Alongside the orbit solve the positive system from $G(0)=(1,1,1)$,

$$
G'_1=-G_1+G_2,\quad G'_2=\eta G_1-G_2+\gamma G_3,\quad G'_3=x G_1-2G_3.
$$

In coordinates $(\log x,p,y)$ this is the system for minors in rows $12,13,23$ of two variational solutions with the last two minors multiplied by $-1,-1/\gamma$ respectively. If at some $0<t<T$ we verify $x(t)<2$ and $\max_i G_i(t)<1$, this proves strict transverse stability. Indeed $x\le2$ on $[t,T]$ by the single-crest property. A constant triple with equal positive components is then an upper solution. Hence $\max_i G_i(T)<1$, bounding the infinity norm of the positive period matrix by its largest row sum. C6 relates this bound to both transverse multipliers. We will either certify this test or exclude the section box for a periodic orbit. This suffices for uniqueness by the connectedness argument of C7 applied in the original positive orthant, using Smith's theorem with filter rates $1\pm\sqrt\eta$ and gain $K$.

### E2. Restricting the section in backward time

Use closed intervals $[l,u]$ for $K$, $[b,c]$ for $V(0)$ and $[y_-,y_+]$ for $y(0)$. Initially $0\le b\le l$ on the common grid, discarding cells entirely above $V(0)<K$. The following comparisons reduce the third interval, initially $[0,2]$ by E1. In backward time $s=-t$ define

$$
X=e^{-s}x(-s)/128,\qquad Y=e^{-s}y(-s)/64,\qquad Z=e^{-s}V(-s)/32 .
$$

Then $X'=(32e^s Z-K-1)X$, $Y'=-2\gamma X-\eta Z/2$, $Z'=-2Y$. All three are positive and $X<21$. Consider a proposed bound $R$. Here $e$ as the base of an exponential denotes Euler's number. In interval endpoints and subscripts $e$ denotes the lower bound on $\eta$. The function **back** tests the two hypotheses $y(0)\ge R$ and $y(0)\le R$ separately. Use steps $h=1/64$ up to $s=3$. In the following rules the variables on the right denote one-sided bounds.

* For $y(0)\ge R$, start with upper $X=2/128$, lower $Y=R/64$ and upper $Z=c/32$. Put $a=h(32 e^{s+h} Z-l-1)$. An upper bound $J$ for the new $X$ is $\min(21,X(1+a+a^2))$ if $a\le1$, and 21 otherwise. Indeed $Z$ decreases and $e^a\le 1+a+a^2$ for $-1\le a\le1$ by Taylor's formula or the positive series at 1. The whole-step upper bound is $\max(X,J)$. Use lower $Y_{\rm new}=\max(0,Y-h\max_{\xi=e,f}(2(1-\xi)\max(X,J)+\xi Z/2))$, then upper $Z_{\rm new}=Z-2hY_{\rm new}$. A negative upper bound excludes the hypothesis.
* For $y(0)\le R$, start with lower $X=2/128$, upper $Y=R/64$ and lower $Z=b/32$. Now $a=h(32e^s\max(0,Z-2hY)-u-1)$ bounds the integrated growth rate from below. Use lower $J=\min(21,X(1+a))$ and whole-step lower $\min(X,J)$, upper $Y_{\rm new}=Y-h\min_{\xi=e,f}(2(1-\xi)\min(X,J)+\xi\max(0,Z-2hY)/2)$ and lower $Z_{\rm new}=\max(0,Z-2hY)$. A negative upper bound again excludes the hypothesis.

In both cases the growth-rate comparison is pointwise with the constant $a/h$, justifying the intermediate extrema. Bisection retains each certified exclusion. Failure to exclude carries no assumption of existence. Empty intersections and boxes with $y_-\ge2$ may be discarded.

The routine **limits** takes nine bisections in each direction. We apply this test at even depths, starting at depth 0, intersecting with all previous bounds. We also discard $b\ge u$, and boxes contradicting either $V(0)\ge 2(1-f)/(u^2+2u+1-e)$ or $y(0)\ge 2(1-f)/(u+1)$. The latter follows by applying the unit-rate filter to $\gamma x$ alone. These extra comparisons include margins of $10^{-7}$ after clearing denominators.

Initial cells have side $1/8$ in both $K$ and $V(0)$. In each row below, start at the left endpoint of the $128\eta$ interval and use width 4, truncating the last panel at the right endpoint. If a forward enclosure fails, bisect the coordinate of largest weighted width, with weights $(1,1,2.5,0.85)$ in the order $V(0),K,\eta,y(0)$, breaking ties in that order. Both children include the midpoint. The computation rejects unresolved boxes at depth 18. Here are the counts from the standalone replay at the end of this document. A leaf in the table is a forward success, including exclusions. The other cells are covered by the backward and initial tests or by their children.

| $K$ | $128\eta$ | Forward attempts | Successful leaves | Greatest successful depth |
|---|---|---:|---:|---:|
| $[11/4,7/2]$ | $[0,14]$ | 14,781 | 7,662 | 8 |
| $[11/4,7/2]$ | $[14,30]$ | 18,410 | 9,489 | 8 |
| $[11/4,7/2]$ | $[30,42]$ | 17,056 | 8,735 | 8 |
| $[11/4,7/2]$ | $[42,47]$ | 9,006 | 4,644 | 8 |
| $[7/2,9/2]$ | $[0,47]$ | 14,307 | 8,692 | 9 |
| $[9/2,6]$ | $[0,47]$ | 7,074 | 6,597 | 3 |
| $[6,45/4]$ | $[0,47]$ | 35,028 | 35,028 | 0 |

### E3. Enclosing the forward trajectory

In **pulse** each time step of length $1/32$ uses local time $0\le\tau\le1$. Set $X=x/128$, $Y=y/64$, $V_s=V/32$, $L=K/32$, $W=L-V_s$ and $Q=\log(x/2)$. The equations in $\tau$ are

$$
\dot X=WX,\quad \dot Y=(2X-Y+\eta(V_s/2-2X))/32,\quad
\dot V_s=(2Y-V_s)/32,\quad \dot Q=W .
$$

Use four independent parameters in $[-1,1]$ to describe the initial box by midpoints and half widths, including $\eta=E+A\xi$, $E=(e+f)/2$, $A=(f-e)/2$ with $\xi$ the fourth parameter. Represent each state by an affine form in these parameters plus an error of known absolute radius. Let $|A|$ be the sum of the absolute values of all five coefficients, $r(A)$ the sum omitting the constant, and $A^+$ its constant plus $r(A)$. All initial forms are exact.

On each step build polynomials of degree five in $\tau$ with affine coefficients. Start from the current forms. For each $i=0,\ldots,4$ take the coefficient of degree $i$ of the right side, keep its constant and linear terms in the parameters, and divide by $i+1$. This gives the coefficient of degree $i+1$. Write $X_j,W_j,\ldots$ for the resulting coefficients and $\widehat X,\widehat W,\ldots$ for their sums at the new endpoint. The approximation is centered at these new forms on the next step.

Allow $\epsilon=10^{-10}$ per step in each defect for arithmetic, as justified in E7. Use the following integrated absolute differential defects, summing over time indices $0,\ldots,5$. Write $J_j=(V_s)_j-4X_j$.

$$
\begin{aligned}
S_x&=\epsilon+\tfrac16\sum_{j+k\ge5}|X_j||W_k|
 +\left(\sum_j r(X_j)\right)\left(\sum_j r(W_j)\right),\\
S_y&=\epsilon+\tfrac A{64}\sum_{j=0}^4 r(J_j)
 +\tfrac{4|X_5|+2|Y_5|+f(|(V_s)_5|+4|X_5|)}{384},\\
S_v&=\epsilon+(2|Y_5|+|(V_s)_5|)/192,\qquad
S_q=\epsilon+|W_5|/6 .
\end{aligned}
$$

The terms of degree at least five in the differential equations integrate with factor at most $1/6$. The product of the two sums of radii includes all discarded quadratic parameter terms in $WX$. In the equation for $Y$ the $\eta$ term contributes $(E+A\xi)J_j/64$. We retain its affine part, bounding the missing product by $A r(J_j)/64$.

For the approximate $X$ use the whole-step absolute bound $M=\max(|X_0|,|\widehat X|)+\sum_{j\ge2}|X_j|$. For the approximate $W$ use the upper bound $w$ given by the larger endpoint constant plus $\sum_j r(W_j)+\sum_{j\ge2}|W_j|$. Both follow by subtracting the linear interpolation of the endpoints and using $|\tau^j-\tau|\le1$.

Use $\epsilon$ padding for both $M$ and $w$. Write $r_x,r_y,r_v,r_q$ for incoming error radii, and $t_x,t_y,t_v$ for the suprema of absolute errors up to any point of the step. The filter equations give

$$
t_y\le r_y+S_y+gt_x/16+ft_v/64,\qquad
t_v\le r_v+S_v+t_y/16.
$$

Since $1-f/1024>2047/2048$, set

$$
y_1=\frac{2048}{2047}(r_y+S_y+f(r_v+S_v)/64),\qquad
v_1=r_v+S_v+y_1/16.
$$

Then $t_y\le y_1+16gt_x/255$ and $t_v\le v_1+gt_x/255$. The upper right derivative of the absolute error in $X$ is at most $(w+t_v)$ times the error plus $M t_v$ and the absolute differential defect. Up to first contact with $t_x^*=r_x+1/4$, use $v^*=v_1+gt_x^*/255$ in the first coefficient. Integration and rearrangement give

$$
t_x\le\frac{r_x+S_x+M v_1}{1-\max(0,w+v^*)-gM/255}.
$$

Require positive denominator and an upper bound strictly below $t_x^*$, so contact is impossible. Use this bound for $t_x$ in the estimates for $t_y,t_v$. At the endpoint put $d=1-w-t_v>0$. Variation of constants, using $\exp(z)\le1/(1-z)$ for $z<1$, gives the new radii

$$
\frac{r_x}{d}+\frac{S_x+M t_v}{\min(1,d)},\qquad
\frac{32r_y}{33}+S_y+gt_x/16+ft_v/64,\qquad
\frac{32r_v}{33}+S_v+t_y/16,\qquad r_q+S_q+t_v.
$$

Bounds and endpoints are padded as in E7.

### E4. Enclosing the positive system

Use scaled components $(m,n,p)=(G_1/64,G_2/64,G_3/256)$. For an upper bound $a\le10$ on $X$ throughout the step, in particular $a=M+t_x$ in E3, positivity permits the constant comparison operator

$$
(m,n,p)\longmapsto -\tfrac1{16}(m,n,p)+A(m,n,p),\qquad
A(m,n,p)=((m+n)/32,(n+4(1-\eta)p+\eta m)/32,a m).
$$

The function **comp** uses $e^{-1/16}\sum_{j\ge0} A^j/j!$. For each term it applies $A$ to the preceding componentwise upper bound, maximizing the second component over the two endpoints of the $\eta$ interval before dividing by the term index. This works by positivity for each fixed $\eta$. In the norm $\max(|m|,|n|/8,|p|/16)$ the operator $A$ has norm at most $20/32$. Evaluate terms through degree five with the allowances in E7. The remainder in that norm is at most the norm of the fifth term times $(20/192)/(1-20/224)<0.12$. Add the corresponding componentwise bounds before multiplying by the exponential.

### E5. Direct completion

Integrate for at most 400 steps, with the tail alternative E6 after 128. If the step ends at time $j/32$ with $j^2(1-e)<40425<(64\pi)^2$, it ends before $T$ by the period bound. Otherwise, given that the start precedes $T$, exclude $T$ anywhere on the closed step. Necessary conditions are simultaneous attainment of $x=2$, $V\ge b$, $y\ge y_-$. In addition to $a=M+t_x$ bounding $X$ throughout, dropping losses gives whole-step bounds

$$
Y\le Y_{\rm start}^+ +t_y+ga/16+14f/64=:Y_{\rm up},
\qquad V_s\le (V_s)_{\rm start}^+ +t_v+Y_{\rm up}/16.
$$

Indeed $V_s\le L+\sum_j|W_j|+t_v<14$ by the guards in E7. A failed necessary condition extends the lower bound on $T$ past this step. At each verified endpoint we may apply E1, or exclude a crossing above $2$ after a point below $2$ before $T$. Once $x<2$ has been verified, the tests at the end of E6 can also exclude a return.

### E6. Completion by bounding the tail

For $l\ge7/2$ we may use the affine construction until $t_0=4<T$, then take at most 512 further steps of length $1/32$. In this paragraph subscripts 0 denote values at $t_0$ in the unscaled coordinates of E1. We verify $x_0<2$ and $V_0\ge y_0$. For $s\ge0$ the filter system without the nonnegative $\gamma x$ input gives a lower bound on $V(t_0+s)$. Multiplying its homogeneous solution by $\exp(s)$ leaves a power series with nonnegative coefficients from the matrix with rows $(0,1),(\eta,0)$ in the order $V,y$. Truncating yields

$$
V(t_0+s)\ge h(s)=\exp(-s)[(1+es^2/2)V_0+(s+es^3/6)y_0].
$$

This lower bound decreases since

$$
\exp(s) h'(s)=(-1+es-es^2/2)(V_0-y_0)
-[(1-e)s+es^3/6]y_0\le0 .
$$

Write $I_j(s)=1-\exp(-s)\sum_{i=0}^j s^i/i!$. Integration gives

$$
\log(x(t_0+s)/2)\le
Q_0+sK-(I_0+e I_2)V_0-(I_1+e I_3)y_0 .
$$

The right side is convex in $s$ because its derivative is $K-h(s)$. Thus we can use the larger of the two endpoint bounds from this formula over the entire step. At the first left endpoint we use the direct bound on $x_0$, valid because the right side there is exactly $Q_0$.

For this calculation evaluate the displayed right side as an affine form, retaining the shared parameters and adding the corresponding weighted error radii. Use an upper bound for $\exp(-s)$ to bound each $I_j$ from below, clipping at zero when necessary. The resulting weights on $-V_0,-y_0$ are nonnegative lower bounds, sufficient since $V_0,y_0$ are positive. An upper bound on the exponential is computed by clipping the log bound to $[-128,0]$, dividing by 128, using the degree-four Taylor polynomial from above on $[-1,0]$ and squaring seven times. Clipping to zero at the upper end uses $x\le2$ before $T$. Beyond the a priori period bound in E5, require a strict upper bound below $2$ throughout the step to exclude $T$. A nonnegative log bound yields a padded upper bound at least $2$ and cannot pass that test. This preserves the induction even across a step containing the a priori lower bound.

Use the resulting whole-step bound $x\le A_0\le2$ in E4. For current upper bounds $U,B$ on $y,V$ in physical units, both outputs stay below $\max(U,B,2)$ by comparison. With $F_0=g A_0+f\max(U,B,2)$ and $h=1/32$, use the upper bounds

$$
U_{\rm new}=\exp(-h)U+(1-\exp(-h))F_0,\quad
B_{\rm new}=\exp(-h)(B+hU)+(1-(1+h)\exp(-h))F_0.
$$

**Two tests for return.** At any verified endpoint after crossing below $x=2$, suppose $U,B<b$. For $b\ge2$ both outputs stay strictly below $b$ for all finite time to $T$, by comparison, excluding a return. Otherwise put $d=l-b>0$. If $V$ first attains $b$ after another $s$ units before or at $T$, then $x$ at offset $r\in[0,s]$ is at most $2\exp(-d(s-r))$, by $(\log x)'\ge d$. Integrating the two unit-rate filters with input $\gamma x+\eta V$ bounds that final $V$ above by

$$
\exp(-s)(B+sU)+fb I_1(s)+\frac{2g}{(1+d)^2}I_1((1+d)s).
$$

The first two terms are at most $\max(B,U,fb)$. This gives the first exclusion if $\max(B,U,fb)+2g/(1+d)^2<b$. For the second, replace $B$ by $b$ and $U$ by $v=\max(U,fb)$, obtaining a function $H$ with $H(0)=b$. Write $p=b-v>0$, $w=v-fb$, $t=pd$. Then

$$
(1+ds)\exp(s)H'(s)
=(1+ds)(-p-ws+2gs\exp(-ds))
\le -p+(2g-t-w)s-wd s^2.
$$

This is strictly negative when $\max(0,2g-t-w)^2<4tw$, again excluding the return.

### E7. Arithmetic details

For E use IEEE 754 binary64, rounding to nearest, with ordinary separate arithmetic operations. All decision margins below refer to this arithmetic. The scalar replay and the NumPy version use the same estimates. Array masks only retire entries that have already passed or need subdivision. In particular an unsuccessful upper-bound test leads to refinement or rejection. The clipping of denominators in the vectorized code can affect only entries that have already failed a strict denominator guard.

For clarity the rounding budgets are given here in the scaled variables. Write $u_*=2^{-53}$. A primitive operation at exact result $z$ incurs at most $u_*|z|+2^{-1074}$. For sums of signed products we bound the error by the sum of the absolute expanded terms times $nu_* /(1-nu_*)$ for at most $n$ operations on each path, using the triangle inequality also across maxima and absolute values. Subnormal contributions in the bounded local calculations below are below $10^{-280}$. The inputs to each step are the stored bounds and coefficients, so only **local** errors enter these estimates. All box endpoints and their midpoints are exact dyadics including after bisection. The weight 0.85 affects only which axis is split.

* The degree-28 Taylor polynomial for $\exp(i/64)$, $-4\le i\le192$, has error at most $3^{29}/(29!(1-3/30))<10^{-17}$. Horner evaluation costs below $3\cdot10^{-13}$ by the absolute series bound 21 with path length below 100. Thus the stored value plus or minus $\epsilon$ encloses the exponential. In **back**, $0\le X\le21$, $Y<0.04$, $Z<0.36$ up to rejection (even 192 additions of $\epsilon$ preserve the latter two bounds). Hence $|a|<4$, and absolute expanded terms for a single update sum to less than 500, with depth below 40. Each $\epsilon$ adjustment covers this error. In the upper comparison $1+a+a^2$ majorizes the exponential at the *upper* growth bound used, so monotonicity of that polynomial is unnecessary.
* Each accepted step checks $\sum_j|X_j|,\sum_j|W_j|,\sum_j|Y_j|\le11$ in stored arithmetic. The corresponding exact sums for the stored entries are below 12, and that for $V_s$ below 13, allowing fewer than 40 operations along any path. The initial subtraction in $W$ costs less than $4\cdot10^{-15}$ in total. For the retained affine convolution the sum of absolute products over degrees and entries is at most $12^2$, each ordered pair occurring at most once. Fewer than 12 operations per path including division give total integrated coefficient error below $10^{-12}$ even including the $W$ subtraction. Here an error in a degree-$j$ coefficient contributes its own magnitude since $\int_0^1 j\tau^{j-1}d\tau=1$. In the other two recurrences the sums of absolute expanded numerators are below 125 and 38 before division, again giving less than $10^{-12}$. Endpoint summation costs below $10^{-13}$. The sums, radii, products and defect bounds themselves involve absolute sums below 200 with path lengths below 100, costing below $3\cdot10^{-12}$. These losses fit in the $\epsilon$ added to each defect, $M$ and $w$. For $Q$ the sum of absolute entries remains below 5000 even over 400 steps, and only the first 128 steps are used. The five additions per entry per step and the update of $r_q$ cost less than $2\cdot10^{-11}$ per step in total, covered by its $\epsilon$.
* Incoming errors $r_x,r_y,r_v$ and $S_x$ are below 1, $S_y,S_v<0.05$, $M<10$. Thus $y_1<1.07$, $v_1,v^*,t_v<1.2$ on accepted steps since $t_x<1.25$. Both denominators must exceed 0.2 in machine arithmetic. From the displayed expressions, with absolute sums below 32 and at most 16 operations per path, the numerator errors are below $10^{-13}$. Denominator errors are below $10^{-14}$ (the large $w$ term enters only by addition or subtraction). The exact denominators thus exceed 0.199. Even $15\cdot 10^{-14}/0.199^2$ for denominator sensitivity leaves total error below $10^{-11}$ in the divided bounds. Adding $\epsilon$ to the intermediate bounds and endpoint radii suffices, including in the first-contact comparison. The whole-step $V_s$ bound in E5 follows from $L<0.36$, the sum for $W$ below 12 and $t_v<1.2$.
* In E4 the scaled inputs satisfy $M_{\rm in},N_{\rm in}\le16$, $P_{\rm in}\le4$ and $a<10$. Each term has first two entries below 20 and third below 200 by the first step and then the recurrence for $j\ge2$. One application of the recurrence has local error below $2\cdot10^{-14}$ in the weighted norm, using the second numerator's sum below 1200, path length at most 8 and divisor $32j$ followed by weight $1/8$. The third component only needs two operations with weight $1/16$. The exact map has Lipschitz bound $20/(32j)$ in this norm, so each term costs below $6\cdot10^{-14}$ including prior errors. The five terms together cost below $5\cdot10^{-12}$ unweighted. Summing, adding the tail bound with factor 0.12 and using the upper exponential costs less than $2\cdot10^{-11}$ in total, within the final $\epsilon$ per component.
* The upper constant for $\exp(-1/32)$ has excess greater than $9\cdot10^{-11}$, so its successive products through step 512 still bound the respective exponentials above. In $I_j$, $j\le3$, the polynomial is below 900 with fewer than 20 operations on any path. Subtract $10^{-8}$ and clip at zero for a lower bound. The log estimate has sum of absolute terms below 30000 and path length below 40, covered by $10^{-7}$. The fourth-degree Horner estimate costs below $2\cdot10^{-15}$ before squaring, below $4\cdot10^{-13}$ afterwards by seven iterations with derivative at most $2.001$, covered by $\epsilon$ after scaling. The tail filter updates use the appropriate upper and lower exponential endpoints, adding $10^{-8}$, with $U,B<512$ after each update. The first inputs are below 1000 by the affine bounds and subsequent terms below this same limit. Comparisons in **excl** use $10^{-7}$ padding. The second test is needed only when $0\le U,B<b<2$, giving $0\le t<23$ and $0\le w\le2$. The initial filter tests and all return tests with that padding use fewer than 50 operations with absolute expanded sums below $10^5$. Scaled endpoint tests add $\epsilon$ or use a bound already padded by $\epsilon$, more than sufficient for sums of at most five coefficients with the indicated power-of-two scalings.

### E8. Conclusion

The standalone computation resolved 80,847 forward leaves out of 115,662 attempts. Of these leaves, 4,685 passed the direct stability test, 26,022 the direct return exclusion, 6,122 the tail stability test and 44,018 the tail return exclusion. No box remained unresolved. On the stability leaves the stored upper bound on $\max(M_{\rm in},N_{\rm in},4P_{\rm in})$ at termination is strictly below $1/64$. Its binary64 spacing from below is $2^{-59}$, giving both transverse multiplier moduli at most $1-2^{-53}$ after rescaling by 64. This deliberately conservative spectral bound is at each cycle. The global argument of C7 gives the count.


## F. A wider interval for arbitrarily unequal rates

**Theorem.** In the coordinates of C1 let $0<\mu\le10^{-18}$. There is exactly one positive nonconstant cycle up to time shift, and it is hyperbolic and attracting, whenever

$$
0<\Delta:=\lambda-1-\mu\le 1/50 .
$$

In the notation of the introduction $\Delta=(1+\mu)\delta$. In addition, at **any** $\lambda>1+\mu$ in this rate range, every cycle with $\max p\le1/5$ has strictly stable transverse multipliers. The bounds below are elementary and require no integration of trajectories by the checker.

### F1. Peak estimates

Use C1 with $p=\lambda-V$, $k=\mu\lambda$ and $T$ the least period. In this part write

$$
a=\max p,\quad b=-\min p,\quad D=a+b,\quad
X=\max x,\qquad I=\int x=\int y=kT,
$$

where integrals are over one period unless specified otherwise. In particular $a=\lambda P$ in the notation of C1. Assume either $\Delta\le1/50$ or $a\le1/5$. Part B already handles $\Delta\le10^{-4}$ since $\delta=\Delta/(1+\mu)$ and $\sqrt{\mu}/(1+\mu)<1/40$. We can therefore assume $\Delta>10^{-4}$. By C2,

$$
10^{-4}<\Delta<U:=\max u\le a,\qquad u=V'/V=y/V-\mu .
$$

Hence $\lambda<1.201$. The filters give $x\le(1+a)y$ and $y\le(\mu+a)V$ since $x'\le ax$ and $y'\le ay$. At the crest of $x$ we have $V=\lambda$, so $y\le X\le(1+a)(\mu+a)\lambda<4$. On any excursion $V\ge\lambda+1$, we have $x'\le-x$, so the integral of $y$ from entry to the maximum of $V$ is at most the entry value of $y$ plus the integral of $x$, hence below 8. Thus $b<9$ and $V<11$.

For $a\le0.42$ we claim

$$
X\le X_*(a):=\frac{a^2(0.5001+a/3)}{1-a^2/2} . \tag{F1}
$$

Take the interval from a maximum of $p$ to the following crest of $x$. Then $p\ge0$ there by C1. At the start $y=\mu(\lambda-a)$ and $x\ge y$ because $p'=0$ and $p''=-y'\le0$. Write $w=x/y$ and $z=w-1-p$. Initially $z\le0$ and throughout this interval

$$
z'=-wz+y-\mu V,\qquad z\le X
$$

since $w\ge1$ wherever $z\ge0$. Thus $x'=wpy\le(1+p+X)p(\mu V-p')$. The integral of $p$ on the interval is at most $L=\log(10/\mu)$ by the starting bound on $x$ and $X<4$. Integrating gives

$$
X\le(1+a)k+(1+X)a^2/2+a^3/3+(1+a+X)k L .
$$

Here $\mu L<4.4\cdot10^{-17}$ by monotonicity, so the terms involving $k$ total less than $10^{-4}a^2$. This proves (F1).

For $a\le0.2$ we have $X\le0.579 a^2$, so $U\le X/(\lambda-a)<0.029$. The equation $u'=x/V-(1+u)(\mu+u)$ shows that $p\le U$ at a maximum of $u$, since $u''=(p-u)x/V$ there. Hence

$$
X\ge(1+U)(\mu+U)(\lambda-U)\ge U(1-U^2),
\qquad \Delta<0.580 a^2 . \tag{F2}
$$

In particular $a>0.01$ in either case, by $\Delta>10^{-4}$.

### F2. The mass of one excursion

We will use

$$
D\le I\le D+2\cdot10^{-6} . \tag{F3}
$$

For any continuous $f\ge0$ on $[-b,a]$, integrating from a maximum of $p$ to a subsequent minimum within one period gives

$$
\int y f(p)\,dt\ \ge\ \int_{-b}^a f(s)\,ds, \tag{F4}
$$

since $y=\mu V-p'$. This proves the lower bound without any monotonicity assumption on $p$.

For the upper bound split the cycle into the high, low and middle parts $x\ge1.5k$, $x\le0.5k$ and $0.5k\le x\le1.5k$. By C1 the high and low parts are each a single interval if nonempty. By B2 the middle part has length at most $12/\sqrt\mu$. Indeed the middle-region argument there uses only the rate bound $\omega\le1/40$ and $m>1$, with $X_{\mathrm B}=x/[\mu(1+\mu)]$, $m=\lambda/(1+\mu)$ and $s_{\mathrm B}=\sqrt\mu\,t$.

Put $d=10^{-8}$ and again use $L=\log(10/\mu)$. On the high interval the part with $|p|\ge d$ has length at most $2L/d$ by integrating $|(\log x)'|$ on the rise and fall. After the first 10 units of the high interval, $y\ge1.4k$ by $y'=x-y$. While $|p|\le d$ we then have $p'\le-0.3k$, so there can be at most one remaining passage through this band. Consequently the high interval has length at most

$$
H=2L/d+10+8d/\mu .
$$

On the low interval the integral of $x$ where $|p|\ge d$ is at most $k/d$ by integrating $|x'|$. After the first $2L$ units there, $y\le0.5k+4e^{-2L}<0.6k$. Now $p'\ge0.3k$ while $|p|\le d$ and again there is at most one remaining passage. Thus the combined integral of $x$ on the low and middle parts is at most

$$
k/d+0.5 k(2L+8d/\mu)+18 k/\sqrt\mu<10^{-7}.
$$

In particular the high interval is nonempty since $I\ge D>0.01$. The complement has length at least $2L$, since otherwise $I=kT\le k(H+2L)<10^{-6}$. Extend the high interval by $2L$ at its end. At the new endpoint $y\le1.5k+4e^{-2L}<2k$. Since $x=(y-p)'+\mu V$, the integral on the extended interval is at most $D+2k+11\mu(H+2L)$. Adding the bound on the low and middle parts proves (F3).

### F3. Two bounds on the second moment

Put $Y=\int y^2/I$ and $A=\int u^2/(\mu T)$. From C1, $\int p'^2=\mu\int p^2$, $\int x p^2=(1+\mu)\mu\int p^2$, and $y=\mu V-p'$ gives

$$
Y=k+(1+\mu)\mu\int p^2/I=k+\int xp^2/I.
$$

By C2, $\int u^3=\Delta\int u^2$. Apply Cauchy–Schwarz to the positive $v=u+\mu$ in the form $(\int v^2)^2\le\int v\int v^3$. As $\int u=0$, this yields $(A+\mu)^2\le(\Delta+3\mu)A+\mu^2$, or $A\le\Delta+\mu$. Also $\int u^2=\int x/V-\mu T$ from the differential equation for $u$. Expand $1/V=1/\lambda+p/\lambda^2+p^2/(\lambda^2 V)$ and use $\int xp=0$. Hence

$$
\int u^2=\int \frac{xp^2}{\lambda^2 V},\qquad
Y\le k+\lambda(\lambda+b)(\Delta+\mu).
$$

On the other hand $\int yp^2/V=\mu\int p^2$ since the remaining term integrates to zero. By (F4),

$$
Y\ge\frac1I\int_{-b}^a\frac{s^2}{\lambda-s}\,ds
\ge\frac{D}{I}\frac{a^2-ab+b^2}{3(\lambda+b)}
\ge\frac{\max(a,b)^2}{4.0008(\lambda+b)} ,
$$

using $I/D\le1.0002$. If $\Delta\le0.02$, then $\lambda<1.021$, and combining the bounds gives $\max(a,b)/(\lambda+b)<0.287$. Thus $a<0.42$ in both cases.

A sharper estimate follows by Jensen's inequality with weight $s^2$. The weighted mean of $s$ is $3(a^4-b^4)/(4(a^3+b^3))\ge -1.5(b-a)_+$, where the subscript denotes positive part. Therefore

$$
\lambda Y\ge\frac{D}{I}\frac{\lambda(a^2-ab+b^2)}{3(\lambda+1.5(b-a)_+)}
\ge0.333 a^2 . \tag{F5}
$$

For the last inequality, if $b\ge a$, use $a^2-ab+b^2=a^2+a(b-a)+(b-a)^2$ and $\lambda>1.5a$. Otherwise apply (F4) to $f(s)=s+b$ and use $\int yp=-\mu\int p^2<0$. This gives $(a^2-b^2)/2\le b(I-D)$, so $a-b\le 4\cdot10^{-6}<0.0004a$.

### F4. Excluding a nonattracting cycle

Suppose a transverse multiplier has modulus at least one. Use C6's positive Perron solution, with $R=G_2/G_1$, $Z=G_3/G_1$. Then $\int R\ge\mu T$ and

$$
R'=Z-(1-\mu)R-R^2,\qquad Z'=x-(1+R)Z.
$$

The periodic filter $(y-Z)'=-(y-Z)+RZ$ gives $Z\le y$ and $\|Z-y\|\le R_*\|y\|$, where $\|\cdot\|$ is the period $L^2$ norm and $R_*=X/(1-\mu)$ bounds $R$ by its equation at a maximum. Also $\|R\|\le\|y\|/(1-\mu)$ by testing against $R$.

Write $B=(d/dt+1)^{-1}$ on periodic functions. It has operator norm at most one since $\|Bf\|^2+\|(Bf)'\|^2=\|f\|^2$. We have $\|y'\|^2\le\|x'\|^2\le X\int xp^2\le X\|y\|^2$, so $\|By\|\ge\sqrt{1-X}\|y\|$. Comparing $R=B(Z+\mu R-R^2)$ with $By$ gives

$$
\frac{\|R\|}{\|y\|}\ge\sqrt{1-X}-R_*-\frac{\mu+R_*}{1-\mu}
\ge\sqrt{1-X}-2.001X-10^{-12}.
$$

Integrating the equations for $Z,R$ and eliminating $\int R'R$ gives $I=(1-\mu)\int R+\int(2-\mu+R)R^2$. Therefore

$$
\Delta+2\mu\ge(2-\mu)\lambda Y\frac{\|R\|^2}{\|y\|^2}
\ge0.6659\,a^2\left(\sqrt{1-X}-2.001X-10^{-12}\right)^2 .
$$

The bracket is positive on $a\le0.42$ by (F1). Successive substitutions give the following rational bounds, with square roots checkable by squaring.

| Upper bound on $a$ | Upper bound on $X$ | Lower bound on the bracket | Lower bound on $(\Delta+2\mu)/a^2$ |
|---|---|---|---|
| 0.42 | 0.124 | 0.687 | 0.31 |
| 0.26 | 0.0411 | 0.896 | 0.53 |
| 0.20 | 0.02314 | 0.942 | 0.59 |

If $\Delta\le0.02$ the first two rows give $a<0.26$ and then $a<0.20$. In every case the final row contradicts (F2), since $2\mu<10^{-12}a^2$. This proves strict transverse stability in the stated ranges. For the claim covering all cycles at a fixed gain, C7 now gives uniqueness.


## G. A branch asymmetry theorem and a scalar stability test for every rate ratio

This analytic reduction applies to the entire oscillatory parameter region. It does not by itself certify uniqueness outside the regions above.

**Theorem.** On every nonconstant positive periodic orbit, at each level strictly between the minimum and maximum of $X$, the magnitude of the falling velocity of $X$ is strictly greater than the rising velocity. Moreover the slope of the chord between the two accelerations in the velocity–acceleration plane of $\log X$ is strictly increasing with the level. Below we also give an exact integral for the logarithm of the dominant transverse multiplier.

### G1. An affine upper bound for the acceleration

Use Part A1's coordinates and time, with $0<b\le c$, $b+c=1$, $p=bc$ and $m=k/S>1$. Write $y=\log X$, $v=\dot y$, $a=\dot v$ and $f(y)=e^y-m$, with dots denoting time derivatives. Then

$$
\dot a=-a-pv-pf(y),\qquad
\dddot v+\ddot v+p\dot v+pXv=0.
$$

Use **any** positive cycle, of least period $T$. As in A2, let $W$ be the first component of the positive Perron solution for the system on minors, with multiplier $\rho>0$. We impose no assumption on its size. In particular

$$
(\partial_t+1)(\partial_t^2+\partial_t+p)W=pXW,\qquad
q=\dot W/W>-b .
$$

The periodic functions $q$ and $U=p+q+q^2+\dot q$ satisfy $\dot U=pX-(1+q)U$ by the equation for $W$. With $Z=e^tW$, differentiating $Z\ddot v+(Z-\dot Z)\dot v+(\ddot Z-\dot Z+pZ)v$ gives zero. This constant has multiplier $e^T\rho>1$ since $q>-b$. Hence

$$
\ddot v-q\dot v+Uv=0 .
$$

Subtract the reference solution from a distinct phase shift of the same cycle, writing $\Delta$ for these differences. Use $q,U,X$ of the reference solution. Then

$$
H=\Delta a-q\Delta v+U\Delta y,\qquad
\dot H+(1+q)H=-pX(e^{\Delta y}-1-\Delta y).
$$

The right side is nonpositive and is strictly negative somewhere, since a period of $y$ is also a period of the whole state. As $1+q>0$ and $H$ is periodic, the integrating factor formula over one period gives $H<0$ everywhere. This supplies an affine upper bound for the acceleration relative to any chosen phase.

### G2. Comparing the two branches

By the single-crest argument of C1, $y$ has one nondegenerate minimum and one nondegenerate maximum per period. Denote their values by $L,R$. For $L<y<R$ let $v_+=u(y)>0$ and $v_-=-w(y)<0$ be the rising and falling velocities. Define $s,g$ by the two equations

$$
a_+=s u-g,\qquad a_-=-s w-g.
$$

At a common level, G1 applied in both orders gives $q_+<s<q_-$. In particular $s>-b$. Set $P=uw$, $B=u+w$ and $V=u-w$ in this section. A prime now denotes a derivative in $y$. We have $u'=s-g/u$, $w'=-s-g/w$ and $B'/B=-g/P$. Substituting $a=sv-g$ into the equation for $\dot a$ shows that the polynomial

$$
s'v^2+[s(1+s)+p-g']v-(1+s)g+pf
$$

vanishes at both $u$ and $-w$. Matching coefficients, including the case $s'=0$, gives

$$
D=P s'=(1+s)g-pf,\qquad
g'=p+s+s^2+V s'.
$$

The functions $s,g$ extend smoothly to both endpoints. Indeed the solution is analytic and at a nondegenerate extremum one may use a signed square root of the distance in level from the extremum as a local analytic coordinate. This follows by factoring out the square of the distance in time, then applying the inverse function theorem. The two velocities are the values of one analytic function at opposite arguments. Their difference has a simple zero in the signed coordinate, and the acceleration difference is also odd. Thus their ratio $s$ is even analytic. The same holds for $g$ by the symmetric formula $2g=s(v_++v_-)-(a_++a_-)$. In particular $V/P$ stays bounded, $B$ tends to zero, and $D$ tends to zero at both ends.

Differentiate $D$ to get

$$
D'=\frac{g+(1+s)V}{P}D+J,\qquad
J=(1+s)(p+s+s^2)-p e^y .
$$

An integrating factor is $I=B\exp(-\int_{y_*}^y(1+s)V/P)$ for any interior base point $y_*$. Thus $(ID)'=IJ$, $I>0$ inside and $ID=0$ at both ends. Wherever $D\le0$ in the interior,

$$
J'=(1+p+4s+3s^2)s'-p e^y<0 .
$$

Indeed the coefficient of $s'$ is nonnegative at $-b$, where it equals $(1-b)(1-2b)$, and increases thereafter. A negative component of $D$ would give an interval where $ID$ starts and ends at zero but is negative inside. Its derivative would have to be negative somewhere and positive later, contradicting the strict decrease of $J$ on that interval. An interior zero of $D\ge0$ would have $D'=J=0$ and $D''=J'<0$, also impossible. Therefore $s'>0$ throughout.

Finally $((u^2-w^2)/2)'=s B$, and $u^2-w^2$ vanishes at both ends. Since $s$ is strictly increasing and $B>0$, the difference is strictly negative inside. This proves $w>u$. Multiplication by the common $X=e^y$ gives the assertion about $\dot X$.

### G3. A one-dimensional criterion

Choose the two time branches on the same traversal from trough to crest and back to trough. Define

$$
A_+=\frac{(1+q_+)W_+}{u},\qquad
A_-=\frac{(1+q_-)W_-}{w}.
$$

The two equations for $\ddot v$ in G1 give $(U-p)v=(1+q)a+pf$. Differentiating $(1+q)W/v$ in $y$ now yields $pf W/v^3$. Thus $A_+'=pf W_+/u^3$ and $A_-'=pf W_-/w^3$. Consequently

$$
\log\rho=\int_L^R p(e^y-m)
\left(\frac1{(1+q_+)u^2}-\frac1{(1+q_-)w^2}\right)\,dy .
$$

Indeed the integrand is $(\log(A_+/A_-))'$, and the ratio tends to $1/\rho$ at the trough and $1$ at the crest by periodicity of $q$, the multiplier of $W$ and $w/u\to1$. The bracket is strictly positive by G2. At distance $\xi$ from either endpoint, the speeds are of order $\sqrt{\xi}$, $w-u=O(\xi)$ and $q_+-q_-=O(\sqrt{\xi})$, so the integrand is $O(1/\sqrt{\xi})$. In particular if $\rho\ge1$ then $A_+<A_-$ throughout the interior, since their ratio decreases up to $y=\log m$ and then increases. Here $L<\log m<R$ since $\langle X\rangle=m$.

Equivalently put $C=(1+s)B$ and

$$
K_*(y)=\frac1B\left(\frac{w}{(1+q_+)u}-\frac{u}{(1+q_-)w}\right)>0 .
$$

Then $C'=-pf B/P$. In particular $C$ increases from zero to $C_{\max}$ at $\log m$ and decreases back to zero. Write $y_l(z)<\log m<y_r(z)$ for the two solutions of $C(y)=z$. Splitting the integral at $\log m$ and changing variables gives

$$
\log\rho=\int_0^{C_{\max}}\left(K_*(y_r(z))-K_*(y_l(z))\right)\,dz .
$$

This reduces strict stability to a signed comparison of two positive functions on one interval. A negative value for every cycle would imply uniqueness by C7. The branch inequalities alone do not determine the sign of this last integral.


### G4. An equivalent adjoint criterion

A separate identity removes the unknown branch derivatives from the integral test. Write $\partial=\partial_t$ and
$$
\mathcal L=(\partial+1)(\partial^2+\partial+p)-pX.
$$
There exists $G>0$ satisfying $\mathcal L^*G=0$ with $G(t+T)=G(t)/\rho$. In fact, factor the forward equation $\mathcal LW=0$ using the positive variables
$$
W,\quad (\partial+b)W,\quad (\partial+c)(\partial+b)W .
$$
The matrix of this system has diagonal $-b,-c,-1$, entries $1$ just above the diagonal and bottom left entry $pX$. The last variable equals $UW$ and is positive by the periodic equation for $U$. Thus this system has Perron multiplier $\rho$. The adjoint has a positive solution with reciprocal multiplier by taking the positive left Perron vector as terminal data for the backward flow. Denoting its last component by $G$, its second and first components are $(1-\partial)G$ and $(c-\partial)(1-\partial)G$, respectively, giving $\mathcal L^* G=0$.

The functions
$$
r=-\dot G/G,\qquad N=p+r+r^2-\dot r
$$
are periodic and satisfy $r>-b$ and $N>0$. To see this, $(1-\partial)(c-\partial)(b-\partial)G=pXG>0$. One may invert first $1-\partial$ and then $c-\partial$ by integration toward the future, with kernels $e^{-t}$ and $e^{-ct}$ for positive time lags. These integrals converge since $1/\rho<e^{bT}\le e^{cT}$. The two resulting positive functions are $NG$ and $(b+r)G$.

Let $P_0=a^2-v\dot a$. The equation $\dddot v=-\ddot v-p\dot v-pXv$ and $\dot X=Xv$ give
$$
\mathcal L P_0=pXv^2(v^2+v+4a).
$$
For instance $\dot P_0=a\dot a-v\ddot a$, $\ddot P_0=(\dot a)^2-v\dddot a$ before substitution. The concomitant
$$
J=G\ddot P_0+(2G-\dot G)\dot P_0+
(\ddot G-2\dot G+(1+p)G)P_0
$$
satisfies $\dot J=G\mathcal L P_0$. At a trough or crest $t_0$, we have $v=0$ and $\dot a/a=s$ by G2, so
$$
J(t_0)=G(t_0)a(t_0)^2\big[(1+s)(1+s+r)+N\big]>0.
$$
Integrating over one traversal and using $3v^2a=\partial(v^3)$ yields
$$
(\rho^{-1}-1)J(t_0)=\frac p3\int_{t_0}^{t_0+T} XG v^3(3-v+4r)\,dt .
$$
Thus strict positivity of the last integral is equivalent to strict transverse stability. At neutrality the integral must vanish. The identity holds for either extremum as the starting phase.

### G5. Strict convexity of the projected orbit

In fact $P_0$ from G4 is strictly positive at every time. Define
$$
E=-(\ddot a-q\dot a+Ua).
$$
Applying G1's factorization to $a=\dot v$ gives
$$
\dot E+(1+q)E=pXv^2 .
$$
The periodic solution $E$ is strictly positive by integration over one period. Using $\ddot v=q\dot v-Uv$ gives
$$
\frac{d}{dt}\left(\frac{P_0}{W}\right)=\frac{vE}{W}.
$$
This ratio is increasing on the ascent and decreasing on the descent. Both troughs bounding a traversal have $P_0=a^2>0$, so $P_0>0$ everywhere. Hence
$$
u''(y)=-\frac{(P_0)_+}{u^3}<0,\qquad
w''(y)=-\frac{(P_0)_-}{w^3}<0.
$$
In particular both speed profiles are strictly concave. The simple closed projection in $(y,v)$ bounds a strictly convex set, with signed curvature $-P_0/(v^2+a^2)^{3/2}$.

## H. Uniform stability at extreme ratios by integrating in cumulative mass

**Theorem.** In the notation of C1, suppose $0<\mu\le10^{-7}$ and $1+\mu<\lambda\le7$. Every positive periodic orbit with $a=\max p\ge1/5$ has both transverse multipliers strictly inside the unit circle.

The long recovery when a filter is slow makes a direct time integration difficult. Our independent variable on the pulse is the mass of $x$ accumulated since the maximum of $p$, divided by $a$. One mesh in $a$ now handles the entire range of $\lambda$ and $\mu$ in this theorem. The positive system on minors is bounded on this same mass scale. An integral identity then gives the strict inequality required for stability.

For context see the pulse concentration analysis of [PR #355](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/355) and its [sources](https://github.com/zmanian/wh-stability/blob/857199e61a45c4a3fe8084d17870d1272b2e0ec0/paper/pulse.typ). We work at finite $\mu$ throughout and need no assumption about uniqueness or differentiability of a limiting pulse family.

### H1. Pulse mass bounds

Use C1 with $0<\mu\le 10^{-6}$ and $1+\mu<\lambda\le7$. Write $a=\max p\ge1/5$, $b=-\min p$, $D=a+b$, $I=\int x=\mu\lambda T$, $J=I/D$, $L=\log(180/\mu)$. Start at $t_0$ where $p=a$, and let $t_1$ be the next minimum of $p$. Call $[t_0,t_1]$ the inner arc and the remainder the outer arc. Subscripts $0,1$ denote endpoint values. By G5 the strictly convex projection in $(\log x,p)$ has nonzero curvature, so $p$ decreases on the inner arc and increases on the outer arc. Indeed this projection differs from G5 by a positive rescaling and translation. By G2 at the level of the maximum rising speed the falling speed is larger, hence $b>a$. C2 gives $\lambda<a+1+\mu$. Define

$$
E=\frac{\mu}{a}\int_{\rm inner} V,\qquad
F=\frac1a\int_{\rm outer}x .
$$

We prove

$$
E\le\mu(93L+385),\quad F\le75\mu,\quad
0\le J-1\le\mu+(E+F)/2,\quad
\max(x_0/a^2,y_0/a,x_1/a^2)\le39\mu .
$$

In particular for $\mu\le10^{-7}$ we have $E\le0.000244$, $F\le0.0000075$, $J-1\le0.000126$ and the last maximum is at most $0.0000039$. Here $\mu L$ increases and $e^{22}>(27/10)^{22}>180\cdot10^7$.

**Initial bounds.** Put $A=1+a$ and $X=\max x$. The positive filters give $x\le Ay$, $y\le(a+\mu)V$ by integrating $x'\le ax$, then $y'\le ay$, against their kernels. Thus $X\le M:=A(a+\mu)\lambda$ at the crest, and $y\le X$. At the endpoints $y_i=\mu V_i$ and $p''=y-x$, so $x_0\ge y_0$, $x_1\le y_1$. From $p=-a$ on the inner arc to $t_1$, $x'\le-ax$ and the integral of $y$ is at most $X+X/a$. Consequently

$$
D\le2a+X(1+1/a)\le C:=2a+1.002 A^3,\qquad V_1\le B:=1.001+C .
$$

The exact mass balance is $I-D=\mu D+a(E+F)$ by integrating $-p'=y-\mu V$ on the inner arc and $x-y=y'$ on the outer arc. This gives the claimed bound on $J-1$.

For clarity, the following numerical bounds use only $1/5\le a\le7$. Each displayed expression is a sum of nonnegative multiples of integer powers of $a$, hence convex there, so substituting the two endpoints suffices.

$$
\frac{C}{a}\le76,\quad \frac{4C}{3a^2}\le72,\quad \frac{AB}{a^2}\le95,\quad
\frac{4 B(1+a/2)}{3a^2}\le116,\quad\frac{3B}{2a}\le116.
$$

**Outer arc.** Since $p'\le\mu(\lambda-p)$ and $(\log x)'=p$, integrating to the upper endpoint when $p\ge0$ and from the lower endpoint when $p\le0$ gives

$$
x\le x_0 e^{-(a^2-p^2)/(2\mu\lambda)}\quad(p\ge0),\qquad
x\le x_1 e^{-(b^2-p^2)/(2\mu(\lambda+b))}\quad(p\le0).
$$

On the central part $-0.9 b\le p\le0.9 a$ the applicable exponents are at most $-1/(4000\mu)$ since $b\ge a\ge1/5$, $a+\lambda\le14$ and $z^2/(\lambda+z)$ increases for $z>0$. As $x_0,x_1\le529\mu$ and $T=I/(\mu\lambda)$, the central contribution to $F$ is bounded by $529\cdot76 J e^{-1/(4000\mu)}\le\mu J$ by monotonicity of $e^{-1/(4000\mu)}/\mu$ and $e^{250}>2^{250}$. On both end pieces integrate $|x'|$ to obtain

$$
F\le \mu J+\frac{1}{0.9a}\left(\frac{x_0}a+\frac{x_1}b\right)
\le \mu J+\mu\frac{1.001 A+1.001+2a}{0.9a^2}\le \mu(J+73),
$$

using $x_0\le A\mu(\lambda-a)$ and $x_1\le\mu(\lambda+b)$.

**Inner arc.** Put $d_+=3a/4$, $d_-=3a/(4\sqrt A)$ and $d=\min(d_-,2/3)$. First $V_0\ge\lambda e^{-I/\lambda}$ since $V'\ge-\mu V$ and $\mu T=I/\lambda$. On $p\ge d_+$ the duration is at most $(L+I/\lambda)/d_+$ by integrating $p$ and using $x_0\ge\mu V_0$, $3M/(\mu\lambda)\le e^L$. Here $V\le\lambda-d_+$.

For $-d_-\le p\le d_+$ put $h=y-\mu V=-p'$. We have $h\ge a^2/(6A)$ throughout this interval. For $p\ge0$ integrate $x'=px\ge py\ge ph$ from $t_0$, since $x\ge y$ persists up to the crest by $y'=x-y$ and $x'\ge0$. Thus $x\ge(a^2-p^2)/2$. For $p\le0$ write $q=-p$. As long as $x\ge3a^2/16$, $y\ge x/A\ge10\mu V$ since $\mu AV_1/a^2\le95\mu$. Hence $h\ge0.9y$, so

$$
\frac{dx}{dq}=-\frac{qx}{h}\ge-\frac{10}{9}Aq,\qquad
x\ge a^2/2-(5/9)Aq^2\ge3a^2/16
$$

for $0\le q\le d_-$. The last bound is strict before $d_-$, closing the continuation argument. The lower bound on $h$ now follows on both sides. The duration is at most $9A/a$ and $V\le1.001+1.75a$.

From $p=-d_-$ to $t_1$ use elapsed time $s$ and $x\le X e^{-ds}$. The filter $y'=x-y$ gives $y\le X e^{-ds}/(1-d)\le3X e^{-ds}$. Since $y_1=\mu V_1\ge\mu\lambda$, the duration is at most $L/d$.

Combining gives
$$
E\le\mu\left[
\left(\frac{\lambda-d_+}{ad_+}+\frac{V_1}{ad}\right)L+
\frac{4D}{3a^2}J+\frac{9A(1.001+1.75a)}{a^2}\right]
\le\mu(152L+72J+365).
$$
Here $\sqrt A\le1+a/2$ and $(\lambda-d_+)/(ad_+)\le36$. Thus $J-1\le\mu(220+76L+37J)$. Using $\mu L\le20\cdot10^{-6}$ from $(27/10)^{20}>180\cdot10^6$ gives $J<1.002$, proving the bound on $F$.

**Refinement.** Up to the crest integrate $x'=px\le Ap(\mu V-p')$ and $\int p\le L+I/\lambda$ to get
$$
X\le A[a^2/2+\mu\lambda(1+L)+\mu I]\le0.501 Aa^2
$$
since $\lambda/a^2\le31$ and $I/a^2\le54.108$. Replace $C,B$ above by $C_*=2a+0.501 A^2a$, $B_*=1.001+C_*$. The same two-endpoint check gives
$$
\frac{B_*}{a^2}\le39,\quad \frac{4C_*}{3a^2}\le19,\quad
\frac{4 B_*(1+a/2)}{3a^2}\le57,\quad\frac{3B_*}{2a}\le57.
$$
Inserting these into the bound for $E$ gives $E\le\mu(93L+385)$. Finally $x_1\le\mu B_*$, $x_0\le1.001 A\mu$, $y_0\le1.001\mu$, as required.


### H2. Two equations in cumulative mass

Use the bounds just proved with the following rational allowances
$$
\mu_* = 10^{-7},\quad e_0=10^{-5},\quad e_o=10^{-5},\quad
e_i=25\cdot10^{-5},\quad \eta=13\cdot10^{-5}.
$$
Thus $E\le e_i$, $F\le e_o$, $1\le J\le1+\eta$ and the normalized endpoint quantities are at most $e_0$.

On the inner arc define
$$
\tau=\frac1a\int_{t_0}^t x(r)\,dr,\quad
\tau_* = I/a-F,\quad
X=x/a^2,\quad B=y/a .
$$
Here $X,B$ are new variables. We have $\tau_*>2-e_o>1$ by $b>a$ and $I\ge D$. The derivative of $y+V$ in time is $x-\mu V$. Hence, with primes now denoting derivatives in $\tau$,
$$
X'=p/a=1-\tau+B+e(\tau),\qquad B'=1-\frac{B}{aX},\qquad
e(\tau)=\frac{\mu}{a}\int_{t_0}^{t}V-\frac{y_0}{a} .
$$
We know $-e_0\le e\le e_i$, $X'\le1$, $0<X(0),B(0)\le e_0$ and $X(\tau_*)\le e_0$. This system admits direct comparison because the second right hand side increases with $aX$.

### H3. A bound on the positive system

Use the positive solution $G$ of C6 and set $H=e^{\mu(t-t_0)}G$. Define the three increasing quantities
$$
L=H_1,\qquad C=H_1+H_2/(1-\mu),\qquad
Z=C+H_3/(1-\mu).
$$
Normalize $Z(t_0)=1$, so $0<L<C<Z$ and $Z(t_0+T)=\rho e^{\mu T}$. In ordinary time the derivatives are $(1-\mu)(C-L)$, $Z-C$ and $xL/(1-\mu)$ respectively. In particular $d\log Z/dt\le x/(1-\mu)$. On the inner arc the equations become
$$
L'=\frac{1-\mu}{aX}(C-L),\qquad
C'=\frac{Z-C}{aX},\qquad
Z'=\frac{a}{1-\mu}L .
$$
These equations require only a lower bound on $aX$ for upper comparison.

For a closed interval $A_-\le a\le A_+$, the computation below provides
$$
0<\ell\le\tau_*\le u,\qquad Z(\ell)\le Z_*,\qquad
m\ge\log Z_*+\frac{A_+}{1-\mu_*}(u-\ell+e_o).
$$
By the time inequality above, $\log\rho+\mu T\le m$. This includes the rest of the inner arc and all of the outer arc.

### H4. A signed moment that excludes nonattraction

Write $w=a/D$. Since $I/a\ge\ell$ we have $w\le(1+\eta)/\ell$. For $0\le z<1/a$ define
$$
\Phi(z)=\int_{t_0}^{t_0+T} y(t)\frac{p(t)}{1-zp(t)}\,dt .
$$
This function is strictly increasing by differentiation. It satisfies $\Phi(1/\lambda)=0$ since $y=\mu V-p'$, $V=\lambda-p$, and the integral of $p$ is zero.

Assume $\rho\ge1$. Then $I/\lambda=\mu T\le m$ gives $1/\lambda\le z=m/D$. The calculation verifies
$$
d=\ell-(1+\eta)m>0,\qquad
\exp\left(m-\frac{\eta(1+\eta)m^2}{d}\right)>1+\frac{m\ell}{d}. \tag{H1}
$$
Thus $za=mw<1$. On the inner arc the measure $y\,dt$ equals $-dp+\mu V\,dt$, so the full period integral against $y\,dt$ includes ordinary integration over $[-b,a]$ plus a positive measure of mass $I-D$. The test function $p/(1-zp)$ is increasing in $p$. It follows that
$$
\begin{aligned}
0&\le z^2\Phi(z)
\le \log\frac{1+zb}{1-za}-zD+z^2(I-D)\frac a{1-za}\\
&\le \log\left(1+\frac{m\ell}{d}\right)-m+
\frac{\eta(1+\eta)m^2}{d}<0.
\end{aligned}
$$
This contradiction proves the theorem by C6. In particular the mass computation never needs a numerical approximation of the small difference between two near-equal period estimates.

### H5. Exact replay of the pulse bounds

The routine **check_mass** uses integer rounding with unit $1/Q=10^{-15}$. It covers $1/5\le a\le7$ by 571 closed intervals, with 1,241,231 mesh steps in total. Each triple in the loop specifies the next right endpoint in hundredths, the number of subintervals and the exponent $g$ for step $h=2^{-g}$. Internal boundaries are rounded down and reused as the next left endpoint. The input and all checks are rational.

At a mesh point $t$ in mass time let $X_-,B_-$ and $X_+,B_+$ be lower and upper bounds. The code uses the names `X,B` and `Y,D` for these two pairs. Initially the lower bounds are zero and the upper bounds are $e_0$. Throughout the next step, as long as the inner arc continues, use
$$
x_l=X_-+h\min(0,1-t-h-e_0),\qquad
s=A_-\max(0,x_l)\le aX\le A_+(X_++h)=v .
$$
For the first mesh point $t\ge1$ at which $x_l\le e_0$, set $\ell=t$ and freeze the lower computation and the positive system. This is valid because $\tau_*>1$, the mesh hits $1$ exactly and earlier steps from $1$ onward have $X>e_0$ throughout, excluding the endpoint. Continue the upper computation until $X_+$ becomes negative at a right endpoint. Take that right endpoint for $u$, since if the trajectory had continued that far its positive $X$ would contradict the bound.

For $B$ compare to $b'=1-b/r$ at $r=s$ for a lower bound and $r=v$ for an upper bound. From value $b$ the endpoint is $r+(b-r)e^{-h/r}$. Each comparison path is monotone, so take the minimum of the old and new lower bounds or maximum of the two upper bounds for the full step. For $r>0$ use
$$
r_-(r):=\max(0,(2r-h)/(2r+h))\le e^{-h/r}\le r/(r+h).
$$
The lower inequality follows by differentiating $\log((2+z)/(2-z))-z$ on $0\le z<2$, the upper by $1+z\le e^z$. Select the endpoint of this interval according to the sign of $b-r$. For $s=0$ use zero as the lower bound. Update $X$ by integrating $1-\tau$ exactly and using the whole-step bounds for $B$ and $e$. All lower bounds are rounded down and upper bounds up.

For the upper bounds on $L,C,Z$ (called `L,C,J` in the code), start with $(1,1,1)$. Put $\beta=h A_+/(1-\mu_*)$, rounded up, and require $\beta<1$. A whole-step upper bound on $Z$ is $Z_m=Z/(1-\beta)$ by $L\le Z$. A whole-step bound on $C$ is $C_n=Z_m-(Z_m-C)r_-(s)$ by filter comparison. Likewise $L_n=C_n-(C_n-L)r_-(s)$ bounds $L$. Here $s=0$ simply replaces the output bound with the input bound. The new upper bound on $Z$ is $Z+\beta L_n$. Clip $L_n,C_n$ down to that value if needed. All subtracted products use downward rounding, preserving upper bounds and their order.

Finally use bisection to find an upper bound on $\log Z_*$ by testing the exponential from below. Add the remaining mass term rounded up to obtain $m$. Round $d$ down and the subtracted fraction in (H1) up, then check the second inequality after multiplying by the positive rounded $d$. Each exponential lower bound uses the degree-48 Taylor sum at a nonnegative argument, evaluated by the recursion $z\gets 1+t z/j$ for $j=48,47,\ldots,1$, starting at $z=1$ and rounding down each time.

## I. Small peaks and completion for every gain at extreme rate ratios

**Theorem.** If $0<\mu\le10^{-7}$ and $\lambda>1+\mu$, there is exactly one positive nonconstant periodic orbit modulo time translation. Both transverse multipliers have modulus strictly less than one.

Use C1's time and variables and F1's local notation
$$
p=\lambda-V,\quad k=\mu\lambda,\quad a=\max p,\quad b=-\min p,\quad
D=a+b,\quad X=\max x,\quad I=\int x=\int y=kT,\quad \Delta=\lambda-1-\mu .
$$
Only $a\le1/5$ needs a new argument here. Part B treats $\Delta\le10^{-4}$ because $\delta=\Delta/(1+\mu)$ and $\sqrt{\mu}/(1+\mu)<1/40$. Assume henceforth that $\Delta>10^{-4}$ and $a\le1/5$. By G2 and G5 we have $b>a$ and one decreasing and one increasing arc of $p$ per period, as in H. Call these the inner and outer arcs. Use subscripts $0,1$ for the endpoints of the inner arc in time order.

### I1. Peak size

As in F1 and C2,
$$
\Delta<U:=\max(V'/V)\le a,\qquad
\lambda<1.201,\quad x\le(1+a)y,\quad y\le(\mu+a)V.
$$
At the crest of $x$ we thus have $X\le(1+a)(\mu+a)\lambda<0.29$. Also $y\le X$, $x_0\ge y_0=\mu(\lambda-a)>0.8\mu$. Put $L=\log(1/\mu)$. From the start of the inner arc to the crest, $\int p=\log(X/x_0)<L$. For $w=x/y$, $z=w-1-p$ we have $z\le0$ initially and $z'=-wz+y-\mu V$, so $z\le X$ since $w\ge1$ wherever $z\ge0$ on this interval. Integrate $x'\le(1+p+X)p(\mu V-p')$ there. Since $\mu L\le17\cdot10^{-7}$,
$$
(1-a^2/2)X\le a^2(1/2+a/3)+k[1+a+(1+a+X)L]
< a^2(1/2+a/3)+3.3\cdot10^{-6} .
$$
Consequently $X<0.579a^2+3.4\cdot10^{-6}<0.0232$ and $U\le X/(\lambda-a)<0.029$. The maximum argument of (F2) then gives
$$
X\ge U(1-U^2)>0.999\Delta,\qquad a>0.012 .
$$

### I2. Mass and duration

We first show $b\le2\sqrt X+X<0.33$. If $b>\sqrt X$, start at $p=-\sqrt X$ on the inner arc and integrate to its end. There $x'\le-\sqrt X x$, so the integral of $y$ is at most $X+\sqrt X$ by $y'=x-y$. Use $-p'\le y$ to conclude. Thus $V<1.54$ and $y\le x/(1-b)$ by filtering $x'\ge-bx$. At the end of the inner arc $x_1\ge(1-b)y_1=(1-b)\mu(\lambda+b)>0.67\mu$. Hence $x>0.67\mu$ on this whole arc by unimodality.

Set $d=a/2$. On the inner arc, the two pieces with $|p|\ge d$ together take at most $2L/d=4L/a$ since on each the change in $\log x$ has magnitude at most $L$. Write $x(d)$ and $x(-d)$ for the values on this arc. From $p=a$ to $p=d$ we have $x'\ge dx$ and $-p'\le y$, so
$$
a-d\le\int y\le x(d)/d+1.201\mu .
$$
From $p=-d$ to $p=-b$ we have $x'\le-dx$, giving
$$
b-d\le\int y\le x(-d)\left(1/d+1/(1-b)\right).
$$
These imply $x\ge0.21a^2$ throughout the middle piece by unimodality, $a>0.012$ and $d\le0.1$. Thus $-p'\ge0.21a^2/1.2-1.54\mu>0.17a^2$. The whole inner arc lasts at most $(4L+6)/a$.

On the outer arc the endpoint values satisfy $x_1\le y_1$ by $p''\ge0$ there and $x_0\le(1+a)y_0$, both below $1.54\mu$. The two end pieces $|p|\ge d$ contribute at most $3.08\mu/d$ to $\int x$ by integrating $|x'|$. On the middle piece, integrate $|p|$ between the point and the endpoint of the same sign of $p$, using $p'\le1.54\mu$ and $b>a$. This gives
$$
x\le1.54\mu\exp\left(-\frac{3a^2}{8\cdot1.54\mu}\right)<10^{-6}k .
$$
Finally $\int_{\rm inner} x=(1+\mu)D+\mu\int_{\rm inner} V$ by the two filter equations. With $D\ge2a$ we obtain
$$
(1-10^{-6})I/D \le 1+\mu+\frac{\mu[1.54(4L+6)+6.16]}{2a^2}.
$$

### I3. Stability

Let $Y=\int y^2/I$. The Jensen bound in F3 gives $\lambda Y\ge(D/I)a^2/3$. Indeed $\int yp^2/V=\mu\int p^2$, $y\ge-p'$ on the inner arc, and the weighted mean in F3 is at least $-1.5(b-a)$. Use $b>a$ and $\lambda>1.5a$. As in F4, a transverse multiplier of modulus at least one would imply, writing $R_*=X/(1-\mu)$,
$$
\Delta+2\mu\ge(2-\mu)\lambda Y\,B^2,\qquad
B=\sqrt{1-X}-R_*-\frac{\mu+R_*}{1-\mu},
$$
provided $B>0$. Here are the bounds from I1 and I2, with all decimals exact.

| Range of $a$ | Upper $X$ | Upper $\Delta/a^2$ | Upper $I/D$ | Lower $B$ |
|---|---|---|---|---|
| $(0.012,0.1]$ | 0.0058 | 0.604 | 1.043 | 0.985 |
| $[0.1,0.2]$ | 0.0232 | 0.580 | 1.001 | 0.941 |

In each row, the upper bound on $\Delta/a^2$ plus $2\cdot10^{-7}$ divided by the square of the left endpoint is strictly smaller than $1.999$ times the lower bound on $B$ squared divided by three times the upper bound on $I/D$. This contradiction proves strict stability. The routine **check_small_peak** checks these rational comparisons including the square roots by squaring.

For $a\ge1/5$ apply H up to $\lambda=7$ and C for $\lambda\ge7$. This exhausts the cycles. C7 gives uniqueness and existence.

## J. Extending the all-gain interval to a factor of seven

**Theorem.** For $K>2$ and $1/7\le\kappa_3/\kappa_5\le7$, the positive nonconstant cycle is unique up to time translation, hyperbolic and attracting.

The only new ratios needed are $9/25\le\eta\le9/16$. Here $7/16\le c=1-\eta\le16/25$, so $0.66<r=\sqrt c\le0.80$. Part A reaches $K=2+c/(10+16c)\ge2+7/272>2+1/40$. The harmonic argument below reaches $5/2$, and the section argument covers $[5/2,49/4]$. At $K\ge49/4$, $\lambda=K/(1+\sqrt\eta)\ge7$, so Part C applies. All joins include their endpoints.

### J1. Harmonics for the additional ratios

Use D1–D6 with $r_0=0.66$ and $1/40\le d\le D=1/2$. The smaller filter rate now gives the stronger bound $Q>-\beta/r\ge-1/2$ everywhere. Take $m_0=1/2$, $P=0$ and $\lambda=0$ in the local notation of D2 and D5. The three rows in **check_harmonic_extension** give the trigonometric coefficients in the order and scale of D2.

| Range of $r$ | $v_0$ | Final rectangles |
|---|---:|---:|
| $[0.66,0.68]$ | 0.581 | 474 |
| $[0.68,0.72]$ | 0.585 | 871 |
| $[0.72,0.80]$ | 0.596 | 1,685 |

The 12,312 phase tests use a margin of $0.001(1+Q^2)$. Indeed $|F_r|\le6(1+Q^2)$ and the first two angular derivatives have magnitude at most $3.1(1+Q^2)$ by $2|Q|\le1+Q^2$. The coefficient bounds on $J,J',J''$ from D2 are checked again. Thus $|(JF_r)''|\le82(1+Q^2)$ and $82/(8\cdot128^2)<0.001$.

In D5 use $|\partial_r D_1|\le9.2$, $|\partial_r D_2|\le12.2$, since $\partial_r D_j=1-j^2v^2-4/r^2$. Also $|D_1|\le8$, $|D_2|\le11$, by bounding the real part between 0 and $0.8+4/0.66$ and the imaginary part by $4j$. Accordingly the $6.25A+9.25B$ in $\varepsilon_1$ becomes $9.2A+12.2B$, and the $7A+40B$ in $\varepsilon_2$ becomes $8A+44B$. The frequency derivatives, angular interpolation method and all other error terms of D5–D6 remain valid. The rational replay verifies

$$
2n-uf+\min_{1/40\le d\le1/2}(n-H)d
>S_*+\varepsilon_1+\varepsilon_2+10^{-5}
$$

on all 3,030 final rectangles. The choices of $E,R,h,\operatorname{Im} b_1,H,m_1$ are witnesses for D3–D5. In particular the code checks the required signs and bounds, including the positive recursion down to $T_2$. The same contradiction to (D4) proves strict transverse stability.

### J2. A larger section enclosure

The second replay, **check_sections_extension**, covers $5/2\le K\le49/4$ and $46/128\le\eta\le72/128$. This slightly overlaps E at $9/25$. Use E1–E7 with the following changes. The crest estimate now gives

$$
x\le K(K^2+2K+\gamma)/\gamma
\le(49/4)(1+49/4)^2(16/7)<5120.
$$

Thus in E2 use the cap 40 in place of 21, keeping the backward scale $X=e^{-s}x(-s)/128$. All initial cells, cuts and subdivisions follow E2, starting the $\eta$ panels at $46/128$. The maximum permitted subdivision depth remains 18.

For the **forward** calculation set $X=x/256$ and $(m,n,p)=(G_1/64,G_2/64,G_3/512)$. This accommodates the larger peaks. The section $x=2$ is now $X=1/128$. The only changed equation in E3 is

$$
\dot Y=[8X-2Y+\eta(V_s-8X)]/64 .
$$

Consequently use $J_j=(V_s)_j-8X_j$ and replace both occurrences of $4|X_5|$ in $S_y$ by $8|X_5|$. The filter errors satisfy
$t_y\le r_y+S_y+gt_x/8+ft_v/64$ and $t_v\le r_v+S_v+t_y/16$. Since $1-f/1024>1023/1024$, take

$$
y_1=\tfrac{1024}{1023}(r_y+S_y+f(r_v+S_v)/64),\qquad
v_1=r_v+S_v+y_1/16.
$$

Then $t_y\le y_1+32gt_x/255$ and $t_v\le v_1+2gt_x/255$. With $t_x^*=r_x+1/4$, the first-contact test uses

$$
t_x\le\frac{r_x+S_x+M v_1}
{1-\max(0,w+v_1+2gt_x^*/255)-2gM/255}<t_x^*.
$$

At the endpoint replace $gt_x/16$ by $gt_x/8$ in the $y$ error update. Likewise use $ga/8$ in $Y_{\rm up}$ in E5. The other trajectory bounds are unchanged.

In E4 the operator is now

$$
A(m,n,p)=((m+n)/32,(n+8(1-\eta)p+\eta m)/32,a m).
$$

Its norm in the same weighted norm stays at most $20/32$, since the second weighted row sum is at most $(8+8\cdot16)/256$ and $a<10$. Use the same fifth-order bound. The guard is $\max(m,n,8p)<32$, and the stability test is $\max(m,n,8p)<1/64$.

### J3. A sharper tail for the slowly decaying filter

Allow at most 640 direct steps. When $l\ge29/8$, at $t_0=4$ we may instead use up to 896 additional steps of E6, with the same conditions $x_0<2$, $V_0\ge y_0$. The longer series below retains more of the slowly decaying homogeneous response and gives a smaller upper bound on $x$. For $s\ge0$ define

$$
P(s)=\sum_{j=0}^3\frac{e^j s^{2j}}{(2j)!},
\qquad R(s)=\sum_{j=0}^3\frac{e^j s^{2j+1}}{(2j+1)!},
$$

where $e$ is the lower endpoint of the $\eta$ interval. As in E6, $V(t_0+s)\ge h(s)=\exp(-s)[P(s)V_0+R(s)y_0]$. This bound is decreasing. Indeed $R'=P$, $P'\le R$ termwise, and $P'\le P$ because at $z=\sqrt e\,s$ the even sum through degree six dominates the odd sum through degree five. Their difference is the degree-six Taylor polynomial of $\exp(-z)$, positive by its signed remainder, and $\sqrt e\le1$. Thus

$$
\exp(s)h'(s)=(P'-P)(V_0-y_0)+(P'-R)y_0\le0 .
$$

In particular the convexity argument for the logarithmic bound still applies, now with

$$
\log(x(t_0+s)/2)\le
Q_0+sK-\sum_{j=0}^3 e^j[I_{2j}(s)V_0+I_{2j+1}(s)y_0].
$$

In the notation of the code the whole-step bound $w$ on $X$ gives $A_0=256w$ in E6. All return exclusions of E5–E6 remain applicable.

### J4. Arithmetic and coverage

Use the same binary64 conventions and local padding as E7. The NumPy replay sometimes compacts its active arrays. It keeps the prior decision for every omitted entry, so a box that has failed a guard still requires subdivision.

* In **back**, $X\le40$, $Y<0.04$, $Z<0.39$ and $|a|<4$ before rejection. With the exponential bounds of E7, absolute expanded sums for each update are below 1,100 at depth below 40, costing less than $5\cdot10^{-12}$.
* In the affine recurrences $L<0.39$ and the bound on the $Y$ numerator becomes $8\cdot12+2\cdot12+(9/16)(13+8\cdot12)<183$. This still gives integrated error below $10^{-12}$ after division by $64j$ with at most 16 operations per path. The defects and endpoint bounds fit the same allowances in E7. Only the first 128 steps of $Q$ are used, with absolute entry sum below 1,600. We still have $y_1<1.07$, $v_1,v^*,t_v<1.2$ and both guarded denominators above 0.199 in exact arithmetic, where $v^*=v_1+2gt_x^*/255$. The doubled coefficients of $g$ preserve the numerator and denominator error budgets in E7. In particular $V_s\le L+\sum_j|W_j|+t_v<14$.
* In **comp** the input satisfies $m,n\le32$, $p\le4$. For the first term $m_1,n_1\le2$ and $p_1\le320$. The second has $m_2<1$, $n_2<41$, $p_2\le10$, and subsequent terms stay below these last bounds. Allowing rounding, use $m_j<33$, $n_j<42$, $p_j<321$ throughout. The expanded second numerator has absolute sum below $42+8\cdot321+(9/16)(33+8\cdot321)<4100$. With eight operations per path, division by $32j$ and weight $1/8$, this costs below $2\cdot10^{-14}$ in the weighted norm. The first and third components cost less. The Lipschitz estimate of E7 therefore bounds each term's error by $6\cdot10^{-14}$. Unweighting and summing five terms costs below $5\cdot10^{-12}$. Summation and the remaining operations with the upper exponential fit $2\cdot10^{-11}$, since the unweighted sums with the remainder are below 500 per component. This fits the final $10^{-10}$ padding.
* For $I_j$, $j\le7$, the product of the stored upper exponential at step $k$ and the exact positive polynomial is below $1.000001$. Indeed the relative overestimate of the successive exponential products is below $(1+2\cdot10^{-10})^{896}-1<10^{-6}$, and the polynomial is bounded by $\exp(k/32)$. Each product still bounds the corresponding exponential from above by the positive excess in E7. With fewer than 40 operations per path in the polynomial and final product, the subtraction of $10^{-8}$ suffices. The two weights multiplying the scaled $V_s,Y$ in the log bound are at most 66 and 132, by summing the four powers of $9/16$. Thus the absolute sum there stays below 30,000, within $10^{-7}$ even at path length 60. In the second return test $0\le t<25$. The E7 padding on that test and on the tail updates remains sufficient.

Each row uses $46\le128\eta\le72$. A forward success certifies stability or excludes a return as in E1, E5 and E6. All other cells pass the initial or backward exclusions, or are covered by both children.

| $K$ | Forward attempts | Successful leaves | Greatest successful depth |
|---|---:|---:|---:|
| $[5/2,23/8]$ | 95,811 | 48,015 | 13 |
| $[23/8,29/8]$ | 53,658 | 27,351 | 9 |
| $[29/8,5]$ | 47,320 | 24,969 | 16 |
| $[5,7]$ | 11,550 | 8,491 | 5 |
| $[7,49/4]$ | 40,987 | 31,886 | 3 |
| **Total** | **249,326** | **140,712** | **16** |

The scalar replay and the NumPy replay agree on all five rows. Of the forward leaves, 13,638 pass the direct stability test, 66,615 the direct return exclusions, 21,719 the tail stability test and 38,740 the tail return exclusions. No section box remains unresolved. E1 gives strict transverse stability, with the same conservative spectral bound as E8. Part C7 now gives uniqueness in both new bands. For example, the entire closed rectangle $[1/16,3/40]\times[2/5,7/16]$ in $(u_3,u_5)$ is covered, including ratio $1/7$ at $K=4$. Its largest rate ratio $u_3/u_5$ is $3/16<1/4$, so the whole rectangle lies beyond the previous factor-four interval.

## K. A single family of cycles and the first possible loss of stability

Use the coordinates and time of G1. Keep $0<p=bc\le 1/4$ fixed, with $b+c=1$ and $b\le c$, and vary $m>1$. Write $y=\log X$, $v=y'$, $a=v'$, $f=X-m$ and $T$ for the least period. In this part a prime denotes a time derivative. Define the action
$$
I=\int_0^T v^2\,dt .
$$
Let $\rho$ be the dominant transverse multiplier from G1. Call a cycle neutral if $\rho=1$.

**Theorem.** The family of positive cycles modulo phase is locally a smooth curve, including at each neutral cycle. Near any neutral cycle the action $I$ is a smooth coordinate on that curve. The minimum of $y$ decreases and the maximum increases with $I$ there. Moreover
$$
\frac{dm}{dI}=\theta(I)(1-\rho(I)),\qquad \theta(I)>0,
$$
with $\theta$ smooth. In particular, the gain is transverse to the singularity in the fixed-gain shooting equations. A neutral cycle is a stationary point of the gain along the curve. The theorem does not assume a simple fold.

### K1. A periodic adjoint with a strict mean sign

The scalar equation and its linearization at fixed gain are
$$
y'''+y''+py'+p(e^y-m)=0,\qquad
\mathcal T=D^3+D^2+pD+pX,\qquad D=\frac{d}{dt}.
$$
In particular $\mathcal T v=0$. For now assume neutrality. Take $G>0$ from G4. It is periodic, $r=-G'/G>-b$ and $N=p+r+r^2-r'>0$. Set
$$
M=G-G',\qquad H=Mv+Ga,\qquad C=H''-H'+pH.
$$
The equation for $G$ is $M''-M'+pM=pXG$. Using $a'=-a-p(v+f)$ gives
$$
H'=M'v-pG(v+f),\quad C=pM(v+f)+M'a,\quad C'=pXH .
$$
Thus $\mathcal T^*H=0$. Define the bilinear expression
$$
B(H,u)=Hu''+(H-H')u'+Cu .
$$
It satisfies $D B(H,u)=H\mathcal T u$ and the displayed formulas give $B(H,v)=0$ pointwise. Consequently
$$
\int_0^T H\mathcal T u\,dt=0
\tag{K1}
$$
whenever the jet $(u,u',u'')$ changes over the period by a constant multiple of the corresponding jet of $v$.

Apply (K1) to $u=3+tv$. Then $\mathcal T u=3pm-a-2pv$. Since $M'/G=p-N$, direct expansion gives
$$
H(a+2pv)-D\big[(M/2+pG)v^2\big]
=G\left[a^2+\left(\frac{N}{2}+\frac{3p}{2}+3pr\right)v^2\right].
$$
The coefficient of $v^2$ is positive since $r>-b\ge-1/2$. Therefore
$$
3pm\int_0^T H\,dt
=\int_0^T G\left[a^2+\left(\frac{N}{2}+\frac{3p}{2}+3pr\right)v^2\right]dt>0.
\tag{K2}
$$
In particular $\mathcal T h=p$ cannot have a solution with the boundary condition in (K1), even with the period free to vary.

### K2. Regularity of the shooting curve

Choose time zero at the trough, where $v=0$ and $a>0$. The section $v=0$ is transverse to the flow there. With $\Phi$ denoting the flow in $(y,v,a)$, the shooting equations are
$$
\Phi_T((y_0,0,a_0);m)-(y_0,0,a_0)=0 .
$$
They are three smooth equations in four unknowns $(y_0,a_0,T,m)$. Positive concentrations and the simple trough and crest persist locally by continuity over one traversal. The trough condition fixes the phase, and nearby solutions still make just one traversal because the two zeros of $v$ remain simple and there are no others.

At fixed $m$, the period column spans the flow direction. After quotienting by that direction, the two initial-data columns give the transverse monodromy minus the identity. The transverse multipliers have product $e^{-T}$ by the constant divergence $-1$. The dominant one is $\rho$ by G1 and the positive system on minors. Thus the fixed-gain Jacobian has full rank except at neutrality, where the two transverse multipliers are $1$ and $e^{-T}$ and the rank is two. If the gain column lay in this rank-two image, a first-order shooting variation with gain derivative one would exist. Its $y$ component $h$ at fixed physical time would satisfy $\mathcal T h=p$, with the jet change equal to minus the period derivative times the jet of $v$. This contradicts (K2) and (K1). The full Jacobian always has rank three, proving the smooth-curve claim by the implicit function theorem.

### K3. Orientation by the action

Take a smooth regular parameter $z$ along the shooting curve, and use subscripts for parameter derivatives. The variation $h=y_z$ satisfies $\mathcal T h=p m_z$ with jet change $-T_z(v,v',v'')$ over one period. At neutrality $m_z=0$ by K1–K2. Then
$$
W_h=vh'-ah
$$
is periodic and solves $\mathcal L W_h=0$ for the operator of G4. Indeed $\mathcal T h=\mathcal T v=0$ gives $(D^2+D+p)W_h=ah''-a'h'$ and applying $D+1$ gives $pXW_h$. If $W_h$ vanished identically, $h$ would equal a constant multiple of $v$ on an interval and hence everywhere by uniqueness for the linear equation. The trough condition $h'(0)=0$ would force that constant to be zero. The period variation would then vanish too, contradicting regularity of the parameter. The Perron multiplier of the positive system in G4 is simple and equals one here. Thus $W_h$ is a nonzero multiple of its first component. Orient $z$ so that $W_h>0$.

Integration by parts at the trough yields
$$
I_z=2\int_0^T vh'\,dt=\int_0^T W_h\,dt>0 .
$$
At either extremum the total derivative of its height is $h=-W_h/a$, because $v=0$. The signs are opposite there. This proves the coordinate and nesting assertions, also in a neighborhood by continuity.

To compare $m_I$ with stability, use $I$ as parameter and now write $h=y_I$. Allow nearby nonneutral cycles and choose $G$ smoothly by positive eigenvector normalization as in G4. Its multiplier is $1/\rho$. The identities for $M,H,C,B$ still hold. Put
$$
u=3mh-m_I(3+tv),\qquad
J=B(H,u)-m_I(M/2+pG)v^2.
$$
Then $\mathcal T u=m_I(a+2pv)$ and $J(T)=J(0)/\rho$, since the jet of $u$ changes by a multiple of the jet of $v$ and $B(H,v)=0$. Hence
$$
(\rho^{-1}-1)J(0)=m_I\int_0^T G\left[a^2+\left(\frac{N}{2}+\frac{3p}{2}+3pr\right)v^2\right]dt .
\tag{K3}
$$

It remains to check $J(0)>0$ at neutrality. At the trough let $s=a'/a$, equal to $q=W_h'/W_h$ there. Set $U_0=p+q+q^2+q'>0$ using the periodic equation in G1. From $h'(0)=0$, $W_h''=ah''-a''h$ at the trough and $a''=-(s+p)a$ there, we obtain $h''=-U_0h$. The formulas of K1 give
$$
C=-Ga\big[(1+r)(1+s)+N-p\big]
$$
at that point. Therefore at neutrality
$$
J(0)=3mB(H,h)(0)
=3mG W_h\big[U_0+(1+r)(1+s)+N-p\big]_{t=0}>0 ,
$$
where the factors $G,W_h$ on the right are evaluated at zero as well. Indeed $r,s>-b$ gives $(1+r)(1+s)>c^2\ge p$. Positivity persists locally. Dividing (K3) gives the asserted smooth positive factor $\theta$.

### K4. Slopes when the filter ratio varies

Allow $p$ to vary near a neutral cycle with $0<b<c$. The rank argument in K2 and the action coordinate in K3 give a local smooth surface with coordinates $(I,p)$ and gain $m=m(I,p)$. At the neutral point write $M_0=\int_0^T H\,dt>0$. Applying (K1) to the constant function gives $\int_0^T HX\,dt=0$. A variation $h$ with parameter changes $dm,dp$ satisfies $\mathcal T h=p\,dm-(v+X-m)\,dp$. Thus (K1) gives
$$
M_0\,d(pm)=B_0\,dp,\qquad
B_0=\int_0^T Hv\,dt=\int_0^T G(1+3r/2)v^2\,dt>0,
$$
where the last equality uses integration by parts. Since $(3/2+3r)/(1+3r/2)$ is increasing for $r>-b$, (K2) implies
$$
3pm M_0>p B_0\frac{3/2-3b}{1-3b/2},\qquad
-\frac1p<\frac{m_p}{m}<\frac{1}{b(c-b)}.
$$
Here $m_p$ is taken at fixed action. Along any differentiable graph of neutral cycles parametrized by $b$, the same slope bounds apply because $m_I=0$. Since $dp/db=c-b$, $pm$ increases and $m/b$ decreases along such a graph. At a turn in $p$ the differential relation permits $dp=dm=0$ together. Thus the slope restriction alone does not rule out a cusp in the parameter plane.

### K5. Global continuation without isolated branches

**Theorem.** For every fixed $0<p\le1/4$, the set of all positive cycles modulo phase, with $m$ allowed to vary over $(1,\infty)$, is a single smooth curve diffeomorphic to an open interval. It has no separate closed branches. On this curve the gain can have a stationary point only at neutrality. The theorem concerns the whole family and does not assert that projection onto the gain is injective.

Fix $0<p_1<1/5$ and work first on
$$
p_1\le p\le1/5,\qquad m_-\le m\le m_+,\qquad
m_-=1+1/20000,\qquad m_+=7 .
$$
Use the positive variables $X,Y,Z$ of A1, so $v=m-Y$, $a=b(Y-Z)$, with $b<c$ smooth in $p$. We prove that the set of shooting data $(y_0,a_0,T,m,p)$ at the unique trough, with $T$ the least period, is compact on this rectangle.

**Uniform bounds.** All concentrations are bounded above by some $C$ independent of the cycle. Indeed $X'/X\le m$ and the two stable filters give $Y\ge pX/(m^2+m+p)$. At the maximum of $X$, $Y=m$, and the maxima of $Z,Y$ cannot exceed that of $X$. For a lower bound put $d=m_-/2$ and let $\alpha>0$ bound $b,c$ from below. If the trough is below $d$, start the clock at the preceding downward crossing of $X=d$, which exists since $X$ has mean $m$. Until the trough,
$$
Z(t)\le d+C e^{-\alpha t},\qquad
Y(t)\le d+C(1+t)e^{-\alpha t}
$$
by integration, using $b\le1$. Since $Y\ge m_-$ on this descent, its duration is bounded by a constant $L$. Thus $X\ge d e^{-CL}$, and the two filters preserve this lower bound.

**Separation from equilibrium.** In reversed time the displacement $d_0=(X-m,m-Z,Y-m)$ satisfies
$$
\frac{d d_0}{d(-t)}
=\begin{pmatrix}0&0&X\\ c&c&0\\0&b&b\end{pmatrix}d_0.
$$
Neither open orthant with all three signs alike can contain a phase, since those orthants are invariant in reversed time and each coordinate has mean zero. Suppose a sequence of cycles approaches equilibrium. Center each at a closest phase in Euclidean norm and divide its displacement by this minimum norm. Pass to a subsequence with convergent parameters and initial unit vectors. On each bounded time interval the unscaled displacements tend uniformly to zero by continuous dependence. Hence the normalized displacements converge to a solution of the equilibrium linearization, with norm at least one at every real time and avoiding both open orthants above.

In forward time the characteristic polynomial is $z^3+z^2+pz+pm$. It has a root $-d_*<-1$ since its value at $-1$ is $p(m-1)>0$. The other two roots have positive sum and product and cannot be positive real roots, so form a pair with positive real part. The eigenvector for $-d_*$ has all entries positive up to sign, by the displayed reversed matrix at $X=m$ and $d_*>1>b,c$. A nonzero component in this stable direction would dominate in negative time and enter a forbidden orthant. With that component zero, the limiting solution decays to zero in negative time, again impossible. This proves uniform separation.

**Periods and closedness.** On the resulting compact region the speed in $(X,Y,Z)$ is bounded below by some $\sigma>0$ because the only positive zero of the vector field is the equilibrium. By C1, $X$ has one rising and one falling arc. The equation $(e^{ct} Z')'=c e^{ct} X'$ shows that $Z'$ has at most one zero on each open arc. It must take both signs by periodicity and nonconstancy. A zero at a boundary of the arcs would be a local extremum of $e^{ct} Z'$ and could not change sign there. Thus $Z$ too rises and falls once, and applying the same argument to $Y$ gives the same conclusion. The orbit length is at most the sum of the coordinate variations, at most $6C$, so $T\le6C/\sigma$. Also $T\ge 2\pi/\sqrt p$ by the periodic Wirtinger inequality and $\int (v')^2=p\int v^2$ from A1.

Any convergent subsequence of bounded shooting data therefore gives a positive nonconstant periodic solution by continuous dependence and separation. At its initial phase $v=0$ and $a\ge0$, so $a>0$ by C1. The limiting period must be least, since two distinct troughs modulo that period would persist by transversality on the approximating cycles. This proves compactness.

**Transport in $p$.** By K2 the shooting set is a smooth surface and projection onto $p$ is a submersion, since even with $p$ fixed the three equations have full rank. In a uniform neighborhood of the lower gain edge there is just one cycle for each $(m,p)$, hyperbolic by A–B. The same holds at the upper edge by C, since $c\le 1-\alpha$ gives $m/c\ge7$ already for $m\ge7(1-\alpha)$. In these neighborhoods the local graphs over $(m,p)$ from the fixed-gain implicit function theorem agree everywhere they overlap by uniqueness and the chosen phase and period. They give single global graphs, also extending slightly past the gain edges.

Thus one may lift the unit vector in the $p$ direction to a smooth vector field tangent to the shooting surface and tangent to both gain edges. In the edge neighborhoods use the lift holding $m$ fixed. Away from those edges take local lifts given by the submersion, then combine by a smooth partition of unity. The $p$ derivative of the resulting field is one. These local constructions extend across the two $p$ endpoints by the same implicit function arguments. Compactness and tangency to the gain edges ensure existence of the flow until the target $p$ slice is reached. The reverse flow gives its smooth inverse. Every slice is therefore diffeomorphic to the slice at $p=1/5$, which is one closed interval parametrized by $m$ by A–E and hyperbolicity. Attaching the unique hyperbolic graphs below and above the rectangle gives the asserted open interval. The choice of $p_1$ was arbitrary, and $1/5\le p\le1/4$ already has a single hyperbolic graph by A–E.

### K6. A necessary degeneracy at the first loss of strict stability

Orient each fixed-$p$ curve from low to high gain at its ends. In a smooth regular parameter $z$ respecting this orientation, the quotient
$$
\frac{m_z}{1-\rho}
$$
extends to a strictly positive continuous function. Indeed away from neutrality the numerator is nonzero by K2. At neutrality K3 gives the nonzero extension $\theta I_z$. The stationary points of $m$ are isolated since the shooting equations are real analytic and $m$ is nonconstant on the connected analytic curve by its end behavior. The sign of the extension is therefore fixed by the low-gain end, where $m_z>0$ and $\rho<1$. In particular, if $\rho\le1$ throughout a slice then $m$ is strictly increasing and uniqueness holds there. Any counterexample requires a cycle with $\rho>1$ somewhere at the same filter ratio, possibly at a different gain.

Suppose any cycle fails strict transverse stability. Let $p_*$ be the supremum of $p$ with such a cycle. Parts A–E and H–J and the compactness in K5, with $p_1$ chosen below a failing value, show that $p_*$ is attained, lies in $(10^7/(10^7+1)^2,7/64)$ and has a failing cycle at an interior gain. There can be no $\rho>1$ on this slice, since the submersion in K5 and continuity would give such a cycle at larger $p$. Thus uniqueness still holds on the first failing slice, and each failure there is neutral.

In the local coordinates $(I,p)$ of K4, at each such cycle
$$
m_I=m_{II}=0,\qquad m_{III}\ge0,\qquad m_{Ip}\ge0 .
$$
Indeed $m_I$ is nonnegative on the slice and positive at nearby larger $p$ by K3, so it has a local minimum in $I$ and a nonnegative right derivative in $p$. The first nonzero derivative of $m$ in $I$ has odd order at least three by analyticity and strict increase. Thus an ordinary quadratic fold cannot be the first obstruction as the filter rates separate.

There is a second constraint from the other end. Since $p=R/(1+R)^2$, Parts I and J confine the entire closed set of failing $p$ to the interior of the indicated interval. The smallest failing $p$ would likewise have only neutral failures and still have uniqueness. At that end the same argument gives $m_I=m_{II}=0$, $m_{III}\ge0$ and $m_{Ip}\le0$, using the derivative from the left. The two extreme failing values could coincide.

**Remaining obstruction.** The global continuation theorem excludes disconnected families of cycles. It leaves open a degenerate stationary point on the single family, followed at smaller $p$ by two turns in gain. Excluding such degeneracies or proving that no turn reverses the gain would give uniqueness throughout. This part alone does not enlarge the certified count region.

## Standalone replays of D, E and J

Each of the following blocks can be run separately with Node.js 18 or newer. These scalar implementations provide cross-checks of the same mathematics as the project program. D and J1 use BigInt bounds. E and J2–J4 report the parameter indices, completion counts, attempts, cells removed by the backward interval, maximum successful depth and number unresolved. The last entry must be zero in every row.

<details>
<summary>Part D, rational and integer bounds</summary>

```js
// Standalone Part D replay. Run with Node.js 18 or newer.
// Bound tests are exact. Decimal approximations serve only for reporting.
const cases=[[80,82,6,5695,[-26995,-18021,4889,28995,-2279,-12103,-4003,3730,3716,-2582,-1491,604,1026,581,-688,-345,175,102,20285,136322]],[82,86,6,5720,[-26214,-18285,3928,28555,-1741,-11790,-4017,3432,3668,-2211,-1476,462,943,591,-573,-356,120,143,20353,133449]],[86,94,10,5760,[-23770,-18146,1727,26777,-598,-10531,-3858,2543,3322,-1337,-1274,149,661,629,-339,-355,46,144,21751,129269]],[94,100,10,6000,[-19625,-10733,-2448,27576,-1956,-12352,-2563,1296,4044,-771,-1392,961,17446,105586]]]
function report(x){if(typeof text==='function')text(x);else console.log(x)}
const scale=10n**12n,S=scale;
function req(a){if(!a)throw Error("assertion failed")}
function integer(x){return typeof x==='number'?BigInt(x):x}
function norm(n,d=1n){
 if(d===0n)throw Error("division by zero")
 if(d<0n){n=-n;d=-d}
 if(n===0n)return [0n,1n]
 if(d>1n<<384n){let a=n<0n?-n:n,b=d;while(b){let r=a%b;a=b;b=r} n/=a;d/=a}
 return [n,d]
}
function F(n,d=1n){return Array.isArray(n)?n:norm(integer(n),integer(d))}
function add(a,b){a=F(a);b=F(b);return norm(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}
function sub(a,b){a=F(a);b=F(b);return norm(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}
function mul(a,b){a=F(a);b=F(b);return norm(a[0]*b[0],a[1]*b[1])}
function div(a,b){a=F(a);b=F(b);return norm(a[0]*b[1],a[1]*b[0])}
function sq(a){return mul(a,a)}
function neg(a){a=F(a);return [-a[0],a[1]]}
function lt(a,b){a=F(a);b=F(b);return a[0]*b[1]<a[1]*b[0]}
function le(a,b){return !lt(b,a)}
function max(...x){return x.reduce((a,b)=>lt(a,b)?b:a)}
function min(...x){return x.reduce((a,b)=>lt(a,b)?a:b)}
function fd(n,d){return n<0n?(n-d+1n)/d:n/d}
function fl(x){x=F(x);return fd(S*x[0],x[1])}
function isqrt(n){
 if(n<0n)throw Error('negative sqrt')
 if(n<=1n)return n;
 let x=1n<<BigInt((n.toString(2).length+1)>>1),y;
 while((y=(x+n/x)>>1n)<x)x=y
 return x
}
function sqrt_down(x){x=F(x);return F(isqrt(S*S*x[0]/x[1]),S)}
function root(x){x=F(x);return F(isqrt(S*S*x[0]/x[1])+1n,S)}
function approx(x){return Number(fl(x))/1e12}
function grid(){
 let c=F(0);for(let i=0;i<5;i++)c=sqrt_down(div(add(1,c),2))
 let s=sqrt_down(sub(1,sq(c)));req(lt(F(4,100),s)&&lt(s,F(1,10)))
 let x=S,y=0n,out=[]
 for(let i=0;i<128;i++){
  out.push([x,y,fd(x*x-y*y,S),fd(2n*x*y,S)])
  let z=fd(c[0]*x-s[0]*y,S)
  y=fd(s[0]*x+c[0]*y,S);x=z
 }
 return out
}
function cubic(A,B,C,low,end=0n){
 req(C>0n);
 function val(n){return -fd(n*(100n*A+n*(10n*B-n*C)),1000n*S)}
 let top=val(low)
 if(end){let t=val(end);if(t>top)top=t}
 let disc=B*B+3n*A*C
 if(disc<=0n)return top;
 let h=isqrt(disc)+1n;
 if(10n*(h-B)<-3n*low*C||(end&&10n*(h-1n-B)>-3n*end*C))return top;
 let out=-fd(3n*B*disc-B*B*B-2n*h*disc,27n*C*C*S)
 return out>top?out:top
}
function upper(A,B,C,low,penalty){
 if(penalty===0n)return cubic(A,B,C,low)
 req(penalty%(100n*S)===0n)
 let a=cubic(A,B,C,3n),b=cubic(A-3n*penalty/5n,B+penalty,C,low,3n)-9n*penalty/(100n*S);
 return a>b?a:b
}
const rows=grid(),D=F(3,4), r0=F(4,5);
req(rows.every(([x,y,t,u])=>x*x+y*y<=S*S&&t*t+u*u<=S*S));

function phase(lo,hi,low,z0,data){
 let g=F(data.at(-2),100000),a1=F(data.at(-1),100000),delta=F(7,10000),penalty=low===6n?-5n*S*S/2n:0n;
 req(le(mul(hi,100n+low*low),20n*low)&&lt(0,g)&&lt(0,a1))
 for(let k=0;k<3;k++){
  let sum=0;
  for(let j=0;j<data.length-2;j+=2)sum+=(Math.abs(data[j])+Math.abs(data[j+1]))*(j/2+1)**k
  req(sum<[2,3,9][k]*100000)
 }
 let minmargin=1;
 for(let i=-256;i<=256;i++)for(let sign of [1,-1]){
  let x=F(sign*(65536-i*i),65536+i*i),y=F(sign*512*i,65536+i*i);
  let u=F(1),v=F(0),J=F(1);
  for(let j=0;j<data.length-2;j+=2){
   [u,v]=[sub(mul(u,x),mul(v,y)),add(mul(u,y),mul(v,x))]
   J=add(J,div(add(mul(data[j],u),mul(data[j+1],v)),100000))
  }
  let B=sub(add(mul(4,g),mul(mul(J,F(3,2)),add(1,x))),delta)
  for(let p of [lo,hi])for(let r of [lo,hi]){
    let A=sub(a1,mul(J,add(div(add(1,x),p),mul(F(3,2),y))))
    let s=upper((1n+fl(A))*S,fl(B)*S,fl(mul(g,r))*S,low,penalty)
    let margin=sub(sub(sub(sub(J,mul(g,D)),z0),delta),F(s+2n,S))
    req(lt(0,margin));minmargin=Math.min(minmargin,approx(margin))
  }
 }
 return minmargin
}
function check(l,u,p,q,low,z0){
 let m=div(add(l,u),2),r=div(add(p,q),2),dv=div(sub(u,l),2),dr=div(sub(q,p),2),t=mul(l,l),z=mul(u,u)
 function symbol(j){
   let x=mul(r,sub(1,mul(mul(mul(j,j),m),m))),y=mul(mul(2,j),m)
   return [ div(x,add(mul(x,x),mul(y,y))), div(neg(y),add(mul(x,x),mul(y,y))) ]
 }
 let [e,f]=symbol(1)
 e=mul(add(2,D),e)
 f=neg(add(m,mul(add(2,D),f)))
 let turn=max(0,mul(F(65,100),sub(F(92,100),m)))
 let ml=low===6n&&lt(m,F(596,1000))
 let mult=ml?F(11,5):F(0)
 if(ml)turn=F(21,100)
 ;[e,f]=[ add(e,mul(turn,f)), sub(f,mul(turn,e)) ]
 let den=root(add(mul(e,e),mul(f,f)))
 e=div(e,den);f=div(f,den);
 req(le(0,e)&&le(0,f)&&le(add(mul(e,e),mul(f,f)),1))
 let n=add(div(mul(mul(e,p),sub(1,z)),add(mul(mul(p,p),sq(sub(1,z))),mul(4,z))),mul(f,min(div(mul(2,l),add(mul(mul(q,q),sq(sub(1,t))),mul(4,t))),div(mul(2,u),add(mul(mul(q,q),sq(sub(1,z))),mul(4,z))))))
 function c(j){return add(mul(mul(4,q),q),div(add(mul(mul(mul(mul(sq(add(mul(2,j),1)),t),t),q),q),mul(4,t)),mul(sub(mul(mul(j,j),t),1),sub(mul(sq(add(j,1)),t),1))))}
 let G=div(sub(1,t),add(mul(mul(p,p),sq(sub(1,t))),mul(4,t)))
 let g2=div(sub(mul(4,t),1),add(mul(mul(q,q),sq(sub(mul(4,z),1))),mul(16,z)))
 let R=max(add(add(mul(2,q),F(7,100)),mul(4,sq(sub(m,F(62,100))))),add(add(mul(2,q),F(8,100)),mul(F(16,10),sub(m,F(7,10)))),add(add(mul(2,q),F(24,100)),mul(3,sub(m,F(8,10)))),div(F(54,100),root(G)))
 if(lt(l,F(61,100))){
   let gap=max(0,sub(F(6,10),l))
   R=max(R,add(add(add(mul(2,q),F(79,1000)),mul(F(16,10),gap)),mul(43,sq(gap))))
 }
 let T=div(add(R,sqrt_down(sub(mul(R,R),c(8)))),2)
 req(le(div(c(8),4),mul(T,sub(R,T))))
 for(let j=7;j>=2;j--){
   req(lt(0,T))
   T=sub(R,div(c(j),mul(4,T)))
 }
 req(lt(0,T))
 let h=max(0,min(1,max(sub(F(331,100),mul(F(387,100),m)),sub(F(271,100),mul(3,m)))))
 let [x,y]=symbol(2),[X,Y]=symbol(-1)
 x=add(x,X);y=add(y,Y);
 let delta=add(div(mul(3,dr),mul(16,t)),mul(dv,add(div(mul(2,root(add(1,z))),add(mul(mul(p,p),sq(sub(1,t))),mul(4,t))),div(mul(4,root(add(1,mul(4,z)))),add(mul(mul(p,p),sq(sub(mul(4,t),1))),mul(16,t))))))
 let a=add(mul(R,G),div(sq(add(mul(sub(1,h),root(add(mul(x,x),mul(y,y)))),delta)),mul(mul(4,T),g2)))
 let b=ml?sub(F(39,100),sub(m,F(58,100))):max(0,sub(F(107,100),mul(F(122,100),m)))
 let v=mul(neg(h),sub(mul(e,x),mul(f,y))),w=mul(neg(h),add(mul(f,x),mul(e,y)))
 let A=root(add(mul(a,a),mul(b,b))),B=root(add(mul(v,v),mul(w,w)))
 let H=lt(m,F(96,100))?max(n,sub(F(219,100),mul(F(19,10),m))):min(F(4,10),mul(8,root(G)))
 let m1=lt(m,F(82,100))?sub(F(125,100),mul(F(36,10),sub(m,F(62,100)))):max(0,sub(F(34,10),mul(F(35,10),m)))
 m1=min(m1,div(mul(mul(F(28,10),a),a),H))
 if(ml){H=sub(F(108,100),mul(F(33,10),sub(m,F(58,100))));m1=sub(F(186,100),mul(8,sub(m,F(58,100))))}
 req(lt(0,H)&&le(H,2)&&le(0,m1)&&le(m1,mul(5,H))&&le(A,2)&&le(B,2))
 function coefs(i,j,t){
    let x=add(mul(r,sub(1,mul(t,t))),div(4,r))
    return [ sub(mul(i,x),mul(mul(4,j),t)), add(mul(j,x),mul(mul(4,i),t)), sub(mul(4,i),mul(mul(mul(F(3,2),j),r),t)), add(mul(4,j),mul(mul(mul(F(3,2),i),r),t)),mul(r,i),mul(r,j) ].map(fl)
 }
 let [U,V,L,M,J,K]=coefs(a,b,m), [U2,V2,L2,M2,J2,K2]=coefs(v,w,mul(2,m))
 let [u0,l0,j0]=[m1,mul(4,H),mul(r,H)].map(e=>fl(e)*S)
 let sum=0n, penalty=fl(mul(mult,F(5,2)))*S
 for(let [x,y,t1,t2] of rows){
   let lin=U*x+V*y+U2*t1+V2*t2-u0
   let quad=l0-L*x-M*y-L2*t1-M2*t2
   let cub=j0-J*x-K*y-J2*t1-K2*t2
   sum+=upper(lin,quad,cub,low,penalty)
 }
 let W=F(sum,128n*S)
 let rms=root(div(D,3))
 let err=add(mul(F(32,100000),add(mul(add(mul(7,A),mul(40,B)),rms),mul(add(mul(F(15,10),A),mul(8,B)),D))),F(1,100000000))
 err=add(err,mul(dv,add(mul(add(mul(5,A),mul(12,B)),rms),mul(add(div(A,2),B),D))))
 err=add(err,mul(dr,add(add(mul(add(mul(F(625,100),A),mul(F(925,100),B)),rms),mul(add(div(A,2),B),D)),div(mul(add(add(A,B),H),D),r0))))
 err=add(err,mul(mult,sub(u,z0)))
 let d=le(n,H)?D:F(1,32)
 let slack=sub(sub(add(sub(mul(2,n),mul(u,f)),mul(sub(n,H),d)),W),err)
 return slack
}

function main(ii){
 let [a,b,low,z,data]=cases[ii],z0=F(z,10000),n=0,small=1,num=0
 function cover(l,u,p,q,depth){
   let val=check(l,u,p,q,BigInt(low),z0);num++
   if(lt(F(1,100000),val)){small=Math.min(small,approx(val));n++;return}
   req(depth<5)
   let m=div(add(l,u),2),r=div(add(p,q),2)
   for(let [x,y] of [[l,m],[m,u]])for(let [t,w] of [[p,r],[r,q]])cover(x,y,t,w,depth+1)
 }
 for(let i=a;i<b;i++)for(let j=z;j<10000;j+=20)cover(F(j,10000),F(Math.min(j+20,10000),10000),F(i,100),F(i+1,100),0)
 report([ii,n,small,num]);return n
}


let prev=80,count=0
req(le(sq(r0),F(16,25))&&le(F(1,32),div(F(16,25),add(10,mul(16,F(16,25))))))
for(let i=0;i<cases.length;i++){
 let [l,u,low,z,data]=cases[i]
 req(prev===l && l<u && [6,10].includes(low) && 5000<z && z<10000)
 report(['phase',i,phase(F(l,100),F(u,100),BigInt(low),F(z,10000),data)])
 count+=main(i)
 prev=u
}
req(prev===100&&count===7568)
report(['Part D ok',count])
```

</details>

<details>
<summary>Part E, binary64 enclosures</summary>

```js
// Round 5. Standalone checker for Part E, binary64.
// No external packages. Run with Node.js, one segment at a time.
"use strict";
const {abs,min,max}=Math,eps=1e-10;
function assert(ok){if(!ok) throw Error("failed guard")}
const ex=[];
for(let i=-4;i<=192;i++){
 let v=1;
 for(let j=28;j>0;j--) v=1+v*i/(64*j);
 ex[i]=v;
}
const em=ex[-2]+eps, em2=ex[-4]+eps;
// Backward enclosure with time step 1/64. X=x/128, Y=y/64, Z=V/32
// include the exponential shift of E2. A negative upper bound excludes.
function back(K,V,R,top,e,f){
 let X=1/64,Y=R/64,Z=V/32;
 for(let j=0;j<192;j++){
   if(top){
    let a=(ex[j+1]+eps)*Z/2-(K+1)/64+eps;
    let J=a>=1?21:min(21,X*(1+a+a*a)+eps), C=max(X,J);
    Y=max(0,Y-(4*C+max(e*(Z-4*C),f*(Z-4*C)))/128-eps);
    Z=Z-Y/32+eps;
    if(Z<0)return false;
    X=J;
   }else{
    let Z0=max(0,Z-Y/32-eps);
    let a=(ex[j]-eps)*Z0/2-(K+1)/64-eps;
    let J=min(21,max(0,X*(1+a)-eps)),C=min(X,J);
    Y=Y-(4*C+min(e*(Z0-4*C),f*(Z0-4*C)))/128+eps;
    if(Y<0)return false;
    Z=Z0;X=J;
   }
 }
 return true;
}
function limits(l,u,b,c,e,f){
 let lo=0,hi=2;
 for(let i=0;i<9;i++){
   let m=(lo+hi)/2;
   if(back(u,b,m,false,e,f))hi=m;else lo=m;
 }
 let y=lo;lo=0;hi=2;
 for(let i=0;i<9;i++){
   let m=(lo+hi)/2;
   if(back(l,c,m,true,e,f))lo=m;else hi=m;
 }
 return [y,hi];
}
// Whole-step growth of the positive comparison system in E4.
let M,N,P;
function comp(x,e,f){
 let m=M,n=N,p=P;
 for(let j=1;j<=5;j++){
   let v=(m+n)/(32*j), w=(n+4*p+max(e*(m-4*p),f*(m-4*p)))/(32*j);
   p=x*m/j; m=v;n=w;
   M+=m;N+=n;P+=p;
 }
 let h=max(m,n/8,p/16)*.12;
 M=(M+h)*em2+eps;N=(N+8*h)*em2+eps;P=(P+16*h)*em2+eps;
 return max(M,N,4*P);
}
const Q=new Float64Array(5),X=new Float64Array(30),Y=new Float64Array(30),V=new Float64Array(30),W=new Float64Array(30);
const xs=new Float64Array(6),ws=new Float64Array(6);
function rad(A,i=0){return abs(A[i+1])+abs(A[i+2])+abs(A[i+3])+abs(A[i+4])}
function norm(A,i=0){return abs(A[i])+rad(A,i)}
function excl(U,B,b,l,e,f){
 if(max(U,B)+1e-7>=b)return false;
 if(b>=2)return true;
 let d=l-b, g=1-e, v=max(U,f*b);
 if(d<=0)return false;
 if(max(v,B)+2*g/((1+d)*(1+d))+1e-7<b)return true;
 let t=(b-v)*d, w=v-f*b,r=max(0,2*g-t-w);
 return r*r+1e-7<4*t*w;
}
let stats=[0,0,0,0,0,0,0,0];
function pulse(l,u,b,c,y,z,e,f){
 X[0]=M=N=1/64;P=1/256;
 for(let i=1;i<5;i++)X[i]=0;
 Y[0]=(y+z)/128;Y[3]=(z-y)/128;Y[1]=Y[2]=Y[4]=0;
 V[0]=(b+c)/64;V[2]=(c-b)/64;V[1]=V[3]=V[4]=0;
 Q.fill(0);
 let L=(l+u)/64,dL=(u-l)/64,E=(e+f)/2,A=(f-e)/2,g=1-e;
 let rx=0,ry=0,rv=0,rq=0, crossed=false;
 let limit=400;
 for(let k=0;k<limit;k++){
  W[0]=L-V[0];W[1]=dL-V[1];for(let i=2;i<5;i++)W[i]=-V[i];
  let xa=rad(X),wa=rad(W),loss=0,sx=0,sw=0;
  xs[0]=abs(X[0])+xa;ws[0]=abs(W[0])+wa;
  let sa=xs[0],sb=ws[0],sc=norm(Y);
  if(!(sa<=11&&sb<=11&&sc<=11))return 0;
  for(let i=0;i<25;i+=5){
   let j=i/5+1;
   let z0=0,z1=0,z2=0,z3=0,z4=0;
   for(let a=0;a<=i;a+=5){
    let r=i-a,m=X[a],n=W[r];
    z0+=m*n;z1+=X[a+1]*n+m*W[r+1];z2+=X[a+2]*n+m*W[r+2];
    z3+=X[a+3]*n+m*W[r+3];z4+=X[a+4]*n+m*W[r+4];
   }
   X[i+5]=z0/j;X[i+6]=z1/j;X[i+7]=z2/j;X[i+8]=z3/j;X[i+9]=z4/j;
   for(let a=i;a<i+5;a++){
    Q[a-i]+=W[a]/j;
    let J=V[a]-4*X[a];
    if(a>i)loss+=abs(J);
    Y[a+5]=(4*X[a]-2*Y[a]+E*J+(a===i+4?A*(V[i]-4*X[i]):0))/(64*j);
    V[a+5]=(2*Y[a]-V[a])/(32*j);
    W[a+5]=-V[a+5];
   }
   let r=rad(X,i+5),v=rad(W,i+5);
   xa+=r;wa+=v;xs[j]=abs(X[i+5])+r;ws[j]=abs(W[i+5])+v;
   sa+=xs[j];sb+=ws[j];sc+=norm(Y,i+5);
   if(!(sa<=11&&sb<=11&&sc<=11))return 0;
   if(i>0){sx+=xs[j];sw+=ws[j]}
  }
  let oldY=Y[0]+rad(Y),oldV=V[0]+rad(V);
  for(let i=5;i<30;i++){
   let j=i%5; X[j]+=X[i];Y[j]+=Y[i];V[j]+=V[i];
  }
  let xm=max(xs[0],norm(X))+sx+eps, wm=max(W[0],L-V[0])+wa+sw+eps;
  let r=0,dx=xa*wa+eps;
  for(let j=0;j<=5;j++){r+=ws[5-j];dx+=xs[j]*r/6}
  let dy=A*loss/64+(4*xs[5]+2*norm(Y,25)+f*(ws[5]+4*xs[5]))/384+eps;
  let dv=(2*norm(Y,25)+ws[5])/192+eps;
  if(!(dx<1&&dy<.05&&dv<.05&&xm<10))return 0;
  let y1=(ry+dy+f*(rv+dv)/64)*2048/2047+eps, v1=rv+dv+y1/16+eps;
  let den=1-max(0,wm+v1+g*(rx+.25)/255)-g*xm/255;
  if(!(den>.2))return 0;
  let tx=(rx+dx+xm*v1)/den+eps;
  if(!(tx<rx+.25))return 0;
  let ty=y1+g*tx*16/255+eps,tv=rv+dv+ty/16+eps;
  den=1-wm-tv;
  if(!(den>.2))return 0;
  rx=rx/den+(dx+xm*tv)/min(1,den)+eps;
  ry=ry*32/33+dy+g*tx/16+f*tv/64+eps;
  rv=rv*32/33+dv+ty/16+eps;
  rq+=tv+ws[5]/6+eps;
  if(!(max(rx,ry,rv)<1&&xm+tx+eps<10))return 0;
  let G=comp(xm+tx+eps,e,f);
  if(!(G<16))return 0;
  let xx=X[0]+rad(X)+rx+eps, U=(Y[0]+rad(Y)+ry)*64+eps,B=(V[0]+rad(V)+rv)*32+eps;
  if((k+1)*(k+1)*(1-e)>=40425){ // (2 pi * 32)^2 > 40425
   let yu=oldY+ty+g*(xm+tx)/16+f*14/64+eps;
   if(!(xm+tx+eps<1/64||yu+eps<y/64||oldV+tv+yu/16+eps<b/32))return 0;
  }
  if(xx<1/64){
   crossed=true;
   if(G<1/64)return 1;
   if(excl(U,B,b,l,e,f))return 2;
   if(k===127&&l>=3.5&&V[0]-rad(V)-rv>U/32+eps)
     return tail(k+1,L,dL,U,B,ry,rv,rq,b,l,e,f,xx);
  }
  if(crossed&&X[0]-rad(X)-rx>1/64+eps)return 3;
 }
 return 0;
}

// Precompute lower bounds on the two integrated homogeneous kernels.
const ia=[],ib=[],ic=[],id=[];
let ep=1;
for(let k=1;k<=512;k++){
 ep*=em;
 let s=k/32;
 ia[k]=max(0,1-ep-1e-8);ib[k]=max(0,1-ep*(1+s)-1e-8);
 ic[k]=max(0,1-ep*(1+s+s*s/2)-1e-8);
 id[k]=max(0,1-ep*(1+s+s*s/2+s*s*s/6)-1e-8);
}
function tail(t,L,dL,U,B,ry,rv,rq,b,l,e,f,last){
 for(let k=1;k<=512;k++){
  let a=32*(ia[k]+e*ic[k]),r=64*(ib[k]+e*id[k]);
  let z=Q[0]+k*L-a*V[0]-r*Y[0]+a*rv+r*ry+rq+1e-7;
  for(let i=1;i<5;i++)z+=abs(Q[i]+(i===1?k*dL:0)-a*V[i]-r*Y[i]);
  let h=max(-128,min(z,0))/128;
  let v=1+h*(1+h*(1+h*(1+h/4)/3)/2);
  for(let i=0;i<7;i++)v*=v;
  let x=v/64+eps,w=max(x,last);last=x;
  if((t+k)*(t+k)*(1-e)>=40425&&!(w<1/64))return 0;
  w=min(w,1/64);
  let F=128*w*(1-e)+f*max(2,U,B);
  B=(B+U/32)*em+(1-(em-2*eps)*33/32)*F+1e-8;
  U=U*em+(1-(em-2*eps))*F+1e-8;
  let G=comp(w,e,f);
  if(!(G<16&&max(U,B)<512&&min(U,B)>=0))return 0;
  if(G<1/64)return 4;
  if(excl(U,B,b,l,e,f))return 5;
 }
 return 0;
}
let worst=0,attempt=0,failed=0,cut=0;
function solve(l,u,b,c,y,z,e,f,d){
 if(b>=u||c*(u*u+2*u+1-e)+1e-7<2*(1-f)||z*(u+1)+1e-7<2*(1-f))return;
 if(d%2===0){
  let [a,w]=limits(l,u,b,c,e,f);
  y=max(y,a);z=min(z,w);
 }
 if(y>z){cut++;return}
 attempt++;
 let r=pulse(l,u,b,c,y,z,e,f);
 if(r){stats[r]++;worst=max(worst,d);return}
 if(d>=18){
  if(failed++<3) report([l,u,b,c,y,z,e,f]);
  return;
 }
 let h=(u-l),v=c-b,rw=(z-y)*.85,a=(f-e)*2.5,m=max(h,v,rw,a);
 if(m===v){
  solve(l,u,b,(b+c)/2,y,z,e,f,d+1);
  solve(l,u,(b+c)/2,c,y,z,e,f,d+1);
 }else if(m===h){
  solve(l,(l+u)/2,b,c,y,z,e,f,d+1);
  solve((l+u)/2,u,b,c,y,z,e,f,d+1);
 }else if(m===a){
  solve(l,u,b,c,y,z,e,(e+f)/2,d+1);
  solve(l,u,b,c,y,z,(e+f)/2,f,d+1);
 }else{
  solve(l,u,b,c,y,(y+z)/2,e,f,d+1);
  solve(l,u,b,c,(y+z)/2,z,e,f,d+1);
 }
}
function segment(i,j,o=14,p=47){
 for(let n=i;n<j;n++){
  for(let a=o;a<p;a+=4)
   for(let b=0;b<=n;b++)
    solve(n/8,(n+1)/8,b/8,(b+1)/8,0,2,a/128,min(p,a+4)/128,0);
 }
 report([i,j,o,p,stats,attempt,cut,worst,failed]);
}
function report(z){if(typeof text==="function")text(z);else console.log(z)}

for(let [i,j,o,p] of [[22,28,0,14],[22,28,14,30],[22,28,30,42],[22,28,42,47],
                      [28,36,0,47],[36,48,0,47],[48,90,0,47]]){
 stats.fill(0);attempt=cut=failed=worst=0;
 segment(i,j,o,p);assert(failed===0);
}
```

</details>

<details>
<summary>Part J1, exact harmonic bounds</summary>

```js
// Standalone Part J1 replay. Run with Node.js 18 or newer.
// Bound tests are exact. Decimal approximations serve only for reporting.
const cases=[[66, 68, 5, 5810, [-24557, -15638, 6813, 27376, -3438, -8339, -4490, 3135, 2118, -3067, -658, -196, 1299, 350, -198, 61, -11, 391, 29981, 166257]], [68, 72, 5, 5850, [-23445, -15533, 5488, 27023, -2988, -8223, -4403, 2659, 2405, -2647, -528, -160, 1106, 547, -219, 37, -90, 308, 29701, 160652]], [72, 80, 5, 5960, [-21315, -14774, 3111, 27124, -2742, -8162, -4431, 1717, 2778, -2288, -400, -58, 912, 803, -289, -2, -180, 246, 28030, 148402]]]
function report(x){if(typeof text==='function')text(x);else console.log(x)}
const scale=10n**12n,S=scale;
function req(a){if(!a)throw Error("assertion failed")}
function integer(x){return typeof x==='number'?BigInt(x):x}
function norm(n,d=1n){
 if(d===0n)throw Error("division by zero")
 if(d<0n){n=-n;d=-d}
 if(n===0n)return [0n,1n]
 if(d>1n<<384n){let a=n<0n?-n:n,b=d;while(b){let r=a%b;a=b;b=r} n/=a;d/=a}
 return [n,d]
}
function F(n,d=1n){return Array.isArray(n)?n:norm(integer(n),integer(d))}
function add(a,b){a=F(a);b=F(b);return norm(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}
function sub(a,b){a=F(a);b=F(b);return norm(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}
function mul(a,b){a=F(a);b=F(b);return norm(a[0]*b[0],a[1]*b[1])}
function div(a,b){a=F(a);b=F(b);return norm(a[0]*b[1],a[1]*b[0])}
function sq(a){return mul(a,a)}
function neg(a){a=F(a);return [-a[0],a[1]]}
function lt(a,b){a=F(a);b=F(b);return a[0]*b[1]<a[1]*b[0]}
function le(a,b){return !lt(b,a)}
function max(...x){return x.reduce((a,b)=>lt(a,b)?b:a)}
function min(...x){return x.reduce((a,b)=>lt(a,b)?a:b)}
function fd(n,d){return n<0n?(n-d+1n)/d:n/d}
function fl(x){x=F(x);return fd(S*x[0],x[1])}
function isqrt(n){
 if(n<0n)throw Error('negative sqrt')
 if(n<=1n)return n;
 let x=1n<<BigInt((n.toString(2).length+1)>>1),y;
 while((y=(x+n/x)>>1n)<x)x=y
 return x
}
function sqrt_down(x){x=F(x);return F(isqrt(S*S*x[0]/x[1]),S)}
function root(x){x=F(x);return F(isqrt(S*S*x[0]/x[1])+1n,S)}
function approx(x){return Number(fl(x))/1e12}
function grid(){
 let c=F(0);for(let i=0;i<5;i++)c=sqrt_down(div(add(1,c),2))
 let s=sqrt_down(sub(1,sq(c)));req(lt(F(4,100),s)&&lt(s,F(1,10)))
 let x=S,y=0n,out=[]
 for(let i=0;i<128;i++){
  out.push([x,y,fd(x*x-y*y,S),fd(2n*x*y,S)])
  let z=fd(c[0]*x-s[0]*y,S)
  y=fd(s[0]*x+c[0]*y,S);x=z
 }
 return out
}
function cubic(A,B,C,low,end=0n){
 req(C>0n);
 function val(n){return -fd(n*(100n*A+n*(10n*B-n*C)),1000n*S)}
 let top=val(low)
 if(end){let t=val(end);if(t>top)top=t}
 let disc=B*B+3n*A*C
 if(disc<=0n)return top;
 let h=isqrt(disc)+1n;
 if(10n*(h-B)<-3n*low*C||(end&&10n*(h-1n-B)>-3n*end*C))return top;
 let out=-fd(3n*B*disc-B*B*B-2n*h*disc,27n*C*C*S)
 return out>top?out:top
}
const rows=grid(),D=F(1,2), r0=F(33,50);
req(rows.every(([x,y,t,u])=>x*x+y*y<=S*S&&t*t+u*u<=S*S));

function phase(lo,hi,low,z0,data){
 let g=F(data.at(-2),100000),a1=F(data.at(-1),100000),delta=F(1,1000);
 req(le(mul(hi,100n+low*low),20n*low)&&lt(0,g)&&lt(0,a1))
 for(let k=0;k<3;k++){
  let sum=0;
  for(let j=0;j<data.length-2;j+=2)sum+=(Math.abs(data[j])+Math.abs(data[j+1]))*(j/2+1)**k
  req(sum<[2,3,9][k]*100000)
 }
 let minmargin=1;
 for(let i=-256;i<=256;i++)for(let sign of [1,-1]){
  let x=F(sign*(65536-i*i),65536+i*i),y=F(sign*512*i,65536+i*i);
  let u=F(1),v=F(0),J=F(1);
  for(let j=0;j<data.length-2;j+=2){
   [u,v]=[sub(mul(u,x),mul(v,y)),add(mul(u,y),mul(v,x))]
   J=add(J,div(add(mul(data[j],u),mul(data[j+1],v)),100000))
  }
  let B=sub(add(mul(4,g),mul(mul(J,F(3,2)),add(1,x))),delta)
  for(let p of [lo,hi])for(let r of [lo,hi]){
    let A=sub(a1,mul(J,add(div(add(1,x),p),mul(F(3,2),y))))
    let s=cubic((1n+fl(A))*S,fl(B)*S,fl(mul(g,r))*S,low)
    let margin=sub(sub(sub(sub(J,mul(g,D)),z0),delta),F(s+2n,S))
    req(lt(0,margin));minmargin=Math.min(minmargin,approx(margin))
  }
 }
 return minmargin
}
function check(l,u,p,q,low,z0){
 let m=div(add(l,u),2),r=div(add(p,q),2),dv=div(sub(u,l),2),dr=div(sub(q,p),2),t=mul(l,l),z=mul(u,u)
 function symbol(j){
   let x=mul(r,sub(1,mul(mul(mul(j,j),m),m))),y=mul(mul(2,j),m)
   return [ div(x,add(mul(x,x),mul(y,y))), div(neg(y),add(mul(x,x),mul(y,y))) ]
 }
 let [e,f]=symbol(1)
 e=mul(add(2,D),e)
 f=neg(add(m,mul(add(2,D),f)))
 let turn=max(0,mul(F(65,100),sub(F(92,100),m)))
 let near=lt(m,F(78,100))
 if(near)turn=sub(F(12,100),mul(F(38,100),sub(m,F(6,10))))
 ;[e,f]=[ add(e,mul(turn,f)), sub(f,mul(turn,e)) ]
 let den=root(add(mul(e,e),mul(f,f)))
 e=div(e,den);f=div(f,den);
 req(le(0,e)&&le(0,f)&&le(add(mul(e,e),mul(f,f)),1))
 let n=add(div(mul(mul(e,p),sub(1,z)),add(mul(mul(p,p),sq(sub(1,z))),mul(4,z))),mul(f,min(div(mul(2,l),add(mul(mul(q,q),sq(sub(1,t))),mul(4,t))),div(mul(2,u),add(mul(mul(q,q),sq(sub(1,z))),mul(4,z))))))
 function c(j){return add(mul(mul(4,q),q),div(add(mul(mul(mul(mul(sq(add(mul(2,j),1)),t),t),q),q),mul(4,t)),mul(sub(mul(mul(j,j),t),1),sub(mul(sq(add(j,1)),t),1))))}
 let G=div(sub(1,t),add(mul(mul(p,p),sq(sub(1,t))),mul(4,t)))
 let g2=div(sub(mul(4,t),1),add(mul(mul(q,q),sq(sub(mul(4,z),1))),mul(16,z)))
 let R=max(add(add(mul(2,q),F(7,100)),mul(4,sq(sub(m,F(62,100))))),add(add(mul(2,q),F(8,100)),mul(F(16,10),sub(m,F(7,10)))),add(add(mul(2,q),F(24,100)),mul(3,sub(m,F(8,10)))),div(F(54,100),root(G)))
 if(lt(l,F(61,100))){
   let gap=max(0,sub(F(6,10),l))
   R=max(R,add(add(add(mul(2,q),F(79,1000)),mul(F(16,10),gap)),mul(43,sq(gap))))
 }
 if(lt(m,F(65,100))){
   let gap=max(0,sub(F(62,100),l))
   R=max(R,add(add(add(mul(2,q),F(78,1000)),mul(F(19,10),gap)),mul(15,sq(gap))))
 }
 let T=div(add(R,sqrt_down(sub(mul(R,R),c(8)))),2)
 req(le(div(c(8),4),mul(T,sub(R,T))))
 for(let j=7;j>=2;j--){
   req(lt(0,T))
   T=sub(R,div(c(j),mul(4,T)))
 }
 req(lt(0,T))
 let h=max(0,min(1,max(sub(F(331,100),mul(F(387,100),m)),sub(F(271,100),mul(3,m)))))
 if(near)h=min(1,sub(1,mul(F(333,100),sub(m,F(62,100)))))
 req(le(0,h)&&le(h,1))
 let [x,y]=symbol(2),[X,Y]=symbol(-1)
 x=add(x,X);y=add(y,Y);
 let delta=add(div(mul(3,dr),mul(16,t)),mul(dv,add(div(mul(2,root(add(1,z))),add(mul(mul(p,p),sq(sub(1,t))),mul(4,t))),div(mul(4,root(add(1,mul(4,z)))),add(mul(mul(p,p),sq(sub(mul(4,t),1))),mul(16,t))))))
 let a=add(mul(R,G),div(sq(add(mul(sub(1,h),root(add(mul(x,x),mul(y,y)))),delta)),mul(mul(4,T),g2)))
 let b=max(0,sub(F(107,100),mul(F(122,100),m)))
 if(near)b=add(sub(F(24,100),mul(F(125,100),sub(m,F(58,100)))),mul(F(25,100),sub(r,F(67,100))))
 let v=mul(neg(h),sub(mul(e,x),mul(f,y))),w=mul(neg(h),add(mul(f,x),mul(e,y)))
 let A=root(add(mul(a,a),mul(b,b))),B=root(add(mul(v,v),mul(w,w)))
 let H=lt(m,F(96,100))?max(n,sub(F(219,100),mul(F(19,10),m))):min(F(4,10),mul(8,root(G)))
 let m1=lt(m,F(82,100))?sub(F(125,100),mul(F(36,10),sub(m,F(62,100)))):max(0,sub(F(34,10),mul(F(35,10),m)))
 m1=min(m1,div(mul(mul(F(28,10),a),a),H))
 if(near){
    H=sub(sub(F(145,100),mul(F(36,10),sub(m,F(6,10)))),mul(F(65,100),sub(r,F(66,100))))
    m1=sub(F(1025,1000),mul(F(37,10),sub(m,F(6,10))))
 }
 req(lt(0,H)&&le(H,2)&&le(0,m1)&&le(m1,mul(5,H))&&le(A,2)&&le(B,2))
 function coefs(i,j,t){
    let x=add(mul(r,sub(1,mul(t,t))),div(4,r))
    return [ sub(mul(i,x),mul(mul(4,j),t)), add(mul(j,x),mul(mul(4,i),t)), sub(mul(4,i),mul(mul(mul(F(3,2),j),r),t)), add(mul(4,j),mul(mul(mul(F(3,2),i),r),t)),mul(r,i),mul(r,j) ].map(fl)
 }
 let [U,V,L,M,J,K]=coefs(a,b,m), [U2,V2,L2,M2,J2,K2]=coefs(v,w,mul(2,m))
 let [u0,l0,j0]=[m1,mul(4,H),mul(r,H)].map(e=>fl(e)*S)
 let sum=0n
 for(let [x,y,t1,t2] of rows){
   let lin=U*x+V*y+U2*t1+V2*t2-u0
   let quad=l0-L*x-M*y-L2*t1-M2*t2
   let cub=j0-J*x-K*y-J2*t1-K2*t2
   sum+=cubic(lin,quad,cub,low)
 }
 let W=F(sum,128n*S)
 let rms=root(div(D,3))
 let err=add(mul(F(32,100000),add(mul(add(mul(8,A),mul(44,B)),rms),mul(add(mul(F(15,10),A),mul(8,B)),D))),F(1,100000000))
 err=add(err,mul(dv,add(mul(add(mul(5,A),mul(12,B)),rms),mul(add(div(A,2),B),D))))
 err=add(err,mul(dr,add(add(mul(add(mul(F(92,10),A),mul(F(122,10),B)),rms),mul(add(div(A,2),B),D)),div(mul(add(add(A,B),H),D),r0))))
 let d=le(n,H)?D:F(1,40)
 let slack=sub(sub(add(sub(mul(2,n),mul(u,f)),mul(sub(n,H),d)),W),err)
 return slack
}

function main(ii){
 let [a,b,low,z,data]=cases[ii],z0=F(z,10000),n=0,small=1,num=0
 function cover(l,u,p,q,depth){
   let val=check(l,u,p,q,BigInt(low),z0);num++
   if(lt(F(1,100000),val)){small=Math.min(small,approx(val));n++;return}
   req(depth<5)
   let m=div(add(l,u),2),r=div(add(p,q),2)
   for(let [x,y] of [[l,m],[m,u]])for(let [t,w] of [[p,r],[r,q]])cover(x,y,t,w,depth+1)
 }
 for(let i=a;i<b;i++)for(let j=z;j<10000;j+=20)cover(F(j,10000),F(Math.min(j+20,10000),10000),F(i,100),F(i+1,100),0)
 report([ii,n,small,num]);return n
}


let prev=66,count=0
req(le(sq(r0),F(7,16))&&le(F(1,40),div(F(7,16),add(10,mul(16,F(7,16))))))
for(let i=0;i<cases.length;i++){
 let [l,u,low,z,data]=cases[i]
 req(prev===l && l<u && low===5 && 5000<z && z<10000)
 report(['phase',i,phase(F(l,100),F(u,100),BigInt(low),F(z,10000),data)])
 count+=main(i)
 prev=u
}
req(prev===80&&count===3030)
report(['Part J1 ok',count])
```

</details>

<details>
<summary>Parts J2–J4, the additional section intervals</summary>

```js
// Standalone checker for the additional section band, binary64.
// Run with Node.js. Each row records the two K endpoints times 8,
// two eta endpoints times 128, result counts, attempts, empty
// intersections, maximum successful depth, and unresolved count.
// The result indices 1 to 5 denote direct stability, direct exclusion,
// recrossing, tail stability and tail exclusion respectively.
"use strict";
const {abs,min,max}=Math,eps=1e-10;
function assert(ok){if(!ok) throw Error("failed guard")}
const ex=[];
for(let i=-4;i<=192;i++){
 let v=1;
 for(let j=28;j>0;j--) v=1+v*i/(64*j);
 ex[i]=v;
}
const em=ex[-2]+eps, em2=ex[-4]+eps;
// Backward enclosure with time step 1/64. X=x/128, Y=y/64, Z=V/32
// include the exponential shift of E2. A negative upper bound excludes.
function back(K,V,R,top,e,f){
 let X=1/64,Y=R/64,Z=V/32;
 for(let j=0;j<192;j++){
   if(top){
    let a=(ex[j+1]+eps)*Z/2-(K+1)/64+eps;
    let J=a>=1?40:min(40,X*(1+a+a*a)+eps), C=max(X,J);
    Y=max(0,Y-(4*C+max(e*(Z-4*C),f*(Z-4*C)))/128-eps);
    Z=Z-Y/32+eps;
    if(Z<0)return false;
    X=J;
   }else{
    let Z0=max(0,Z-Y/32-eps);
    let a=(ex[j]-eps)*Z0/2-(K+1)/64-eps;
    let J=min(40,max(0,X*(1+a)-eps)),C=min(X,J);
    Y=Y-(4*C+min(e*(Z0-4*C),f*(Z0-4*C)))/128+eps;
    if(Y<0)return false;
    Z=Z0;X=J;
   }
 }
 return true;
}
function limits(l,u,b,c,e,f){
 let lo=0,hi=2;
 for(let i=0;i<9;i++){
   let m=(lo+hi)/2;
   if(back(u,b,m,false,e,f))hi=m;else lo=m;
 }
 let y=lo;lo=0;hi=2;
 for(let i=0;i<9;i++){
   let m=(lo+hi)/2;
   if(back(l,c,m,true,e,f))lo=m;else hi=m;
 }
 return [y,hi];
}
// Whole-step growth of the positive comparison system in E4.
let M,N,P;
function comp(x,e,f){
 let m=M,n=N,p=P;
 for(let j=1;j<=5;j++){
   let v=(m+n)/(32*j), w=(n+8*p+max(e*(m-8*p),f*(m-8*p)))/(32*j);
   p=x*m/j; m=v;n=w;
   M+=m;N+=n;P+=p;
 }
 let h=max(m,n/8,p/16)*.12;
 M=(M+h)*em2+eps;N=(N+8*h)*em2+eps;P=(P+16*h)*em2+eps;
 return max(M,N,8*P);
}
const Q=new Float64Array(5),X=new Float64Array(30),Y=new Float64Array(30),V=new Float64Array(30),W=new Float64Array(30);
const xs=new Float64Array(6),ws=new Float64Array(6);
function rad(A,i=0){return abs(A[i+1])+abs(A[i+2])+abs(A[i+3])+abs(A[i+4])}
function norm(A,i=0){return abs(A[i])+rad(A,i)}
function excl(U,B,b,l,e,f){
 if(max(U,B)+1e-7>=b)return false;
 if(b>=2)return true;
 let d=l-b, g=1-e, v=max(U,f*b);
 if(d<=0)return false;
 if(max(v,B)+2*g/((1+d)*(1+d))+1e-7<b)return true;
 let t=(b-v)*d, w=v-f*b,r=max(0,2*g-t-w);
 return r*r+1e-7<4*t*w;
}
let stats=[0,0,0,0,0,0,0,0];
function pulse(l,u,b,c,y,z,e,f){
 X[0]=1/128;M=N=1/64;P=1/512;
 for(let i=1;i<5;i++)X[i]=0;
 Y[0]=(y+z)/128;Y[3]=(z-y)/128;Y[1]=Y[2]=Y[4]=0;
 V[0]=(b+c)/64;V[2]=(c-b)/64;V[1]=V[3]=V[4]=0;
 Q.fill(0);
 let L=(l+u)/64,dL=(u-l)/64,E=(e+f)/2,A=(f-e)/2,g=1-e;
 let rx=0,ry=0,rv=0,rq=0, crossed=false;
 let limit=640;
 for(let k=0;k<limit;k++){
  W[0]=L-V[0];W[1]=dL-V[1];for(let i=2;i<5;i++)W[i]=-V[i];
  let xa=rad(X),wa=rad(W),loss=0,sx=0,sw=0;
  xs[0]=abs(X[0])+xa;ws[0]=abs(W[0])+wa;
  let sa=xs[0],sb=ws[0],sc=norm(Y);
  if(!(sa<=11&&sb<=11&&sc<=11))return 0;
  for(let i=0;i<25;i+=5){
   let j=i/5+1;
   let z0=0,z1=0,z2=0,z3=0,z4=0;
   for(let a=0;a<=i;a+=5){
    let r=i-a,m=X[a],n=W[r];
    z0+=m*n;z1+=X[a+1]*n+m*W[r+1];z2+=X[a+2]*n+m*W[r+2];
    z3+=X[a+3]*n+m*W[r+3];z4+=X[a+4]*n+m*W[r+4];
   }
   X[i+5]=z0/j;X[i+6]=z1/j;X[i+7]=z2/j;X[i+8]=z3/j;X[i+9]=z4/j;
   for(let a=i;a<i+5;a++){
    Q[a-i]+=W[a]/j;
    let J=V[a]-8*X[a];
    if(a>i)loss+=abs(J);
    Y[a+5]=(8*X[a]-2*Y[a]+E*J+(a===i+4?A*(V[i]-8*X[i]):0))/(64*j);
    V[a+5]=(2*Y[a]-V[a])/(32*j);
    W[a+5]=-V[a+5];
   }
   let r=rad(X,i+5),v=rad(W,i+5);
   xa+=r;wa+=v;xs[j]=abs(X[i+5])+r;ws[j]=abs(W[i+5])+v;
   sa+=xs[j];sb+=ws[j];sc+=norm(Y,i+5);
   if(!(sa<=11&&sb<=11&&sc<=11))return 0;
   if(i>0){sx+=xs[j];sw+=ws[j]}
  }
  let oldY=Y[0]+rad(Y),oldV=V[0]+rad(V);
  for(let i=5;i<30;i++){
   let j=i%5; X[j]+=X[i];Y[j]+=Y[i];V[j]+=V[i];
  }
  let xm=max(xs[0],norm(X))+sx+eps, wm=max(W[0],L-V[0])+wa+sw+eps;
  let r=0,dx=xa*wa+eps;
  for(let j=0;j<=5;j++){r+=ws[5-j];dx+=xs[j]*r/6}
  let dy=A*loss/64+(8*xs[5]+2*norm(Y,25)+f*(ws[5]+8*xs[5]))/384+eps;
  let dv=(2*norm(Y,25)+ws[5])/192+eps;
  if(!(dx<1&&dy<.05&&dv<.05&&xm<10))return 0;
  let y1=(ry+dy+f*(rv+dv)/64)*1024/1023+eps, v1=rv+dv+y1/16+eps;
  let den=1-max(0,wm+v1+2*g*(rx+.25)/255)-2*g*xm/255;
  if(!(den>.2))return 0;
  let tx=(rx+dx+xm*v1)/den+eps;
  if(!(tx<rx+.25))return 0;
  let ty=y1+2*g*tx*16/255+eps,tv=rv+dv+ty/16+eps;
  den=1-wm-tv;
  if(!(den>.2))return 0;
  rx=rx/den+(dx+xm*tv)/min(1,den)+eps;
  ry=ry*32/33+dy+g*tx/8+f*tv/64+eps;
  rv=rv*32/33+dv+ty/16+eps;
  rq+=tv+ws[5]/6+eps;
  if(!(max(rx,ry,rv)<1&&xm+tx+eps<10))return 0;
  let G=comp(xm+tx+eps,e,f);
  if(!(G<32))return 0;
  let xx=X[0]+rad(X)+rx+eps, U=(Y[0]+rad(Y)+ry)*64+eps,B=(V[0]+rad(V)+rv)*32+eps;
  if((k+1)*(k+1)*(1-e)>=40425){ // (2 pi * 32)^2 > 40425
   let yu=oldY+ty+g*(xm+tx)/8+f*14/64+eps;
   if(!(xm+tx+eps<1/128||yu+eps<y/64||oldV+tv+yu/16+eps<b/32))return 0;
  }
  if(xx<1/128){
   crossed=true;
   if(G<1/64)return 1;
   if(excl(U,B,b,l,e,f))return 2;
   if(k===127&&l>=3.625&&V[0]-rad(V)-rv>U/32+eps)
     return tail(k+1,L,dL,U,B,ry,rv,rq,b,l,e,f,xx);
  }
  if(crossed&&X[0]-rad(X)-rx>1/128+eps)return 3;
 }
 return 0;
}

// Precompute lower bounds on the two integrated homogeneous kernels.
const ia=[],ib=[],ic=[],id=[],ie=[],ig=[],ih=[],ii=[];
let ep=1;
for(let k=1;k<=896;k++){
 ep*=em;
 let s=k/32;
 ia[k]=max(0,1-ep-1e-8);ib[k]=max(0,1-ep*(1+s)-1e-8);
 ic[k]=max(0,1-ep*(1+s+s*s/2)-1e-8);
 id[k]=max(0,1-ep*(1+s+s*s/2+s*s*s/6)-1e-8);
 let term=1,t=1;
 for(let j=1;j<=7;j++){
  term*=s/j;t+=term;
  if(j>=4)[ie,ig,ih,ii][j-4][k]=max(0,1-ep*t-1e-8);
 }
}
function tail(t,L,dL,U,B,ry,rv,rq,b,l,e,f,last){
 for(let k=1;k<=896;k++){
  let a=32*(ia[k]+e*(ic[k]+e*(ie[k]+e*ih[k]))),r=64*(ib[k]+e*(id[k]+e*(ig[k]+e*ii[k])));
  let z=Q[0]+k*L-a*V[0]-r*Y[0]+a*rv+r*ry+rq+1e-7;
  for(let i=1;i<5;i++)z+=abs(Q[i]+(i===1?k*dL:0)-a*V[i]-r*Y[i]);
  let h=max(-128,min(z,0))/128;
  let v=1+h*(1+h*(1+h*(1+h/4)/3)/2);
  for(let i=0;i<7;i++)v*=v;
  let x=v/128+eps,w=max(x,last);last=x;
  if((t+k)*(t+k)*(1-e)>=40425&&!(w<1/128))return 0;
  w=min(w,1/128);
  let F=256*w*(1-e)+f*max(2,U,B);
  B=(B+U/32)*em+(1-(em-2*eps)*33/32)*F+1e-8;
  U=U*em+(1-(em-2*eps))*F+1e-8;
  let G=comp(w,e,f);
  if(!(G<32&&max(U,B)<512&&min(U,B)>=0))return 0;
  if(G<1/64)return 4;
  if(excl(U,B,b,l,e,f))return 5;
 }
 return 0;
}
let worst=0,attempt=0,failed=0,cut=0;
function solve(l,u,b,c,y,z,e,f,d){
 if(b>=u||c*(u*u+2*u+1-e)+1e-7<2*(1-f)||z*(u+1)+1e-7<2*(1-f))return;
 if(d%2===0){
  let [a,w]=limits(l,u,b,c,e,f);
  y=max(y,a);z=min(z,w);
 }
 if(y>z){cut++;return}
 attempt++;
 let r=pulse(l,u,b,c,y,z,e,f);
 if(r){stats[r]++;worst=max(worst,d);return}
 if(d>=18){
  if(failed++<2) report([l,u,b,c,y,z,e,f]);
  if(failed>5)throw Error();return;
 }
 let h=(u-l),v=c-b,rw=(z-y)*.85,a=(f-e)*2.5,m=max(h,v,rw,a);
 if(m===v){
  solve(l,u,b,(b+c)/2,y,z,e,f,d+1);
  solve(l,u,(b+c)/2,c,y,z,e,f,d+1);
 }else if(m===h){
  solve(l,(l+u)/2,b,c,y,z,e,f,d+1);
  solve((l+u)/2,u,b,c,y,z,e,f,d+1);
 }else if(m===a){
  solve(l,u,b,c,y,z,e,(e+f)/2,d+1);
  solve(l,u,b,c,y,z,(e+f)/2,f,d+1);
 }else{
  solve(l,u,b,c,y,(y+z)/2,e,f,d+1);
  solve(l,u,b,c,(y+z)/2,z,e,f,d+1);
 }
}
function segment(i,j,o=46,p=72){
 for(let n=i;n<j;n++){
  for(let a=o;a<p;a+=4)
   for(let b=0;b<=n;b++)
    solve(n/8,(n+1)/8,b/8,(b+1)/8,0,2,a/128,min(p,a+4)/128,0);
 }
 report([i,j,o,p,stats,attempt,cut,worst,failed]);
}
function report(z){if(typeof text==="function")text(z);else console.log(z)}

for(const seg of [[20,23],[23,29],[29,40],[40,56],[56,98]]) {
  stats.fill(0);attempt=cut=failed=worst=0;
  segment(...seg);assert(!failed);
}
```

</details>
