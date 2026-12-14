# Three planar quadratic reactions admit at most one positive limit cycle

**Claim.** A two-species mass-action network with at most three reactions and at most two molecules in each reactant complex has at most one limit cycle in the open positive quadrant. If it exists it is hyperbolic. Product complexes may have arbitrary molecularity. In particular, two or three isolated positive cycles require at least four reactions.

This argument recovers the relevant source sets from Banaji, Boros and Hofbauer and applies a classical Liénard uniqueness criterion as stated by Zegeling. A small exact polynomial certificate for one case is included. The claim concerns isolated cycles. Period annuli are allowed.

## Reduction

Each positive periodic orbit of a planar quadratic field surrounds exactly one equilibrium with nonreal eigenvalues. Indeed, if an enclosed equilibrium $p$ had a real eigenvector $u$, then $\det(u,F(p+tu))=Ct^2$. The line would be invariant or every crossing would have the same direction. Either possibility contradicts enclosure. Thus every enclosed equilibrium is nondegenerate of index one, and the index sum is one.

A positive equilibrium and a nonsingular Jacobian require at least three distinct source monomials. With two or fewer monomials the coefficient vectors would have to be linearly dependent. The Dulac multiplier $1/(xy)$ forces a positive coefficient of $x^2$ in $\dot x$ or of $y^2$ in $\dot y$. Indeed, writing $F=(P,R)$, with $P_{20}$ and $R_{02}$ the respective pure quadratic coefficients, gives
$$
 \operatorname{div}\left(\frac{F}{xy}\right)
 =\frac{P_{20}}{y}+\frac{R_{02}}{x}
 -\frac{P(0,y)}{x^2y}-\frac{R(x,0)}{xy^2}.
$$
Every term in the two boundary polynomials has nonnegative coefficient. Hence this divergence is nonpositive if both pure quadratic coefficients are nonpositive. Identically vanishing divergence gives a Hamiltonian field on the open quadrant, which also precludes isolated cycles.

After species exchange assume the coefficient of $x^2$ in $\dot x$ is positive. Without $xy$ the monomial $x$ is necessary to balance the first equation. In this case both off-diagonal derivatives are nonnegative throughout the quadrant, which excludes nonreal eigenvalues. With $xy$, a third monomial $x$ gives an affine field after division by $x$, precluding isolated cycles. A third monomial $y^2$ gives a homogeneous field and hence a singular Jacobian at every positive equilibrium. This leaves precisely
$$
 \{x^2,xy,y\}\quad\text{or}\quad \{x^2,xy,1\},
$$
the two possible source sets in cases 9 and 10 of [Banaji, Boros and Hofbauer, *Oscillations in three-reaction quadratic mass-action systems*, §4, Theorem 3](https://doi.org/10.1111/sapm.12639).

Scale an enclosed positive equilibrium to $(1,1)$ by positive diagonal scaling and normalize the coefficient of $x^2$ in $\dot x$ to one by time scaling. Write $p=1+c$. In case 9 we obtain
$$
 \dot x=x^2-pxy+cy,\qquad
 \dot y=d x^2+e xy-(d+e)y,\qquad c,d\ge0.
 \tag{9}
$$
In case 10 we obtain
$$
 \dot x=x^2-pxy+c,\qquad
 \dot y=d x^2-e xy+e-d,\qquad c\ge0,\quad e\ge d\ge0.
 \tag{10}
$$
The signs follow from nonnegativity of a species' production coefficient when it is absent from a reactant. In (10), positive determinant requires $pd-e>0$, hence $c>0$.

An additional integer restriction in (9) is important. Set $h=d+e$. If $c>0$ and $h>0$, the reaction from $Y$ has change vector $(m,-1)$ with integer $m\ge1$. The reaction from $X+Y$ has change vector $(-1,n)$ with integer $n\ge-1$. Let $\rho>0$ be the ratio of the two original equilibrium concentrations, first species over second. Diagonal scaling gives
$$
 h=\rho c/m,\qquad e=\rho p n.
$$
Since $e\le h$ and $p>c$, either $n=0$ and $e=0$, or $n=-1$ and $p h\le c d$. If $c>0$ and $h\le0$, then $e\le0$ directly. We use only these consequences of the integer restrictions. When $c=0$ no restriction on the sign of $e$ is needed. Positive determinant then gives $h>0$, and (11) below reduces to $Q=-\tau/(x-1)-h/x$ on $x>0$.

## The two Liénard systems

In either case write $\dot x=B(x)-A(x)y$. In (9), $A=px-c$, $B=x^2$. In (10), $A=px$, $B=x^2+c$. Every positive equilibrium has $A>0$ because $B=Ay>0$. Every positive periodic orbit lies in $A>0$, since the line $A=0$ has constant horizontal velocity and the enclosed equilibrium lies to its right. With $w=B/A-y$ and $ds=A\,dt$, the field becomes
$$
 x'=w,\qquad w'=-g(x)-f(x)w.
$$
Write $F(x)=\int_1^x f(s)\,ds$, $q=f/g$ and let $\tau$ be the original normalized trace. In (9), write $\Delta=pd+e=cd+h>0$ for the determinant. Direct differentiation gives
$$
\begin{aligned}
 \tau&=1-c-d,&
 f&=\frac{-(1+e)+\Delta/A+c^2/A^2}{p},&
 g&=\frac{\Delta x^2(x-1)}{A^2},\\
 Q:=\Delta q&=-\frac{\tau}{x-1}-\frac{C}{x}+\frac{B_0}{x^2},&
 C&=2c+d+pe=2c-cd+ph,& B_0&=ch .
\end{aligned}
\tag{11}
$$
In (10), writing $D_0=pd-e>0$, we have
$$
 \tau=1-c-e,\quad
 f=\frac{e-1+c/x^2}{p},\quad
 g=\frac{D_0(x-1/x)}{p^2},\quad
 Q:=\frac{D_0}{p}q=-\frac c x-\frac{\tau x}{x^2-1}.
\tag{12}
$$
In both cases $g$ vanishes only at 1, proving uniqueness of the positive equilibrium. Also $g$ has the sign of $x-1$, $f$ decreases strictly and $f(1)=-\tau$ in (9), $f(1)=-\tau/p$ in (10).

## Nonpositive trace

If $f-Kg\ge0$ throughout the strip for a constant $K$, the multiplier $\exp(-K(w+F))$ yields divergence $-(f-Kg)\exp(-K(w+F))$, excluding isolated cycles. Equivalently it suffices to separate the values of $q$ on the left of 1 from those on the right, with left values smaller. In (10) this separation follows from (12) with separator $-c$ for $Q$.

In (9) if $e\le-1$, then $f>0$. Otherwise use $t=1-1/x$ and write $Q(t)$ for the expression in this variable. The interval becomes $(-1/c,1)$ with infinite left endpoint for $c=0$. For $0<u<1/c$ and $0<v<1$,
$$
 \frac{Q(v)-Q(-u)}{v+u}
 =\frac{-\tau}{uv}+C-2B_0+B_0(v-u).
\tag{13}
$$
When $c=0$ this is positive since $C=\Delta>0$. For $c>0$ and $h\le0$, we have $d<1$ from $e>-1$, and $h>-cd$. The right side is at least $C-B_0=2c-cd+h>0$. For $c>0$ and $h>0$, use $h\le d$ and $u<1/c$. The right side is bounded below by
$$
 c\big[(-\tau)(1/v-1)+1+c-h(1-v)\big]
 \ \ge\ c\big[1+c+(c-1)(1-v)\big]>0.
$$
This proves the required separation.

## Positive trace and the uniqueness criterion

Now suppose $\tau>0$. On the strip $(r,\infty)$, where $r=c/p$ in (9) and $r=0$ in (10), there is a single zero $x_f<1$ of $f$. The function $F$ tends to $-\infty$ at both ends. Indeed, $f$ decreases to a strictly negative constant on the right. Its positive singularity at the left endpoint has order two, except in (9) with $c=0$ where $f=h/x-(1+e)$ and the integral diverges logarithmically. It has one zero $x_0$ in $(r,x_f)$ in addition to 1. For each $a\in(r,x_0)$ there is a unique $b=b(a)>1$ with $F(a)=F(b)$. Every matching pair with $a<1<b$ arises this way.

We will verify
$$
 q'(x)>0\quad(x>1),\qquad
 \frac{q'(a)}{g(a)}<\frac{q'(b)}{g(b)}
 \quad\text{whenever }r<a<1<b,\ q(a)=q(b).
\tag{14}
$$
These imply uniqueness of a pair matching both $F$ and $q$. At each zero of $q(a)-q(b(a))$, its derivative equals
$$
 g(a)\left(\frac{q'(a)}{g(a)}-\frac{q'(b)}{g(b)}\right)>0
$$
because $b'=f(a)/f(b)=g(a)/g(b)$. Existence follows from opposite signs at the endpoints. As $a\downarrow r$, $q(a)\to-p^2/\Delta$ in (9) with $c>0$, and $q(a)\to-\infty$ in (10) and in (9) with $c=0$. At the same time $b\to\infty$ and $q(b)\to0$. As $a\uparrow x_0$, $b\downarrow1$ and $q(b)\to-\infty$.

For $x>1$, the derivative of $(x-1)Q$ in (10) is $-c/x^2-\tau/(x+1)^2<0$. In (9) it is
$$
 \frac{-(C+B_0)x+2B_0}{x^3}.
\tag{15}
$$
Since $h>-cd$ and $d<1-c$, we have $C+B_0=2c-cd+(1+2c)h>2c(1-pd)\ge0$ and $C-B_0=2c-cd+h>2c(1-d)\ge0$. Hence (15) is strictly negative. Since $f$ is decreasing, $F(x)\ge(x-1)f(x)$ on the right. Using (14),
$$
 (qF)'=q'F+qf\ge f\big((x-1)q\big)'>0\qquad(x>1).
$$
These are precisely the hypotheses of [Zegeling, *Nests of limit cycles in quadratic systems*, Theorem 3.3, alternative (iv)(b)](https://doi.org/10.1515/anona-2024-0012). To avoid infinite endpoints, take any strip containing the matched pair and all cycles under comparison, with upper endpoint sufficiently large and then lower endpoint sufficiently close to $r$ that the left endpoint value of $F$ is at most the right endpoint value. The criterion gives at most one limit cycle and hyperbolicity if present.

It remains to verify (14). In (10), $Q'>0$ on both sides directly. In (9),
$$
 Q'=\frac{\tau}{(x-1)^2}+\frac{Cx-2B_0}{x^3}.
$$
We have $C>0$, using $h>-cd$ and $d<1-c$ for $c>0$, and $C=\Delta$ for $c=0$. This suffices if $B_0\le0$. If $B_0>0$ and $ph\le cd$, then $Cr-2B_0=c(2c-cd-ph)/p>0$. All these cases have $Q'>0$ throughout. The only remaining possibility is (9) with $c>0$, $e=0$ and $h=d>0$. Then $C-2B_0=2c(1-d)+d>0$, proving the right-hand derivative sign. The next section proves the second inequality of (14) in this last case.

## The exceptional case

We may assume an enclosed focus exists, hence $\tau^2<4pd$. This implies $d>(\sqrt2-\sqrt p)^2$ and
$$
 L:=\frac{\tau}{d}<\frac{2(\sqrt{2p}+p)}{1-c}\le\frac{5+3c}{1-c}.
$$
Let $-u=1-1/a$ and $v=1-1/b$ at a pair matching $Q$. Set $y=cu\in(0,1)$ as an auxiliary scalar. By (13),
$$
 m:=\frac{\tau}{duv}=1-y+cv+2c(1-d)/d,
 \quad Lc=yvm,\quad mD=N,
$$
where
$$
 D=1-c-2yv,\qquad N=(1-c)(1-y+cv)+2c^2.
$$
In particular $D>0$. Differentiating $Q$ in the $t$ variable at the pair yields
$$
 Q_t(-u)=\frac{u+v}{u}d(m-y),\qquad
 Q_t(v)=\frac{u+v}{v}d(m+cv).
$$
Also $dt/dx\,/g=(1-t)^3(1+ct)^2/(\Delta t)$. When $m\ge y$ the inequality in (14) follows from the signs. Otherwise $m<y$ and the ratio of the left side of (14) to its positive right side equals
$$
 \frac{v^2(c+y)^3(1-y)^2(y-m)}
 {c y^2(1-v)^3(1+cv)^2(m+cv)}
 <
 \frac{(5+3c)v(c+y)^3(1-y)^2D(yD-N)}
 {(1-c)y^3(1-v)^3(1+cv)^2N^2}.
$$
The strict inequality uses $1/c=L/(yvm)$, the focus bound on $L$, and $m+cv>m$. We have $c<1/2$ because $m\ge 2c^2/(1-c)$, and $y>1/2$ because $m\ge1-y$. Also $m\ge(1-y)/(1-2yv)$ yields $v<(2y-1)/(2y^2)\le1/2$.

The following rational certificate proves that the last fraction is at most one. On the box
$$
 0\le c\le1/2,\quad 1/2\le y\le1,\quad 0\le v\le1/2
$$
write $H=yD-N$ and
$$
 P=(1-c)y^3(1-v)^3(1+cv)^2N^2
      -(5+3c)v(c+y)^3(1-y)^2D H .
$$
Split successively at midpoints along $c,y,v,c,y,v$, stopping at the following prefixes. A zero denotes the lower half and a one the upper half. In the boxes labelled $P$, all tensor Bernstein coefficients of $P$ are nonnegative. In those labelled $H$, all coefficients of $H$ are nonpositive.

| Certified inequality | Prefixes |
|---|---|
| $P\ge0$ | 0, 100, 110, 111000, 11101 |
| $H\le0$ | 101, 111001, 1111 |

The independent [direct integer checker](direct_boxes.py) maps each interval $[a/d,b/d]$ separately to the positive half-line using $(a+bt)/(d(1+t))$. It clears positive denominators and verifies all coefficient signs, including the eight-leaf cover. Endpoints follow by continuity.

To reproduce the Bernstein checks run `python verify_three.py` with NumPy and SymPy installed. The script uses exact integers. Equivalently, map each box affinely to the unit cube. Along each variable of degree $n$ replace monomial coefficients $a_k$ by Bernstein coefficients $b_j=\sum_{k=0}^j a_k\binom jk/\binom nk$. The multidegrees are $(7,8,7)$ for $P$ and $(2,2,1)$ for $H$. The Bernstein basis is nonnegative on the unit cube. The eight boxes cover the domain. Since $m<y$ forces $H>0$, we have $P\ge0$, as required. This finishes (14) and the proof.

## Corollary for the question in Banaji, Boros and Hofbauer, §6

For a fixed planar three-reaction network with bimolecular or smaller sources, existence of an isolated positive cycle at some positive rates is equivalent to existence of a nondegenerate supercritical Andronov–Hopf bifurcation at some positive rates. In particular, the networks in cases 9 and 10 that admit no Hopf bifurcation cannot have a limit cycle. This is an equivalence under variation of rates. It does not assert existence at every positive-trace parameter.

Indeed, a limit cycle requires $\tau>0$ by the preceding proof. In case 9, $d=0$ would imply $h=e=\Delta>0$, so the integer restriction forces $c=0$. In that case
$$
 \dot x=x^2-xy,\qquad \dot y=e(x-1)y
$$
and multiplication by $1/(xy)$ gives divergence $1/y>0$. Hence $d>0$. In case 10 we have $e\ge d>0$ by the determinant condition.

Write $(\bar x,\bar y)$ for the original equilibrium and $\beta_i$ for the exponent of the second species in source $i$. Replace each rate by $\kappa_i\lambda^{\beta_i}$, with $\lambda>0$. At $(\bar x,\bar y/\lambda)$ every reaction has its original equilibrium flux. In coordinates normalized to this new equilibrium, with the same time scaling, the first component is unchanged and the second is multiplied by $\lambda$. The determinant stays positive. The trace is $1-c-\lambda d$ or $1-c-\lambda e$, respectively, and crosses zero transversely at some $\lambda_* >1$.

Theorem 3 of Banaji, Boros and Hofbauer gives supercriticality. The sign can also be checked directly. In the formulas below use the parameters at zero trace. The quotient $q=f/g$ extends analytically over 1. In (9) its derivative there is
$$
 q'(1)=(C-2B_0)/\Delta
       =[2c-cd+(1-c)h]/\Delta>0.
$$
Indeed $d=1-c$, $h>-cd$, and the numerator is strictly greater than $c[2-(2-c)d]\ge0$. In (10), $q'(1)=pc/D_0>0$. Set
$$
 z=\operatorname{sgn}(x-1)\sqrt{2\int_1^x g(s)\,ds}.
$$
This analytic change has $z_x(1)=\sqrt{g'(1)}>0$. Rescale time by $z_x$ to obtain $z'=w,\ w'=-z-zq(x(z))w$. Its damping coefficient is
$$
 zq(x(z))=q(1)z+\gamma z^2+O(z^3),\qquad
 \gamma=q'(1)/\sqrt{g'(1)}>0 .
$$
The return change in $(z^2+w^2)/2$ from $(0,R)$ is $-\pi\gamma R^4/4+O(R^5)$. To see this, scale $(z,w)=R(Z,W)$. With only the term $R q(1) Z$ in the scaled damping, reversibility under $(Z,W,t)\mapsto(-Z,W,-t)$ makes the small return map the identity. The leading variation caused by the additional $R^2\gamma Z^2$ term is therefore obtained on the unit harmonic circle, by smooth dependence of the transverse return on the two coefficients. Its scaled energy integral is $-R^2\gamma\int_0^{2\pi}\sin^2 t\cos^2 t\,dt$. Rescaling energy gives the asserted sign. Thus the zero-trace focus is locally asymptotically stable with a nonzero cubic radial displacement. The nearby small attracting cycle lies on the positive-trace side $\lambda<\lambda_*$. Conversely, the supercritical Hopf theorem supplies a positive limit cycle for rates on that side.

### The displayed example in §6

The [example in §6](https://homepage.univie.ac.at/josef.hofbauer/24StAM-BBH.pdf#page=27) is $2X\to3X+2Y$, $X+Y\to\varnothing$, $Y\to X+Y$, with rates $\kappa_1,\kappa_2,\kappa_3>0$. Its equilibrium is
$$
 \bar x=2\kappa_3/\kappa_2,\qquad
 \bar y=4\kappa_1\kappa_3/\kappa_2^2 .
$$
Dividing each concentration by its equilibrium value and using time $s=\kappa_1\bar x\,t$ gives (9) with $c=1$, $h=0$, $d=\kappa_2/\kappa_1>0$ and $e=-d$. Thus $\tau=-d<0$ and $\Delta=d>0$. The nonpositive-trace argument excludes limit cycles for every positive rate triple.
