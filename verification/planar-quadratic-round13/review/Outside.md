# How the third equilibrium controls both nests

This proof sketch covers the normalized-chart part of [`Chemical.third_equilibrium_distribution`](../lean/Sharp13.lean). The full argument is checked in Lean. It uses Gerko's [section and excursion theorems](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles).

Suppose two distinct equilibria each have a nonempty nest, and there is a third equilibrium in the plane. The claim is that each of those nests contains exactly one limit cycle. The third equilibrium may be degenerate.

[Distribution13.lean](../lean/Distribution13.lean) uses Gerko's existing distribution theorem when the determinant of the derivative of the homogeneous quadratic part fails to be positive definite. The argument below treats the positive definite case.

## The chart and the match

In the chart of [WeakChart.lean](../lean/WeakChart.lean), put $k=1-q$, $t=1/(1+2q)$ and $\gamma=q(1+q)t^2$, where $0<q<1$, $A>0$. Write

$$
x'=q x^2+(1-A+y)x+Cy^2+ey+j,\qquad y'=xy+At.
$$

On $y'=0$ write $R(y)$ for $x'$ evaluated at $x=-At/y$. Each equilibrium has a nonzero ordinate, which determines the point. If necessary, interchange the halves by $(x,y)\mapsto(-x/A,-y/A)$ with a reversal and rescaling of time. The extra equilibrium now has ordinate $w>0$. Here “upper” means $y>0$ in the transformed coordinates.

For $v>0$ define the primitive $F$ and, away from $v=A$, the force $W$ by

$$
r(v)=\frac{k(A-1)}{qv}+\frac{kA}{(1+q)v^2},\qquad
F(v)=-\frac{v^k}{k}(1+r(v)),\qquad
W(v)=-\frac{v^k R(v)}{(v-A)(1+v)}.
$$

The height $F(A)-F(v)$ increases away from $A$ on both sides. The chart puts one occupied nest on each side of $y=0$. A cycle in the upper nest supplies two branches $l<A<n$ at equal height, with an interior height at which $W(l)=W(n)$. Both positions lie in the vertical projection of the cycle. There $R$ is strictly positive below the enclosed equilibrium and strictly negative above it. Since $w$ belongs to a distinct equilibrium, $R(w)=0$ puts $w$ outside $(l,n)$. This use of a physical orbit occurs in [Projection.lean](../lean/Projection.lean).

Write $\alpha=-R(A)/(1+A)$, $\beta=R(-1)/(1+A)$ and $\theta=C+\gamma/k\le0$. Partial fractions give

$$
W(v)=-\gamma F(v)+\frac{v^k P(v)}{(v-A)(1+v)},\qquad
P(v)=-\theta(v-A)(1+v)+\beta(v-A)+\alpha(1+v).
$$

An equal-force match makes $P(l)$ and $P(n)$ opposite in sign or both zero, because the denominators have opposite signs. Continuity gives a positive root. The flipped correction is $P(-Av)/A^2$, so the same argument gives a negative root of $P$. If $P$ is nonzero, the two distinct roots and $-\theta\ge0$ imply $P(v)=u(v-\rho)(v+S)$ for $u,\rho,S>0$. Put $H(v)=v^k(v+S)(v-\rho)/((1+v)(v-A))$. Equal height and equal force imply $H(l)=H(n)$, forcing $l<\rho<n$ by the signs.

## Locating the extra root

Since $w$ is outside $(l,n)$, $H(w)>0$. Now $W(w)=0$ implies $F(w)>0$, and the height comparison gives $F(n)=F(l)\ge F(w)$. In particular,

$$
F(v)>0\quad\Longrightarrow\quad qv<k(1-A)<k.
$$

The bound follows by dropping the positive last term of $1+r(v)<0$. The factor $v^k/(1+v)$ increases for $qv<k$. If $\rho\le A$, the remaining factor $(v-\rho)/(v-A)$ is at most one at $l$ and at least one at $n$. This contradicts $H(l)=H(n)$. Thus $d=\rho-A>0$, and $P(A)<0$ gives $\alpha<0$. The restoring inequality on the left gives $W(l)>0$.

If $w\ge n$, then $H(w)\ge H(n)$, since both factors $v^k(v+S)/(1+v)$ and $(v-\rho)/(v-A)$ increase on $[n,w]$. As $F(w)\le F(n)$ we would have $0=W(w)\ge W(n)=W(l)>0$. Hence **$0<w<A$**. See [MatchShift.lean](../lean/MatchShift.lean) and [OutsideRoot.lean](../lean/OutsideRoot.lean).

## Uniqueness on both sides

[ExtraRoot.lean](../lean/ExtraRoot.lean) now applies this bound to every pair of excursions, including those obtained from intermediate fixed points of a return map. The positive restoring force on the left prevents that branch from reaching $w$. Its entire height range lies below $F(A)-F(w)<F(A)$. Thus $F$ is positive over the common range. As height increases, $H(l)$ decreases strictly. Once $W(l)\le W(n)$ we have $n>\rho$ and $H(n)$ increases strictly. The force ordering switches just once.

At height $z$, $W(l)=\gamma(z-F(A))+uH(l)$, so the left force has secant slopes at most $\gamma<1/4$ in height. Gerko's secant comparison gives a shorter right duration. The logarithm of the multiplier is the right duration minus the left duration. Thus the displacement $x-M(x)$ of the return map $M$ has positive derivative at each fixed point throughout the interval between two proposed cycles. Such a function cannot vanish at both endpoints.

On the flipped side write $A_*=1/A$, $S_*=\rho/A$, $\rho_*=S/A$. Since $q\rho<qn<k(1-A)$,

$$
A_*>1,\qquad S_*-1<\frac{k(A_*-1)}q.
$$

For an elementary way to see the comparison in `Profile.strict_quotient`, set $p=k(A_*-1)/q$ and write $r_*(v)=p/v+c/v^2$ with $c>0$. Then $-vr_*'(v)>r_*(v)$. The derivative of $g(v)=(v+S_*)/((1+v)(1+r_*(v)))$ has numerator

$$
(1-S_*)(1+r_*)-(v+S_*)(1+v)r_*' > 1-S_*+(v+2+S_*/v)r_* > 1-S_*+p>0.
$$

The Lean proof uses a direct two-point comparison. At a match in this chart $F_*<0$ and $H_*/(-kF_*)=g(v)(v-\rho_*)/(v-A_*)$ is equal on both branches. As before, strict increase of $g$ gives $\rho_*>A_*$. This and the slope bound imply Gerko's positive-chart uniqueness criterion in the flipped half-plane. Each occupied nest therefore contains exactly one cycle.

## The identically zero correction

If $P\equiv0$ then $\theta=\alpha=\beta=0$. Choose the half-plane with $A\ge1$. Set $U=xy+At$, $D=y^2/k+(A-1)y/q+A/(1+q)$, $a=qt$ and $b=(1+q)t$. Thus $0<a<b$, $a+b=1$ and $ab=\gamma$. Here $yR(y)=-\gamma D(y)(y-A)(1+y)/y$, also valid at $y=A$ by $\alpha=0$. For $(r,s)=(a,b)$ or $(b,a)$ direct differentiation yields

$$
(U-rD)'=\left((1+q)\frac{y'}{y}+s\frac{(y-A)(1+y)}y\right)(U-rD).
$$

On a return to the rightward horizontal ray from the equilibrium, $y$ is unchanged, and both endpoint vertical speeds $X,Y$ are positive. Let $I$ be the time integral of $(y-A)(1+y)/y$. Then

$$
Y-aD=e^{bI}(X-aD),\qquad Y-bD=e^{aI}(X-bD).
$$

The function $f(z)=e^{bz}(X-aD)-e^{az}(X-bD)$ takes equal values at $0$ and $I$. Its endpoint derivatives are $(b-a)X$ and $(b-a)Y$, both positive. The function $e^{-az}f'(z)=b(X-aD)e^{(b-a)z}-a(X-bD)$ is monotone. Rolle's theorem forces $I=0$, hence $Y=X$. At fixed positive $y$, the vertical speed determines $x$. Every radius in Gerko's punctured disk therefore returns to itself, contradicting isolation of the outer orbit. [NoCenter.lean](../lean/NoCenter.lean) proves this without assuming nonzero trace or dividing by either invariant factor.
