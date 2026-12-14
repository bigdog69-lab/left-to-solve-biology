# Why the unique positive cycle attracts

The starting point is the [matched pair of flights](Positive.md) for one positive periodic orbit of a normalized three-reaction field. We compare their durations directly using [Gerko's dilation theorem](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Dilation.lean). This route proves uniqueness and hyperbolicity in Lean without taking a Liénard theorem as a hypothesis.

## The exceptional derivative comparison

Write $Q=s f/g$ for the positively scaled quotient, $F'=f$ and $F(1)=0$. The scalar tests used below are
$$
 Q'(x)>0,\quad (QF)'(x)>0\quad (x>1),\qquad
 \frac{Q'(a)}{g(a)}<\frac{Q'(b)}{g(b)}
 \quad(r<a<1<b,\ Q(a)=Q(b)).
$$
The difficult case is $e=0$ in system (9), since $Q'$ can be negative to the left of the damping zero. In the notation of the [Round 12 argument](https://github.com/bigdog69-lab/left-to-solve-biology/blob/1daf7cb6dfc300a398f67d40b36a858a3c170bb5/verification/planar-quadratic-round12/analysis/three-reactions.md), set
$$
 U=1-c,\quad D=U-2yv,\quad N=U(1-y+cv)+2c^2,\quad H=yD-N.
$$
For the adverse sign $H>0$, the quantities $D$ and $w=2y-1$ are positive. Put $t=1-y$ and $G=y^2-tw>0$. Direct expansion gives
$$
 wD+H\ \le\ 2[Uw(1-v)-Gv].
$$
The difference between the right and left sides equals $2cwv+Ucv+2c^2$. The arithmetic-geometric mean bound and
$4W^3-27Z(W-Z)^2=(W-3Z)^2(4W-3Z)$ at $W=Uw(1-v)$ and $Z=Gv$ give
$$
 27GvDH\le 4U^3w^2(1-v)^3.
$$
The remaining polynomial estimate is
$$
 4(5+3c)(c+y)^3t^2w^2\le 27y^3G(t+2c^2)^2.
$$
[PositiveSOS.lean](../lean/PositiveSOS.lean) substitutes $y=w+t$ and homogenizes with $1=w+2t$. Its lemma *homogeneous* writes the difference as squares weighted by nonnegative polynomials, plus a polynomial in $t,w$ with nonnegative coefficients. Finally $U(t+2c^2)\le(1+cv)N$. Multiplying these estimates proves the polynomial certificate directly. [PositiveCompare.lean](../lean/PositiveCompare.lean) uses the strict focus inequality to give the strict derivative comparison. Neither precomputed interval bounds nor a numerical root approximation enters this proof.

## Force comparison beyond the turn

Let $A<1$ be the damping zero. For height $h=F(A)-F(x)$ the left and right coordinates $l(h)<A<n(h)$ give forces
$$
 W_L(h)=-g(l(h))/f(l(h)),\qquad W_R(h)=-g(n(h))/f(n(h)).
$$
By the matched-flight lemma there is a common interior height $h_0$ with equal forces. The left force is positive, so $b=n(h_0)>1$. With $a=l(h_0)$ this gives $Q(a)=Q(b)$ and $F(a)=F(b)$.

Wherever $x<A$ has a partner $Y(x)>1$ of equal $F$, the derivative of $Q(x)-Q(Y(x))$ at any zero equals
$$
 g(x)\left(\frac{Q'(x)}{g(x)}-\frac{Q'(Y(x))}{g(Y(x))}\right)>0.
$$
Thus the difference crosses from negative to positive as $x$ increases. The left coordinate decreases as height increases, and $W=s/(-Q)$ is increasing in negative $Q$. Hence $W_L>W_R$ below $h_0$ (also immediate when $n(h)\le1$), and $W_L<W_R$ above $h_0$ on their common domain. [PositiveSwitch.lean](../lean/PositiveSwitch.lean) proves this comparison wherever both coordinates exist, independently of the flight endpoints.

Gerko's height comparison now gives $H_L>H_R$ for the two turning heights. Put $k=(H_L-h_0)/(H_R-h_0)>1$ and take $h_0<h<H_R$. The stretched height $h'=h_0+k(h-h_0)$ can exceed $H_R$. The right branch of $F$ decreases to $-\infty$, so its inverse still defines $z=n(h')$ beyond the physical turn. For $x=n(h)$,
$$
 1<b<x<z,\qquad F(b)-F(z)=k(F(b)-F(x)).
$$
Both $Q$ and $QF$ strictly increase on this interval. Since $F(b)<0$, it follows that
$$
 (-Q(z))(F(b)-F(z)) > (-Q(x))(F(b)-F(x)).
$$
Consequently $-kQ(z)>-Q(x)>0$ and
$$
 \frac{W_L(h')}{k}<\frac{W_R(h')}{k}<W_R(h).
$$
This is the dilation hypothesis. [PositiveDuration.lean](../lean/PositiveDuration.lean) obtains a strictly shorter right duration $E<I$. The physical trace differs from the derivative of the flight primitive by a logarithmic derivative of a positive clock factor. That correction integrates to zero over a period. Thus the trace integral is $E-I<0$.

## Consequences for the original reactions

[ThreeResolved.lean](../lean/ThreeResolved.lean) combines this sign with an annular return argument. Two nested positive cycles would yield two zeros of the same radial displacement, while all zeros in between have the same strict crossing direction. Positive diagonal rescaling and species exchange preserve the trace integral over one traversal.

[PositiveHyperbolic.lean](../lean/PositiveHyperbolic.lean) proves a stronger conclusion when there is a positive isolated cycle. Every forward transverse return on every positive periodic orbit then has derivative strictly between zero and one. Hyperbolicity implies isolation, so all positive nonconstant periodic solutions have the same orbit image. The existence assumption matters because it excludes center families.

A positive cycle persists under sufficiently small perturbations of the twelve real quadratic field coefficients. In [PositiveRational.lean](../lean/PositiveRational.lean), for each integer $n\ge0$ choose a rational rate strictly between each original rate and that rate plus $1/(n+1)$. The field coefficients converge and the positive cycle persists for all sufficiently large $n$. Thus for every ordered list of at most three channels, oscillation at some positive real rates is equivalent to oscillation at some positive rational rates. This preserves the source and product of each individual channel.
