# A direct inequality for the positive-trace case

This audit concerns the [three-reaction argument](https://github.com/bigdog69-lab/left-to-solve-biology/blob/1daf7cb6dfc300a398f67d40b36a858a3c170bb5/verification/planar-quadratic-round12/analysis/three-reactions.md). It uses its equation numbers and conventions. The main potential obstacle is that the derivative of $q=f/g$ on the left **can be negative**. A direct bound below shows this does not spoil uniqueness. It replaces the eight-box computation and gives a quantitative margin.

## Which theorem applies?

The Liénard equation is exactly (3.1) of [A. Zegeling, *Nests of limit cycles in quadratic systems*, §3, Theorems 3.1 and 3.3](https://www.degruyterbrill.com/document/doi/10.1515/anona-2024-0012/html). The coordinate change $w=B/A-y$ has nonvanishing Jacobian. The positive change of time preserves the return map. The image of the positive region is open in the strip, so local isolation and hyperbolicity in the strip suffice. In the proof of the strip restriction, only a constant **sign** of the velocity across $A=0$ is needed. If the line is a coordinate axis then the positive trajectory already lies on its right.

1. $x_g=1$ is the unique zero of $g$ and $g$ has the sign of $x-1$.
2. The damping $f$ is strictly decreasing and $f(1)<0$. Its left limit is positive infinity. Thus $x_f<1$ and the zero has the required sign change. In (9) the right limit is strictly negative because $e>-pd>-1$ when $d<1-c$ and $p=1+c$.
3. A match requires $a<1<b$, $F(a)=F(b)$ and $q(a)=q(b)$, where $F'=f$ and $F(1)=0$. The sign of $g$ gives $f(a)>0$. If there were two matches, $F$ would be strictly increasing between the two left endpoints, and strictly decreasing between the two right endpoints. The inverse of the right branch therefore defines $b=b(a)$ throughout the intervening interval. Every zero of $q(a)-q(b(a))$ has derivative $g(a)[q'(a)/g(a)-q'(b)/g(b)]>0$ by (14). This excludes a second match, including at an endpoint. No assumption on the number of components of a level set of $q$ enters here.
4. On the entire right interval, $q'>0$ and $((x-1)q)'<0$. The mean value theorem gives $F(x)\ge(x-1)f(x)$, whence $(qF)'\ge f((x-1)q)'>0$. Since $x_g>x_f$, the extra endpoint condition for (iv)(b) is $F(r_1)\le F(r_2)$. First choose $r_2$ to include the rightmost point of every orbit under comparison and the right coordinate of the match if present. Then choose $r_1$ sufficiently close to the left boundary to include the remaining points and to enforce the inequality. In (9) the primitive diverges to negative infinity there even for $c=0$, when $f\sim h/x$ and $h=\Delta>0$. In (10) one has $c>0$.

There is no need to assume existence of a match. If none exists, Theorem 3.1 excludes all limit cycles. For one match, Theorem 3.3(iv)(b) gives at most one and hyperbolicity. The Lean lemma `Chemical.Matching.Well.criteria` proves the calculus steps in items 3 and 4, including construction of the inverse branch on the needed interval. The theorems `Chemical.Positive.Nine.ready` and `Chemical.Positive.Ten.ready` instantiate all the scalar conditions, including analytic coefficients, the actual quotient $f/g$, the zero of $f$, and the finite endpoint inequality. In `Chemical.Positive.fromFinite`, compactness puts two candidate periodic orbits in a common test strip and restriction preserves their isolation.

The optional finite-strip argument takes `Chemical.Positive.FiniteZegeling` as a hypothesis. There is a separate way to bypass this step.

## Turning a periodic orbit into two flights

Write $A=x_f$ in this paragraph, and $B(t)>0$ for the clock factor. Let
$$
 x'=Bw,\qquad w'=B(-g(x)-f(x)w),\qquad J'=-Bf(x).
$$
Suppose $x$ rises from its minimum to its maximum on $[a,b]$ and falls back on $[b,c]$, with $w$ strictly signed in each open arc. Assume $x(a)=x(c)<A<x(b)$. Invert each of the two compact monotone arcs in $x$. Then invert the height $H(x)=F(A)-F(x)$ separately on the part to the left of $A$ and the part to its right. On either arc, put $\epsilon=\operatorname{sign}(w)$, $v=\epsilon w$, $D=\epsilon(J-J_{\mathrm{section}})$, with $J_{\mathrm{section}}$ evaluated at that arc's own crossing of $A$. In the open legs, $H'=-fBw$, hence
$$
 \frac{d(v^2/2)}{dH}=\epsilon v-W(x),\qquad
 \frac{dD}{dH}=\frac1v,\qquad W=-g/f.
$$
The speeds match at height zero and vanish at the turns. Continuity of the compact inverses extends the clocks to both endpoints. The two terminal clock values on the right add to a duration $E$, and the two on the left add to $I$. The crossing terms cancel in $E-I=J(c)-J(a)$. No division at $w=0$ or $f=0$ is needed. `Chemical.Positive.paired_of_arcs` proves this identity for the `Flight` structures used in Gerko's dilation argument. This adapts [Gerko's decomposition for a different quadratic system](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/SaddleFlight.lean).

## A test that breaks a tempting shortcut

In (9), put $e=0$, $c,d>0$, $\tau=1-c-d>0$. Then
$$
 x^3 Q'(x)=\frac{\tau x^3}{(x-1)^2}+(2c+d)x-2cd
$$
is strictly increasing on $(c/(1+c),1)$, with left limit $c(c(2-c)-d(1+c))$. Thus the derivative is negative somewhere exactly when $c(2-c)<d(1+c)$. Since $d<1-c$, this requires $c<1/2$.

For $2X\to aX+bY$, $X+Y\to Y$, $Y\to mX$, with $a>2$ and $b,m$ positive integers, the equilibrium relation for $Y$ gives $c=mb/(a-2)$. Hence failure requires $a\ge5$, so $a+b\ge6$. The minimum is attained by $a=5$, $b=m=1$, with rates $1/3,2,1/2$ in that order. The equilibrium is $(1,2/3)$ and $c=1/3$, $d=1/2$, $\tau=1/6$. At $x=4/15>c/(1+c)=1/4$ one gets
$$
 Q'(x)=\frac{75}{242}-\frac{75}{64}<0.
$$
The Lean file `SlopeTest.lean` verifies the threshold, the product bound given the equilibrium relation, the explicit realization, and this negative derivative. This rules out replacing (14) by global monotonicity on the left. It makes no claim of a periodic orbit at these rates.

## Independent bound on the exceptional derivative ratio

In the exceptional case $e=0$, $h=d>0$, use $u=1/a-1$, $v=1-1/b$, $y=cu$, $m=\tau/(duv)$ and $L=\tau/d$. All are positive, $v,y<1$ and $0<c<1$. The derivatives already give (14) if $m\ge y$. Suppose $m<y$. Introduce
$$
 s=\frac{1-y}{y},\qquad t=\frac c y,\qquad k=\frac m y,\qquad
 \xi=1+s-t=\frac{1-c}{y},\qquad B=1-\frac{2v}{\xi}.
$$
The identities $m(1-c-2yv)=(1-c)(1-y+cv)+2c^2$ and $Lc=yvm$ give
$$
 kB=s+tv+\frac{2t^2}{\xi},\qquad L=\frac{vyk}{t}.
$$
Hence $0<s<B<1$, $0<\xi<2$ and $kB\ge s+t^2$. The focus condition implies
$L(1-c)=\tau^2/d+\tau<5+3c$.

Write $R$ for the ratio of the left and right sides of (14). Substitution gives
$$
 R=\frac{L v(1+t)^3s^2(1-k)}
 {(1+s)(1-v)^3(1+cv)^2 k(k+tv)}
 \le \frac{5+3t}{\xi}(1+t)^3
 \frac{s^2}{(s+t^2)^2}\frac{vB(B-s)}{(1-v)^3}.
$$
Here $1-k\le (B-s)/B$ and $1/k\le B/(s+t^2)$.

Put $r=v/(1-v)$, $A=2/\xi-1$, $C=(A+s)/(1-s)$ and
$$
 K=\frac{A+C}{2}=\frac{1-s+s^2+t(1-s)}{(1-s)\xi}
 \ge \frac{1+t}{\xi}.
$$
Both $1-Ar$ and $1-Cr$ are positive since $B>s>0$. By the arithmetic-geometric mean inequality,
$$
 \frac{vB(B-s)}{(1-v)^3}
 =(1-s)r(1-Ar)(1-Cr)
 \le (1-s)r(1-Kr)^2
 \le \frac{4(1-s)\xi}{27(1+t)}.
$$
The last step uses $4-27z(1-z)^2=(3z-1)^2(4-3z)\ge0$ at $z=Kr\in(0,1)$. Finally,
$$
 1+t^2/s-(1-s)(1+t)^2=t^2+\frac{(s-t(1-s))^2}{s}\ge0.
$$
Combining these bounds and using $s<1$ gives
$$
 R\le\frac{4}{27}(5+3t)\frac{(1+t)^2(1-s)}{(1+t^2/s)^2}
 \le\frac{4}{27}\frac{5+3t}{1+t^2}
 \le\frac{2}{27}(5+\sqrt{34})<0.803.
$$
For the last inequality before the decimal bound, use $5(1-t^2)+3(2t)\le\sqrt{34}(1+t^2)$. Thus even in the adverse case the ratio stays uniformly below one. This estimate is an independent analytic check. The separate Lean certificate uses a different sum of squares to prove the strict comparison.
