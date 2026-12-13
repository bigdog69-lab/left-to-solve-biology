# Wilhelm–Heinrich uniqueness via the variation of a convex moment

**Round 8 · Parts R and S · Proposed proof for mathematical review.** For positive rate constants with $\kappa_1-\kappa_4>\kappa_3+\kappa_5$, the argument below gives exactly one nonconstant positive periodic orbit modulo time translation. Both transverse multipliers have modulus strictly below one. The two arguments share the same variation of a convex moment. Part R uses the stability regions from Round 7. Part S replaces their floating-point enclosures with a high-gain bound and an exact polynomial calculation. Both draw on [the accompanying evidence](../../evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1/README.md). The project requires a full Lean proof for the general result. The [Lean companion](https://github.com/bigdog69-lab/left-to-solve-biology/tree/97517f1d8604964bfaad797cbe51331634a6a057) proves the central inequalities and a conditional implication to the proposed project statement. The construction of the dynamical data remains to be formalized.

**Idea.** Fix the filter rates. If strict attraction ever fails, take the largest gain at which it fails. A strictly unstable cycle persists at higher gain, so a failure there must be neutral. On a neutral cycle the logarithmic derivative $q$ of a positive solution of the system on minors moves strictly faster through every interior level as the action increases to first order. A convex moment of $q$ then gives one constraint on the derivatives of the multiplier and the period. A second weight gives an incompatible constraint unless the multiplier decreases. This forces a nearby strictly unstable cycle at a larger gain, contradicting maximality.

**Review guide.** For the route with only exact arithmetic, read the coordinates and the two numbered inputs in R1, R2–R3, the general identity (R4), then S1–S5 and R5. Use the upper endpoint $7c$ from C throughout that route. The [evidence README](../../evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1/README.md) includes a short replay of the arithmetic for this route.

## R1. Inputs and the parameter that varies

Use A1 time, in units of $1/(\kappa_3+\kappa_5)$. Write
$$
m=\frac{\kappa_1-\kappa_4}{\kappa_3+\kappa_5},\qquad
b=\frac{\min(\kappa_3,\kappa_5)}{\kappa_3+\kappa_5},\qquad c=1-b,\qquad p=bc.
$$
A1 exchanges the filters when necessary. In its variables
$$
X'=X(m-Y),\qquad Y'=b(Z-Y),\qquad Z'=c(X-Z).
$$
Put $y=\log X$, $v=y'=m-Y$, $a=v'$, and $x=pX$. Then
$$
x'=xv,\qquad v'=a,\qquad a'=-a-pv-x+pm .
$$
Only $m$ varies. We use the least period $T$. By C1, $v$ has two simple zeros on the phase circle. By A2 and G1 the system on signed minors has a strictly positive period matrix. Write $\rho$ for its simple positive Perron multiplier. It bounds both transverse multiplier moduli since the flow has a tangent multiplier one. The product of the transverse multipliers is $e^{-T}$ by the divergence in $(y,v,a)$.

The first proof below uses the following two bounds, established without this note.

* Parts A, C–E and J give $\rho<1$ for $b\ge1/8$.
* Parts C, O and P, together with the first bound, give $\rho<1$ for $m\ge3$. The new independent extension to $m\ge2$ in Q is unnecessary here.

Thus any failure has $0<b<1/8$ and $1<m<3$. The cited bounds prove strict transverse stability for every candidate cycle. The system on minors has multipliers given by the two transverse multipliers and their product, which has modulus below one.

Here are the other inputs from the evidence, with their roles stated explicitly.

1. **Local family.** Use the trough section $v=0,\ a>0$. At $\rho>1$ neither transverse multiplier equals one, so the fixed-gain shooting equations are invertible in the section variables and the period. At $\rho=1$ the transverse multipliers are $1,e^{-T}$. By K1–K3 the shooting set is a smooth curve near this cycle. A local coordinate is the action $I=\int_0^T v^2\,dt$, with
   $$
   m_I=\theta(1-\rho),\qquad \theta>0
   $$
   throughout a neighborhood. In particular $m_I=0$ at neutrality. K1 proves that the gain column restores full rank by testing the inhomogeneous variation against an adjoint with strictly positive mean. K3 supplies the sign of $\theta$ by its boundary expression at the trough. No global ordering of the family is assumed.
2. **Compactness.** For fixed $b$ in the remaining range and $m_0>1$, the gains $m\ge m_0$ with a cycle satisfying $\rho\ge1$ form a compact set. For $m_0<3$, apply just the uniform bounds, separation from equilibrium, period bounds and closedness in K5 on $[m_0,3]$ at this fixed $p$. The lower endpoint in that argument can be any $m_0>1$. The only use of its distance from one is to keep the equilibrium hyperbolic and obtain uniform positive bounds. The Perron multiplier is continuous in the shooting data. The subset with $\rho\ge1$ is closed and its projection is compact. For $m_0\ge3$ the set is empty.

We do not need transport between filter ratios, the cusp condition in K6 or higher action derivatives.

## R2. Two positive determinants

Take any neutral cycle, and use $I$ as local parameter. Near it, let $q$ be the logarithmic derivative of the first component of the positive Perron solution in G1. Set $U=p+q+q^2+q'$. Simplicity of the Perron multiplier gives smooth dependence. Even when the solution has multiplier different from one, $q,U$ are periodic. We use
$$
q>-b,\qquad q'=U-p-q-q^2,\qquad U'=x-(1+q)U,\qquad a'=qa-Uv .
\tag{R1}
$$
Here $U>0$ by the periodic scalar equation. The last identity is the tangent factorization in G1.

At neutrality let $h=y_I$ at fixed time. By K3 and L1,
$$
W=vh'-ah>0,\qquad W'=qW,\qquad h''=qh'-Uh .
$$
Indeed $W'=vh''-a'h=qW$ gives the last equation wherever $v\ne0$, hence everywhere by continuity. In fact $W$ is periodic and $\int W\,dt=1$. Set $E=U'v-q'a$. Direct differentiation gives
$$
(WE)'+WE=xWv^2 .
$$
The periodic solution is strictly positive by integrating over a preceding period, so $E>0$. At each zero of $q'$ we have $q''v=U'v=E>0$. Thus all critical points of $q$ are simple. They are minima where $v>0$ and maxima where $v<0$. Since the extrema alternate and each sign of $v$ occurs on one arc, there is exactly one of each. The mean of $q$ is zero at neutrality, so its minimum and maximum satisfy $-b<l<0<r$.

Identify the varying periods by a smooth time change $\tau(t,I)$ equal to $t$ at the reference parameter, with $\tau(t+T,I)=\tau(t,I)+T(I)$. Linear rescaling suffices. Write $\delta$ for variation evaluated after the time change, $e=(\partial_I\tau)'$ and $Q=\delta q$. Then $\int_0^T e\,dt=T_I$, and for any physical variable $u$,
$$
(\delta u)'=\delta(u')+eu'.
$$
The variations are periodic. Adding a multiple of the time tangent preserves $v\delta v-a\delta y=W$ and $\delta a=q\delta v-U\delta y$. Vary $a'=qa-Uv=-a-pv-x+pm$ at fixed $p$. Since $\delta x=x\delta y$ and $m_I=0$, this gives
$$
v\delta U-aQ+q'\delta v-U'\delta y=0 .
$$

Define
$$
D=q'\delta(q')-q''Q=q'\delta U-U'Q,\qquad B=q'\delta y-vQ.
$$
Expansion with the last linear identity gives $EB=(q')^2W+v^2D$. Differentiating $D$ using R1 cancels the time-change terms and yields
$$
D'=xB-(2+3q)D,\qquad
\left(\frac{DW^2}{E}\right)'+\frac{DW^2}{E}=\frac{x(q')^2W^3}{E^2}.
$$
The forcing is nonnegative and positive somewhere. Thus $D>0$ by periodicity and $B\ge0$ by the cofactor identity. On an open monotone arc the derivative of the physical speed $|q'|$ at a fixed level of $q$ is $D/|q'|>0$.

## R3. The chord inequality

For any smooth function $F$ held fixed as $I$ varies, with $F(l)=F(r)=0$ and $F>0$ on $(l,r)$, we claim
$$
\partial_I\int_0^{T(I)} F(q)\,dt
=-\int_0^T \frac{F(q)}{(q')^2}D\,dt<0 .
\tag{R2}
$$
On pulling the integral back to the reference period, the differentiated integrand on either open arc is
$$
F_x(q)Q+F(q)e
=\left(F(q)\frac{Q}{q'}\right)'-F(q)\frac{D}{(q')^2}.
$$
At either turn $t_*$, $F(q(t))=O((t-t_*)^2)$ and $q'$ has a simple zero. The primitive tends to zero and the last integrand is bounded. Consequently there is no endpoint contribution. The values $l,r$ in the test function stay fixed at the reference extrema.

Put $P(z)=(1+z)(z^2+z+p)$. Along all the nearby cycles,
$$
\int_0^{T(I)}q\,dt=\log\rho,\qquad
\int_0^{T(I)}P(q)\,dt=pmT(I).
$$
The first identity is the definition of the multiplier. For the second integrate $x=U'+(1+q)U$ and use $U=p+q+q^2+q'$ and the mean $\langle X\rangle=m$.

Let $A_0+A_1z$ be the chord of $P$ through $l,r$. Then
$$
F(z)=A_0+A_1 z-P(z)=(z-l)(r-z)(2+l+r+z).
$$
This function is positive inside. Also $A_1>0$ since $P'(-b)=c(c-b)\ge0$ and $P''(z)=4+6z>0$ for $z>-b$. At neutrality $\int F(q)=(A_0-pm)T>0$, so $A_0-pm>0$. Differentiate the integral using $m_I=0$, $\rho=1$ and (R2) to obtain
$$
\boxed{(A_0-pm)T_I+A_1\rho_I<0.}
\tag{R3}
$$

## R4. An opposing period inequality

Here is a first-variation proof of the part of L9 needed here. It uses the same $D,B$ as R2. Put $s=1+q$ and
$$
J=(U-p)\delta y-sQ-\delta U-s\delta v.
$$
Using R1 and the variation equations gives
$$
\begin{aligned}
B'&=2(q'\delta v-aQ)-(1+2q)B,\\
J'&=P'(q)Q+(P(q)-pm)e,\\
(P(q)-pm)Q-q'J&=D+(s/2-q')B+(s/2)B'.
\end{aligned}
$$
For the last two identities substitute $x-pm=(U-p)v-sa$. For any smooth weight $\psi$ of $q$, let $\Theta=s\psi_x+2\psi$. The three displays give the pointwise identity
$$
\begin{aligned}
\left(\psi J+(\Theta/2-\psi)B\right)'
={}&[\psi(P-pm)]_x Q + \psi(P-pm)e\\
&-\psi_xD+\tfrac12(-s\psi_x+q'\Theta_x)B .
\end{aligned}
\tag{R4}
$$
Throughout R3–S5 a subscript $x$ on a function denotes differentiation in its scalar argument, evaluated at $q$. The left side integrates to zero.

Let $d>0$ be the unique solution of $P(d)=pm$, using $P(0)<pm$ and strict increase. Freeze $d$ at this value, set $k=d^2+d+p$ and choose $\psi=1/(s^2+ds+k)$. Then $\psi(P(q)-pm)=q-d$ at the reference parameters. Thus (R4) gives
$$
dT_I-\rho_I=\int_0^T\left[-\psi_xD+\tfrac12(-s\psi_x+q'\Theta_x)B\right]dt .
$$
Here
$$
-\psi_x=\frac{2s+d}{(s^2+ds+k)^2},\qquad
-\Theta_x=\frac{3ds^2+(8k+d^2)s+3dk}{(s^2+ds+k)^3}.
$$

To check the sign assume $0<b\le1/8$ and $m\le3$. Write $L=b+q>0$ and $z=b(m-v)-a$. We first show $q'<L(m-L)$. Indeed
$$
(\partial_t+c)(z-U-L^2/2)=L^2(L+(1-3b)/2)>0,
$$
so $z-U>L^2/2$. At a maximum of $x/U$, one has $x/U=v+s$ and $bL(m-v)=s(z-U)$ by R1. Since $s>2b$, this gives $m-v>L$ there, hence $x/U<m+c$ everywhere. At a maximum of $U/L$, differentiation gives $U/L+b=x/U$. Therefore $U/L<m+c-b$, and $q'=U-L(L+c-b)<L(m-L)$ as claimed.

Now $p\le7/64$, $d<4/25$ by $d(1+d)^2=p(m-1-d)$, and $k<3/10$. Write $w=s-7/8\ge L$. The numerator of $-\Theta_x$ is below $s^2/2+5s/2+1/6$, while $q'<3w$. The required comparison follows from
$$
\begin{aligned}
2s^4-3w(s^2/2+5s/2+1/6)
={}&2w^4+\tfrac{11}{2}w(w-1/2)^2+(2w-1)^2\\
&+(w-1/4)^2/2+w^2/16+3w/128+289/2048>0.
\end{aligned}
$$
Indeed $s(2s+d)(s^2+ds+k)>2s^4$. Hence $-s\psi_x+q'\Theta_x>0$. With $D>0$ and $B\ge0$ we have proved
$$
\boxed{\rho_I<dT_I.}\tag{R5}
$$
The checker verifies the polynomial identities in R3 and R4 by exact arithmetic. The Lean companion also verifies the differential calculation and sign under the stated orbit and variation hypotheses.

## R5. Why there is no last failing cycle

If $\rho_I\ge0$ at a neutral cycle, (R5) forces $T_I>0$, contradicting (R3). Therefore $\rho_I<0$ at every possible neutral cycle. This excludes the vertical rays of M3, including their origin, since $m_{II}=-\theta\rho_I>0$. There is a direct conclusion at fixed $p$ as well.

Suppose some cycle fails strict stability at gain $m_0>1$. By R1 take a largest failing gain $m_*\ge m_0$ and a failing cycle there. If $\rho>1$, local continuation in gain gives $\rho>1$ at slightly larger gain. If $\rho=1$, let $I_*$ denote its action. Since $\rho_I<0$, the local family has $\rho>1$ just to the left of $I_*$. There $m_I=\theta(1-\rho)<0$, so $m(I)>m_*$ for $I<I_*$ sufficiently close. Either case contradicts maximality.

Every positive cycle is therefore hyperbolic and attracting. By [Smith, Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204), every positive initial state outside the one-dimensional stable manifold of the equilibrium converges to a nonconstant cycle. That complement is path connected by the two-segment argument in A1. The basins are open and disjoint, so exactly one cycle exists. The invertible changes in A1 preserve the number of orbits modulo time translation.

## R6. Scope of the verification

The first proof uses A1–A2, C1 and C7, G1 and G4, K1–K3, the compactness part of K5 and the regional stability bounds listed in R1. In particular it does not use the global family transport of K5, K6, the higher-order tests in L, the extreme-ratio bound N or the new gain-two enclosure Q. Part S below keeps the local arguments and uses a different weight to avoid the floating-point enclosures entirely.

The [companion sources](https://github.com/bigdog69-lab/left-to-solve-biology/tree/97517f1d8604964bfaad797cbe51331634a6a057) check the variation determinant, chord sign including both turning points, period comparison, and the maximum argument from specified inputs. The final conditional theorem uses the exact type of [the proposed statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/463). Its hypotheses include producing the cycle relation, local charts with the prescribed first variations, geometric and regional inputs, compactness and the implication from failure of the reduced theorem to a cycle with multiplier at least one. The evidence README gives replay commands. The analytical construction of these inputs and the error analyses of the finite enclosures require review. This note does not claim a completed Lean proof.

## S. A second proof using only the high-gain bound in C

This proof uses the normalization, local shooting argument, compactness and first variations in R1–R4. It replaces the regional stability inputs in R1 by the high-gain estimate in Part C. All finite calculations it needs use rational arithmetic. To apply R1–R5 here, allow $0<b\le1/2$ and use the compactness argument in K5 on $m_0\le m\le7c$. The compactness proof keeps $b,c$ fixed and works also at $b=c$. Part C gives $\rho<1$ for $m\ge7c$ since $\lambda=m/c$ in C. We show $\rho_I<0$ at any neutral point with $1<m\le7c$. Then the same maximum argument in R5 finishes the proof. This route avoids the rate-restricted enclosures in D–E and J and the pulse computations in O–Q.

Use R2, R3 and the general identity (R4), keeping $B,D$ and $s=1+q$ from those sections. They require no upper bound on $m$ or restriction on $b$ beyond $b\le1/2$. Suppose for contradiction $\rho_I\ge0$. At this neutral cycle (R3) gives $T_I<0$.

### S1. An upper bound on the rate of change of the Perron slope

Write
$$
L=q+b,\quad M=s-b=L+c-b,\quad A=U/L,\quad H_*=x/U,\quad V=bZ/L-A,\quad f=A-M.
$$
Here $s=c+L$ and $L,M,A,H_*>0$. From (R1), $x'=xv$, $a=b(Y-Z)$ and $x-pm=(U-p)v-sa$ we obtain
$$
L'=Lf,\quad A'=A(H_*-A-b),\quad H_*'=H_*(v+s-H_*),\quad (A+b)Y=s(A+V)+(m-H_*)A.
$$
Moreover $LV=bZ-U$, so the filter equation for $Z$ gives
$$
(LV)'+cLV=L^2 A,\quad
(LV-L^2/2)'+c(LV-L^2/2)=L^2(L+(1-3b)/2).
$$
Since $L^2(L-1/4)\ge-1/432$ and $c\ge1/2$, periodicity gives
$$
V>0,\qquad V\ge L/2-1/(216L).
$$
At a maximum of $H_*$ we have $H_*=v+s$ and $bY=sV$, so $H_*=m+c+L-sV/b$. For $L\le1/8$ the last two terms sum to less than $1/8$. For $L\ge1/8$ the same is true since
$$
L-sV/b\le L-(1+2L)(L/2-1/(216L))
\le1/16+10/216<1/8.
$$
Here $L/2-1/(216L)>0$ for $L\ge1/8$, $s/b\ge1+2L$ and $L/2-L^2\le1/16$. A maximum of $A$ has $A=H_*-b$. Hence throughout
$$
f<m+1/8-L,\qquad q'<L(m+1/8-L).
$$
Taking a maximum of $L$ itself gives $0<L<m+1/8$.

### S2. A bound using both terms of the weight formula

We claim $G_0=q'B/D<4$. It suffices to consider the open arc with $q'>0$. There $f>0$. At its beginning $q'=0$ and $q''>0$, so $v>0$ and $Y<m$. As $A=M$ there, the identity $(A+b)Y=s(A+V)+(m-H_*)A$ yields $V=Y+(H_*-m-s)A/s<m+1/8$. On the arc
$$
V'=LA-(c+f)V,\qquad LA/(c+f)=L(M+f)/(c+f)\le \max(L,LM/c).
$$
Both terms in the maximum increase with $L$. Integrating up to any point gives $V\le\max(m+1/8,LM/c)$.

We claim $v>-(8s-2)-6sM/f$ on this arc. This holds if $v\ge0$. If $v<0$, the arc has already passed through $v=0$ at some $t_*$ with $a<0$. Then $M\ge1/8$. Indeed, if $M<1/8$ then $L<1/8$, $b>7/16$ by $M=L+1-2b$, and $L_*,M_*<1/8$. This would give $V_*\le m+1/8$ and $A_*<m+1/4$, yet $a=bY-L(A+V)<0$ at $t_*$ requires
$$
bm<L_*(A_*+V_*)<(2m+3/8)/8<7m/16,
$$
a contradiction. For $M\ge1/8$ set
$$
K=(s+f)(7-2/s+6M/f)\ge7s-2+6M+2\sqrt{(7s-2)6M}.
$$
Since $s\ge1/2$ and $M\ge1/8$, the square root exceeds one. Hence $K>7s+6M$, which exceeds both $m+1/8$ and $LM/c$ since $s>M$, $m\le7c$ and $L/c<(m+1/8)/c\le29/4$. Thus $K>V$ and the claimed inequality follows from
$$
v=\frac{bm+(H_*-s)A-sV}{s+f}>-s-\frac{sV}{s+f}.
$$

By R2, (R4) and $U'=x-sU$ we have
$$
B'=\left(\frac{2U'}{q'}-1-2q\right)B-\frac{2vD}{q'},\qquad
D'/D=xB/D-(2+3q).
$$
For the first, the variation identity in R2 gives $q'(q'\delta v-aQ)=U'B-vD$ by expansion. Consequently
$$
G_0'=\left(\frac{3U'}{q'}-q\right)G_0-\frac{x}{q'}G_0^2-2v.
$$
At $G_0=4$ its derivative would be
$$
-4\frac{x+3sU}{q'}-4q-2v<-4(3s+q+3sM/f)-2v<0,
$$
using $U/q'=A/f=1+M/f$. Since $G_0$ starts at zero it cannot reach four.

### S3. Gains from $3/2$ to $7c$

Use $\psi(q)=1/(s+1/2)^2$, so $\Theta_x/\psi_x=3/(2s+1)$ and $\psi_x<0$. Integrating (R4) yields
$$
-\partial_I\int_0^T \psi(q)(P(q)-pm)\,dt
=\int_0^T(-\psi_x)\left[D+\tfrac12\left(s-\frac{3q'}{2s+1}\right)B\right]dt>0 .
$$
Indeed where $q'>0$ it suffices that $q'(3/(2s+1)-1/2)<s$ by the bound on $G_0$. Where $q'\le0$ positivity is immediate. On the arc with $q'>0$ set $z=L/c$. Then
$$
0<\frac{q'}{s^2}<\frac{z(15/2-z)}{(1+z)^2}<\frac53,
\qquad s\left(\frac{3}{2s+1}-\frac12\right)=\frac{s(5/2-s)}{2s+1}<\frac35.
$$
The first bound uses $m+1/8\le (15/2)c$, and both strict numerical comparisons follow from quadratics with negative discriminants. The desired inequality follows.

### S4. A chord through the origin

To contradict this derivative, put $F(q)=\psi(q)(P(q)-pm)$, freezing the value of $m$ at the neutral point since $m_I=0$. Write $l<0<r$ for the two extrema of $q$ and $L_H$ for the affine chord of any function $H$ between $l,r$. Put $J_0(q)=(q-l)(r-q)$, $S(q)=2+l+r+q$. Then
$$
L_P-P=J_0 S,\qquad
F-L_F=J_0 R,\qquad
R(q)=\frac{j(1/y+1/t+1/z)-h}{ytz},
$$
where, locally in this chord computation, $x_0=3/2$, $y=x_0+l$, $t=x_0+q$, $z=x_0+r$, $h=p+7/4$ and $j=p(m+1/2)+3/8$. The second identity follows by dividing $P(q)-pm$ by $t^2$. Apart from an affine function the quotient is $h/t-j/t^2$.

Set $\Delta=-lr$, $D_0=L_P(0)-pm=\Delta S(0)-p(m-1)>0$ by the $P$ chord argument. Let $\lambda=-L_F(0)/D_0=(p(m-1)/x_0^2+\Delta R(0))/D_0$. Then $F_* = F+\lambda(P-pm)$ has chord through the origin and strictly positive slope. Indeed $P(l)<pm<P(r)$ by the mean identity and strict increase of $P$. Thus $L_F(0)<\psi(r)D_0$ since $\psi(l)>\psi(r)$, and $F_*(r)>0$ follows.

It remains to check $F_*$ lies strictly below its chord in the interior. This is equivalent to $\lambda S(q)>R(q)$, or
$$
p(m-1)(S(q)/x_0^2+R(q))-\Delta[S(0)R(q)-S(q)R(0)]>0.
$$
Here is a polynomial certificate using the full box $0<b\le1/2$, $-b\le l\le0$, $0\le r\le m+1/8-b$, $-b\le q\le m+1/8-b$, $3/2\le m\le7$. Multiply the left side by $x_0^2 y^2 z^2 t^2$ to obtain the polynomial
$$
\mathcal P=p(m-1)[S(q)y^2 z^2 t^2+x_0^2N(t)]
-\Delta[S(0)x_0^2N(t)-S(q)t^2N(x_0)],\qquad
N(t)=j(yt+zt+yz)-hyzt .
$$
For each row in order, replace the specified variable $u$ by $(a+uw)/(1+u)$ and multiply by $(1+u)^n$. The indicated $n$ is the degree in $u$ before that replacement.

| $u$ | $a$ | $w$ | $n$ |
|---|---|---|---|
| $l$ | $-b$ | $0$ | 3 |
| $r$ | 0 | $m+1/8-b$ | 3 |
| $q$ | $-b$ | $m+1/8-b$ | 3 |
| $b$ | 0 | $1/2$ | 8 |
| $m$ | $3/2$ | 7 | 6 |

The function **check_chord** in **run.py** verifies that the result has 3,584 positive coefficients and no negative coefficients. More precisely it contains every monomial of the corresponding multidegrees $3,3,3,8,6$ except those with $b$ exponent zero. This proves strict positivity in the box for $b>0$, including the upper substitution endpoints by taking the leading coefficients there.

With $l,r,m,\lambda$ frozen, the signed chord derivative (R2) applied to $L_{F_*}-F_*$ now forces $\partial_I\int F_*\,dt>0$ since the derivative of the chord integral is its positive slope times $\rho_I\ge0$. The contribution from $\lambda(P-pm)$ has derivative zero. This contradicts the negative derivative above.

### S5. Gains below $3/2$

Use the original R4 weight $1/(s^2+ds+k)$, where $d>0$ solves $(1+d)(d^2+d+p)=pm$ and $k=d^2+d+p$. Here $d<9/100$ since $d(1+d)^2=p(m-1-d)$ would fail for $d\ge9/100$ using $p\le1/4$. Thus $k<7/20$. The positive ratio in R4 satisfies
$$
\frac{-\Theta_x}{-s\psi_x}
\le\frac{3us^2+(u^2+8k)s+3uk}{2s^2(s^2+k)},\qquad u=9/100.
$$
The bound decreases in $s$, so take $s=1/2+L$. We need only consider $q'>0$. Since $q'<L(13/8-L)$, to prove the ratio times $q'$ is less than one it suffices to check
$$
2s^2(s^2+k)-L(13/8-L)[3us^2+(u^2+8k)s+3uk]>0.
$$
This is affine in $k$. At $k=0$ all coefficients in $L$ are positive. At $k=7/20$ the polynomial is exactly
$$
2.27L^4+6.63935L^3+0.2641375L^2-0.84483125L+0.3.
$$
For $L\le1/3$ the last two terms have positive sum, and for $L\ge1/3$ the sum of the first four terms is positive since after division by $L$ it increases and is positive at $1/3$. Hence $-s\psi_x+q'\Theta_x>0$. Integrating (R4) gives $dT_I-\rho_I>0$, contradicting $T_I<0$ and $\rho_I\ge0$.

Together S3–S5 give $\rho_I<0$ for all possible neutral cycles below the threshold of Part C. The argument in R5 now gives strict attraction of every cycle and uniqueness.
