# Wilhelm–Heinrich uniqueness via the variation of a convex moment

**Round 9 · Candidate proof for review.** For positive rate constants with $\kappa_1-\kappa_4>\kappa_3+\kappa_5$, we propose that there is exactly one nonconstant positive periodic orbit modulo translation, and both transverse multipliers have modulus strictly below one. The new route uses scalar inequalities and no numerical trajectory enclosures. The [Lean companion](https://github.com/bigdog69-lab/left-to-solve-biology/tree/ab66138a2ceec07d573f65e140918a177c5ccb49) reduces the exact statement proposed in [#463](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/463) to explicit dynamical inputs. Section X lists the open obligations. The [certified-computation claim](../../evidence/wilhelm-heinrich-oscillator-unique-limit-cycle/bigdog69-lab-1/README.md) remains restricted to its specified subdomains.

**Idea.** Fix the filter rates. If strict attraction ever fails, take the largest gain at which it fails. A strictly unstable cycle persists at higher gain, so a failure there must be neutral. On a neutral cycle the logarithmic derivative $q$ of a positive solution of the system on minors moves strictly faster through every interior level as the action increases to first order. A convex moment of $q$ then gives one constraint on the derivatives of the multiplier and the period. A second weight gives an incompatible constraint unless the multiplier decreases. This forces a nearby strictly unstable cycle at a larger gain, contradicting maximality.

**Review guide.** For the new argument, use R1 for coordinates, W for the global convergence and multiplier identification, and V for the local shooting argument. Read R2–R3 and the identity (R4), S1, the first and last equations for the rising arc in S2, T and U1–U2 for the neutral sign, and S5 for low gain. U3–U6 handle large gain. U3b gives the route used in Lean. Apply the compactness argument from R1 with upper endpoint $11c$ and the maximum argument in R5. The old regional computations and the 3,584-coefficient calculation in S4 are independent checks. Neither is needed on this route.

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

The [Round 8 sources](https://github.com/bigdog69-lab/left-to-solve-biology/tree/97517f1d8604964bfaad797cbe51331634a6a057) check the variation determinant, chord sign including both turning points, period comparison, and the maximum argument from specified inputs. The final conditional theorem uses the exact type of [the proposed statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/463). Its hypotheses include producing the cycle relation, local charts with the prescribed first variations, geometric and regional inputs, compactness and the implication from failure of the reduced theorem to a cycle with multiplier at least one. The evidence README gives replay commands. The analytical construction of these inputs and the error analyses of the finite enclosures require review. This note does not claim a completed Lean proof.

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

## T. Replacing the coefficient calculation in S4 with a short inequality

Keep S1–S2, the split at $m=3/2$ and the low-gain proof S5. For $3/2\le m\le 11c$ let $x=-l$, the magnitude of the minimum of $q$ at the neutral cycle. Use $x$ only as a constant in this section. Thus $0<x<b\le1/2$, $r>0$ and $r<m+1/8-b$ by S1. Put $d=m-1$ and $h=p-x(1-x)$. Then
$$
0\le h\le (1-2x)^2/4.
$$

Use the weight $\psi(q)=(1+q+x)^{-2}$. This replaces $1/2$ in the shift of S3 by $x$. In (R4), $\Theta_x/\psi_x=3x/(s+x)\le 3/(2s+1)$, where the subscripts still mean scalar differentiation in $q$. When $q'>0$ use the extended estimate in U1–U2 below. When $q'\le0$ the integrand is strictly positive immediately. Therefore $\partial_I\int \psi(q)(P(q)-pm)\,dt<0$, freezing $m$ and $x$ at neutrality.

### T1. The new chord

Set
$$
\begin{aligned}
D_0&=xr(2-x+r)-pd>0,\\
z&=1+x+r,\\
N&=pd+[(x+2)(pd+hx)-x^3]r+[pd+hx-x^2]r^2,\\
\lambda&=N/(D_0 z^2),\\
B_0&=pm-P(-x)=pd+x[p+(1-x)^2],\\
K&=(1+\lambda)B_0/x.
\end{aligned}
$$
Positivity of $D_0$ is the cubic chord bound in R3. We have $pd\ge x(1-x)/2\ge x/4$. Thus the coefficients of $r$ and $r^2$ in $N$ are respectively at least $3x/8$ and $-x/4$, since $(2+x)(1-x)/2-x^2\ge 3/8$ for $0\le x\le 1/2$. If $r<2$, then $N\ge x(2-r)(1+2r)/8>0$. For $r\ge2$, $d>7/8+x$ and $(7/8+x)(1-x)>x$, so the quadratic coefficient is positive. This proves $\lambda>0$ and $K>0$.

Let $G(q)=Kq-(\psi(q)+\lambda)(P(q)-pm)$. By definition $G(-x)=0$. Expansion gives
$$
xz^2 G(r)=(r+x)(N-\lambda D_0z^2)=0.
$$
At the left endpoint use $P'(-x)=h+(1-x)(1-2x)$ to get
$$
\begin{aligned}
xG'(-x)&=(1+\lambda)[(1-2x)B_0-xP'(-x)]+2\lambda xB_0,\\
(1-2x)B_0-xP'(-x)&=pd(1-2x)-2hx^2>0.
\end{aligned}
$$
Indeed $pd\ge x(1-x)/2$ and $2hx^2\le x^2(1-2x)^2/2$, with $1-x>x(1-2x)$.

### T2. Positivity between the endpoints

Write $w=q+x$, $t=1+w$ and $j=p(m+x)+x^2(1+x)>0$. Direct division gives
$$
G(q)=\frac{w(r-q)}t
\left[\frac{G'(-x)}{x+r}+w\left(\frac{j}{tz}+\lambda(t+z+1-3x)\right)\right].
$$
To verify the formula, divide $G$ by $w/t$ and use $Kx=(1+\lambda)B_0$. As a function of $t$, the quotient is affine plus $-j/t-\lambda(t^3-3xt^2)$. Its endpoint values are $G'(-x)$ at $1$ and zero at $z$. Subtract its chord to obtain the displayed identity. In particular $G(q)>0$ for $-x<q<r$.

By (R2), $\partial_I\int G(q)\,dt<0$. But $\partial_I\int(P(q)-pm)\,dt=0$ at the neutral cycle. Thus $K\rho_I<\partial_I\int\psi(q)(P(q)-pm)\,dt<0$, proving $\rho_I<0$. This proof uses no multivariate coefficient test. Use U for the extended range and V–W for the dynamical inputs.

## U. Closing the upper end analytically

Here is a route to the regional inputs that needs neither time stepping nor a multivariable coefficient test. We use the chord comparison of T and the identities of R. First we extend the neutral-cycle argument up to $m=11c$. Then we exclude every failing cycle for $m\ge11c$ by estimating two exponentially weighted masses of one pulse. This replaces the finite enclosures in C5–C6 as well as those in D–E, J and O–Q. All decimals here are exact rationals.

### U1. A stronger bound on the rising arc of the Perron slope

Keep the notation of R and S1. Assume $m\le11c$. We show that
$$
G_0=q'B/D<3 .
$$
It suffices to consider the arc $q'>0$, where $f>0$. At the beginning of the arc $v>0$ and $V<m+1/8$ as in S2. Fix any time $t$ on this arc and write $C=\max(m+1/8,45M(t)/4)$. We claim
$$
V(t)<C.
$$
Indeed, $L<m+1/8\le C$ by S1 and $L<45c/4$ since $c\ge1/2$. Up to $t$, $LM<cC$ as $M$ is increasing. At any first contact $LV=LC$ the S1 filter equation gives
$$
(LV-LC)'=(L-C)q'+L(LM-cC)<0,
$$
which is impossible.

Since $M=s-b$, $m\le11c\le11s$ and $s\ge c\ge1/2$, it follows that
$$
V-\frac{bm}s \le\max\left(11M+\frac18,\frac{45M}4\right)
<2s+\frac{21M}{2}
\le(s+f)\left(5-\frac{3}{2s}+\frac{9M}{2f}\right).
$$
For the last inequality use $5-3/(2s)\ge2$ and $2f+9sM/(2f)\ge6\sqrt{sM}\ge6M$. By S1,
$$
-v=\frac{sV-bm+(s-H_*)A}{s+f}
<s+\frac{sV-bm}{s+f}
<6s-\frac32+\frac{9sM}{2f}
$$
since $A=M+f<s+f$. If $G_0$ first reached $3$, its differential equation in S2 and $U/q'=1+M/f$ would give
$$
G_0'=-9sU/q'-3q-2v=-12s+3-9sM/f-2v<0 .
$$
This is impossible because $G_0$ starts at zero.

### U2. Extending the sign in S3

Assume now $m\le11c$. We need the bracket
$$
D+\tfrac12\left(s-\beta q'\right)B>0
\qquad \left(0\le\beta\le\frac{3}{2s+1}\right).
$$
This covers the weight of T. For $q'\le0$ it is immediate. On $q'>0$, by U1 with $g=\max(3,s+1/4)$ it suffices that $q'(3/(2s+1)-2/g)<s$. For $s\ge7/4$ the difference in parentheses is nonpositive. Below $7/4$ we have $g=3$ and $L<5/4$. Use $q'<L(11c+1/8-L)$ from S1. Setting $h=c-1/2\ge0$, the required positivity follows from
$$
\begin{aligned}
3s(2s+1)-L(11c+1/8-L)(7-4s)
={}&-4L^3+67L^2/2-153L/8+3\\
 &+h(40L^2-41L/2+9)+h^2(44L+6)>0.
\end{aligned}
$$
The coefficient of $h$ has negative discriminant. For $L\le1/2$ the first line on the right is at least $63L^2/2-153L/8+3>0$ by its negative discriminant. For $1/2\le L\le5/4$ it is at least $57L^2/2-153L/8+3$, positive and increasing there.

Thus the modified weight and chord proof of T apply for $3/2\le m\le11c$. The proof of S5 for $1<m\le3/2$ is unchanged. This gives $\rho_I<0$ at every possible neutral point up through $11c$.

### U3a. Locating the pulse for $m\ge11c$

Switch to the fast time of O1, using $u,v,w$ there. Thus
$$
u'=(1-w)u,\quad v'=u-\alpha v,\quad w'=v-hw,\qquad
\lambda=m/c=1/\alpha\ge11,\quad \mu=h/\alpha\in(0,1].
$$
Put $P=1-\min w$, $n=\max w$, and $r=w'$ on the rising branch. The mean of $w$ is one and $\mathcal M=\int_0^T u=\alpha hT$ for the least period $T$. Count time from the crest of $u$ so $w(0)=1$, $r_c=w'(0)>0$, $u_c=u(0)$. The single crest and trough and $P>9/11$ follow from C1–C2.

We use just the rising-branch barrier of C3 and the decay argument of C4 to prove $P>0.95$. In C3 take $L=11$, upper rate ratio one and $A$ as in the table. With $\gamma=(2+2/(11A))/8$, that argument gives, when $P\ge A$,
$$
r>A j-\gamma j^2\quad(0<j=w-(1-A)\le A),\qquad
r_c\ge (1-\gamma)A^2\ge R,\qquad
u_c\ge (1/2-\gamma/3)A^3\ge C.
$$
All three rows satisfy the barrier hypotheses $11A\ge3$ and $4\cdot11^2 A(1-A)\ge1$.

| $A$ | $R$ | $C$ | $K$ | $Z$ | Next lower bound on $P$ |
|---|---|---|---|---|---|
| $9/11$ | $0.483$ | $0.223$ | $5.8$ | $5.6$ | $0.90$ |
| $0.90$ | $0.587$ | $0.297$ | $6.8$ | $6.7$ | $0.95$ |
| $0.95$ | $0.655$ | $0.350$ | — | — | — |

For the first two rows the C3 estimate of $w(\lambda)$ after the crest, with its monotonicity in $r_c,u_c$, gives
$$
n\ge e^{-1}+(1+11 B_*)H_\mu(1),\qquad
B_*=R+2C(1-2/11)\exp(-(2R+C)/3).
$$
Indeed keep just $0\le t\le2$ in the lower integral after replacing the crest data by $R,C$, use $H_\mu(1-t/\lambda)\ge(1-2/11)H_\mu(1)$, and apply Jensen to $\exp(-Rt^2/2-Ct^3/6)$. By Jensen again $H_\mu(1)\ge\exp(-(1+\mu)/2)$. Multiplication by $1+\mu$ gives
$$
(1+\mu)n\ge e^{-1}+(1+11B_*)e^{-1/2}>K
$$
since $(1+\mu)e^{-(1+\mu)/2}$ increases up to $\mu=1$.

For C4 take $N=K/(1+\mu)$, using the actual fixed value $\mu$ as both rate endpoints. All comparisons in C4 are weak in the rate endpoints and continue to hold when the two endpoints coincide. Its attenuation exponent is at least $11(0.629 K/2-0.75)-1.444>10$. For the response in C4, $\int_0^\infty H(z,\mu)\,dz=1+\mu$ and $H(z,\mu)\le(1+z)e^{-z}$. Therefore
$$
N g(Z,\mu)\ge K(1-(Z+2)e^{-Z})>Z .
$$
If $\mu\le1/2$, use $H(Z,\mu)\le2 e^{-Z}$, and otherwise $N\le2K/3$. In both cases
$$
N(H(Z,\mu)+e^{-10})\le (2K/3)(1+Z)e^{-Z}+K e^{-10}
$$
is less than $0.10$ and $0.05$, respectively for the first and second rows. These are the sufficient conditions (R) of C4 and prove the two implications. The third row now applies.

### U3b. A direct depth estimate from the first crest

This argument deduces $\min w<0.05$ directly from the first pair of crest estimates in U3. It does not require the filter response after a maximum of $w$ from C4 or the intermediate estimate $\min w<0.1$. All decimals denote exact rationals.

Use fast time with $0<h\le a\le1/11$, $u'=(1-w)u$, $v'=u-av$, $w'=v-hw$ and a positive periodic trajectory. Put the crest of $u$ at $0$, so $w(0)=1$. Write $r=v(0)-h$, $C=u(0)$ and take
$$
r\ge R=0.483,\qquad C\ge C_0=0.223.
$$
These are precisely the first row of U3, from C2 and the rising barrier in C3 for $A=9/11$. Only the rising barrier of C3 is used. The same contact inequalities as in **BarrierAlgebra.lean** apply with $\beta=0.278$ since $A(1-A)>ah$ and
$$
A(2\beta-1/2)+(2/11)(\beta-1/2)-1/(242A)>0.
$$
Indeed the first contact argument in C3 then gives $r\ge(1-\beta)A^2>R$ and $C\ge(1/2-\beta/3)A^3>C_0$.

The elementary filter bounds $u\le(1+a)v$ and $v\le(1+h)w$ yield $r\le1$ and $C\le(12/11)^2<1.2$. To obtain them, first apply the periodic minimum principle to $(1+a)v-u$, whose derivative plus $a$ times itself equals $wu$. Now $v'\le v$, so the same argument applies to $(1+h)w-v$.

#### Initial mass

Set $t_0=1.25/h$ and
$$
M=1+\frac{v(0)+\int_0^{t_0}u(t)\,dt}{a}.
$$
We show $M>10$. For $t\ge0$ we have $v(t)\le v(0)+Ct$, so comparison in $w'+hw=v$ gives $w(t)\le1+rt+Ct^2/2$. Consequently $u(t)\ge C\exp(-rt^2/2-Ct^3/6)$.

For $i=0,1,2$, put $A_i=((i+1)^3-i^3)/6$, $B_i=((i+1)^4-i^4)/24$. With $a_i=RA_i+C_0B_i$ we have
$$
(a_0,a_1,a_2)=(431/4800,5623/8000,51203/24000),\qquad
(E_0,E_1,E_2)=(0.913,0.494,0.118),\qquad E_i<e^{-a_i}.
$$
On each interval $[i,i+1]$ apply $e^{-x}\ge E_i(1+a_i-x)$ to $x=rt^2/2+Ct^3/6$. This follows from $e^{a_i-x}\ge1+a_i-x$ when the factor is positive, and is immediate otherwise. Put $S=\sum E_i=1.525$, $K=\sum E_i A_i=6613/6000<1.11$, $J=\sum E_i B_i=5331/8000<0.67$. Integration gives
$$
\begin{aligned}
r+\int_0^3u(t)\,dt
&\ge R+C_0S+(r-R)(1-KC_0)\\
&\qquad +(C-C_0)(S-JC-K(r-R))\\
&\ge R+C_0S=0.823075 .
\end{aligned}
$$
Here $S-0.67(1.2)-1.11(1-R)>0$. Since $v(0)=r+h$ and $t_0>3$, the asserted bound on $M$ follows.

#### Lower response through the cutoff

With zero input from the crest, the two filters give the lower bound
$$
w(t)\ge W_0(t)=e^{-ht}\left(1+v(0)\int_0^t e^{-(a-h)s}\,ds\right).
$$
In particular $W_0(t)\ge e^{-t/11}(1+Rt)$, by replacing the integrand by its endpoint value. The latter function is concave on $[0,4]$ and its value at $4$ exceeds $2$. Also the integral at $t_0$ is at least $1/a$, since $\int_0^t e^{-ks}\,ds\ge t/(1+kt)$ for $k\ge0$ and $ht_0\ge1$. Hence $W_0(t_0)\ge e^{-1.25}(1+11R)>1.8$. The derivative of $W_0$ multiplied by $e^{ht}$ is decreasing, so $W_0$ takes its minimum on $[4,t_0]$ at an endpoint. Thus
$$
w(t)\ge1+0.25t\quad(0\le t\le4),\qquad
w(t)\ge1.8\quad(4\le t\le t_0).
$$
In particular $\int_0^{t_0}(w-1)\ge 2+0.8(t_0-4)=1/h-1.2>0.864/h$.

#### A time at which inhibition is small

Let $t_*=(M-0.9)/h>t_0$. Keep the actual input until $t_0$ and set it to zero from $t_0$ onwards. Write $V,W$ for these two filter states, so $w\ge W$, and put $N=W+V/a$. During the forcing $N'=u/a-hW$, and after the cutoff $N'=-hW$. Hence for $t\ge t_0$,
$$
h\int_0^t W=M-N(t),\qquad N(t_0)\le M.
$$
For $\tau=t-t_0\ge0$, $V(t)=v(t_0)e^{-a\tau}$. Integrating $N'+hN=hV/a$ gives
$$
N(t)\le M(1+h\tau)e^{-h\tau}.
$$
At $t=t_*$ this is bounded by $M(M-1.15)e^{-(M-2.15)}\le 88.5e^{-7.85}<0.036$ since the expression decreases for $M\ge10$. In particular
$$
h\int_0^{t_*}(W-1)=0.9-N(t_*)>0.864 .
$$
On $[t_0,t_*]$ the function $e^{ht}W'(t)$ decreases, so $W$ is increasing and then decreasing, with either phase possibly empty. Since $W(t_0)>1$, the function $\int_0^t(W-1)$ takes its minimum on this interval at one of its two endpoints. Both endpoint estimates therefore yield
$$
u(t)\le C e^{-0.864/h}\le1.2e^{-0.864/h}<0.012h^2\le0.012ah
\qquad(t_0\le t\le t_*).
$$
For the strict numerical inequality use $x=1/h\ge11$ and $e^{0.432x}>10x$ since it holds at $11$ and $e^{0.432x}/x$ increases.

The difference between the actual and truncated filters has zero initial state at $t_0$ and forcing bounded by $0.012ah$, so $0\le v-V\le0.012h$ and $0\le w-W\le0.012$ on this interval. Consequently
$$
w(t_*)\le N(t_*)+0.012<0.048<0.05 .
$$
This uses only forward integral and differential comparisons, without assuming that $t_*$ is shorter than a period. It closes the input needed for the final $A=0.95$ rising barrier.

### U4. Mass and height at the crest

Use $R=0.655$, $C=0.350$ throughout this section. For $t\ge0$, $v(t)\le v(0)+u_c t$ implies $w(t)\le1+r_c t+u_c t^2/2$, so
$$
u(t)\ge u_c\exp(-r_c t^2/2-u_c t^3/6).
$$
The zero-input response also gives
$$
w(t)\ge e^{-ht}\left(1+v(0)\int_0^t e^{-(\alpha-h)z}\,dz\right)
\ge e^{-t/11}(1+Rt).
$$
The latter is at least $1+0.35t$ on $[0,4]$ by concavity there and evaluation at the endpoints. In particular, the segment from the preceding minimum of $w$ through time $3$ lies in one traversal. Integrating $u=w''+(\alpha+h)w'+\alpha h w$ from that minimum to the crest, then using the post-crest estimate, gives
$$
\mathcal M\ge r_c+0.95(\alpha+h)+
\int_0^3 u_c\exp(-r_c t^2/2-u_c t^3/6)\,dt
> 1.11+0.95(\alpha+h).
$$
For the last step the displayed bound increases with $u_c$ by substituting $u_c^{1/3}t$, and its derivative in $r_c$ is nonnegative since $\int_0^\infty(u_c t^2/2)\exp(-u_c t^3/6)\,dt=1$. After replacing $r_c,u_c$ by $R,C$, Jensen on each unit interval bounds the integral below by
$$
C\sum_{i=0}^2\exp(F(i+1)-F(i))>0.457,\qquad F(t)=-Rt^3/6-Ct^4/24.
$$

For a proof of the strict mass bound without differentiation under the integral, use the independent estimate $u_c\le0.65$ proved below. Write $A_i=((i+1)^3-i^3)/6$, $B_i=((i+1)^4-i^4)/24$, and $a_i=RA_i+CB_i$ for $i=0,1,2$. Put $(E_0,E_1,E_2)=(0.882,0.373,0.048)$. Then $E_i\le e^{-a_i}$ for all three exponents $a_i=99/800,2359/2400,7253/2400$. The supporting line inequality
$$
e^{-x}\ge E_i(1+a_i-x)
$$
follows from $e^{a_i-x}\ge 1+a_i-x$ when the right-hand side is positive and is immediate otherwise. Integrate this with $x=r_c t^2/2+u_c t^3/6$ on $[i,i+1]$. Summing the results yields
$$
r_c+\int_0^3 u(t)\,dt\ge R+1.303C+
(r_c-R)(1-881u_c/1200)+(u_c-C)(1.303-3199u_c/8000)\ge1.11105.
$$
This is the argument checked by **PostMass.lean**.

To bound the height, let $\sigma<0$ denote the crossing $w=0.1$ before the crest. On $[\sigma,0]$, the last row of U3 gives
$$
r\ge 0.68(w-0.05)\ge0.34w,\qquad -\sigma\le\log(19)/0.68<4.4 .
$$
The filters give $u\le(1+\alpha)v$ and $v\le(1+h)w$, by integrating the growth bounds $u'\le u$ and then $v'\le v$. Thus $r\le w$, $u(\sigma)<0.12$ and $u(\sigma)-0.9 r(\sigma)\le0.1(0.1+\alpha)+0.1(1+\alpha)h<0.03$. Using $u'=(1-w)u$ and integrating by parts,
$$
u_c=u(\sigma)-0.9r(\sigma)+
\int_{0.1}^1\left[r+(\alpha+h)(1-w)+\alpha h\frac{w(1-w)}{r}\right]dw
\le 0.03+0.495+0.405\left(\frac2{11}+\frac1{121\cdot0.34}\right)<0.65.
$$

### U5. Two exponential moments

Set $s_0=\sigma-1.3/h$, $s_1=1.1/h$. By U4, $hT=\mathcal M/\alpha>12$, while $h(s_1-s_0)<2.8$. For $0\le t\le1.3/h$ we have $w(\sigma-t)\le0.1 e^{ht}$ and hence
$$
u(\sigma-t)\le u(\sigma)\exp\big(-t+0.1(e^{ht}-1)/h\big)\le u(\sigma)e^{-0.79t}
$$
by convexity of the exponent. In particular $u(s_0)\le0.12\exp(-1.033/h)$. From $\sigma$ to the crest use $j=w-0.05$ and $\gamma<0.274$ as in the third row of U3. Since $j'\ge j(0.95-\gamma j)$ and $j(0)=0.95$, we get
$$
\int_{\sigma}^0 j(t)\,dt \le\int_0^{0.95}\frac{dj}{0.95-\gamma j}
=\log\big((1-\gamma)^{-1/\gamma}\big)<\log(3.25).
$$
Thus throughout $s_0\le t\le0$,
$$
u(t)\le0.65\min(1,3.25 e^{0.79t}).
$$

On $[4,s_1]$, the zero-input response displayed in U4 stays above $2.4$. Indeed its derivative multiplied by $e^{ht}$ is decreasing, so its minimum is at an endpoint. The value at $4$ is at least $e^{-4/11}(1+4R)>2.4$. At $s_1$ the integral inside that response is at least $1/\alpha$ by $e^z\ge1+z$ for $z=(\alpha-h)s_1$ (the equal-rate integral is $s_1$), giving $w(s_1)\ge e^{-1.1}(1+11R)>2.4$. Thus
$$
u(t)\le0.65\begin{cases}
e^{-0.175t^2}&0\le t\le4,\\
e^{-2.8-1.4(t-4)}&4\le t\le s_1 .
\end{cases}
$$
At $s_0$ and $s_1$ we have $u<0.01h^3$ by the bounds $0.12e^{-1.033/h}$ and $0.65e^{2.8-1.54/h}$, respectively, since after division by $h^3$ both increase up to $h=1/11$. The only crest of $u$ lies in the pulse. Hence $u<0.01h^3$ on $[s_1,s_0+T]$ as well.

Two details used in the Lean version simplify these estimates. First, $r\le w$ gives $\sigma\le-\log(10)<-2$. Also $w-0.21\le(5/4)w'$ on $[\sigma,0]$ by the lower bound on $r$. Thus $\log u-0.79t+(5/4)w$ is nondecreasing there, with $(5/4)(1-w)\le9/8<\log(3.25)$. This proves the negative-time envelope without using the logistic integral. At both ends the envelopes give the common upper bound $2.16\exp(-1/h-7/4)<0.01h^3$. To check the last inequality, $e^{17/4}>66$ and $e^x\ge 1+x$ imply $e^{(1/h+7/4)/3}>6/h$ for $1/h\ge11$.

With $z=0.6$, put $W_\pm=\int_{s_0}^{s_1} e^{\pm zt}u(t)\,dt$. We have
$$
\begin{aligned}
 W_-&\le 0.65\left(\frac{e^{1.5z}-1}{z}+\frac{e^{1.5z}}{0.79-z}+\frac1z\right)<11.1,\\
 W_+&\le 0.65\left(\frac1z+4e^{z^2/0.7}+\frac{e^{-2.8+4z}}{1.4-z}\right)<6 .
\end{aligned}
$$
For $W_-$ split at $-1.5$ and $0$, using $3.25<e^{0.79\cdot1.5}$. For $W_+$ split at $0$ and $4$ and bound $zt-0.175t^2$ by its maximum.

### U6. Growth of the positive linear system

In the same fast time, use the positive solution of the system on minors as in O2, now shifted by $0.9h$. Denote its components by $l,n_2,r_2$ and put $d=\alpha-0.9h>0$. They obey
$$
l'=n_2-0.1h l,\quad n_2'=r_2-d n_2,\quad r_2'=u l-(\alpha+0.1h)r_2.
$$
Normalize $M=l+n_2/d+r_2/(\alpha d)$ to one at $s_0$. Then
$$
M'=(u/(\alpha d)-0.1h)l-0.1h r_2/(\alpha d).
$$
In particular $M'\le0$ on $[s_1,s_0+T]$ by U5 and $\alpha d\ge0.1h^2$.

On $[s_0,s_1]$, variation of constants gives
$$
l(t)\le1+\int_{s_0}^t\frac{(t-s)^2}{2}\,u(s)l(s)\,ds .
$$
Indeed with zero input the norm is nonincreasing, and the kernel carrying the forcing $ul$ from the third component to the first is bounded by dropping all diagonal losses. Use $y^2/2\le0.76 e^{zy}$ for $y\ge0$ by maximizing the quotient. Set $B(t)=\int_{s_0}^t e^{-zs}u(s)l(s)\,ds$. Then $B'\le e^{-zt}u+0.76uB$ and integration yields $B(t)\le e^{0.76\mathcal M}W_-$. Returning to the inequality for $l$ gives
$$
\int_{s_0}^{s_1}u l\le\mathcal M+0.76e^{0.76\mathcal M}W_+W_-
<\mathcal M+51e^{0.76\mathcal M}.
$$
Consequently
$$
\rho e^{0.9hT}=M(s_0+T)\le M(s_1)
<\frac{52\lambda^2}{1-0.9\mu} e^{0.76\mathcal M}
$$
since $\alpha d=(1-0.9\mu)/\lambda^2$ and $(\alpha d+\mathcal M)e^{-0.76\mathcal M}<1$. By U4 it remains to see
$$
(0.9\lambda-0.76)\left(1.11+\frac{0.95(1+\mu)}{\lambda}\right)
-2\log\lambda+\log(1-0.9\mu)-\log52>0.
$$
This expression increases in $\lambda\ge11$ and is concave in $\mu\in[0,1]$. At $\lambda=11$ its two endpoint values exceed $2$ and $0.6$, respectively. Hence $\rho<1$. Together with U1–U2, the compactness and maximum argument of R5 with upper endpoint $11c$ now gives the proposed uniqueness result.

All numerical comparisons in U can, for example, be checked by moving logarithms into exponentials and using $\sum_{i=0}^{48}x^i/i!$ for $0\le x\le20$ with error below $x^{49}/(49!(1-x/50))$ for $x>0$, taking reciprocals for negative arguments.

## V. Testing the shooting Jacobian directly

Here is a second proof of the local rank and sign assertions in K1–K3. It uses the negative initial log trough as the local parameter. Thus it only needs a sign at one point of the variation. **Orientation.lean** verifies the identities, the rank test and the gain derivative sign from the differential and endpoint data specified below.

Write $x=pX$, $g=a'$, with the notation of R1. Set time zero at a trough, so $v(0)=0$ and $a(0)>0$. Let $(h,i,j)$ vary $(\log X,v,a)$ at fixed physical time with gain derivative $\mu$. The linearized equations and endpoints are
$$
h'=i,\qquad i'=j,\qquad j'=p\mu-j-pi-xh,
\qquad (h,i,j)(t+T)-(h,i,j)(t)=\sigma(v,a,g)(t),
$$
where $\sigma$ is minus the period derivative. For the shooting Jacobian the endpoint equality at $t=0$ extends to every $t$ by uniqueness of the linear variational equation.

Use the three minors
$$
W=vi-ah,\quad U=vj-gh,\quad V=aj-gi,\qquad
C=U+W,\quad D=V+cU+c^2W.
$$
Here $U,V,C,D$ are local to Part V. The minors are periodic and
$$
W'=C-W,\qquad C'=D-cC+p\mu v,\qquad
D'=xW-bD+p\mu(a+cv).
$$
For the homogeneous system the order of factors is now $1,c,b$. This order has the same multiplier $\rho$ used in R1. Indeed if $w$ is the first component of the positive solution in G4, its next components in this order are $(\partial+1)w$ and $(\partial+c)(\partial+1)w$. Both are positive since $(\partial+b)w>0$, $(\partial+c)(\partial+b)w>0$ and $c\ge b$. Take the positive adjoint with reciprocal multiplier as in G4, now written
$$
A'=A-xG,\qquad B'=cB-A,\qquad G'=bG-B .
$$
Put $L=AW+BC+GD$. Then $L'=p\mu H$ with $H=Bv+G(a+cv)$. Evaluate the same expression $L$ on the jet of $3+tv$, and add $((cG+B)/2+pG)v^2$ to get $P$. Its three raw minors are $v^2-3a$, $2va-3g$ and $2a^2-gv$, so $P$ also has multiplier $1/\rho$. Differentiation gives
$$
P'=3pmH-w_0,\qquad
w_0=Ga^2+\left[A/2+3p(B+(1/2-b)G)\right]v^2 .
$$
Thus $J=3mL-\mu P$ satisfies
$$
(\rho^{-1}-1)J(0)=\mu\int_0^T w_0\,dt .
$$
This is (K3). The integral is positive since $b\le1/2$ and $a(0)>0$. In particular $\mu=0$ at neutrality.

### V1. A maximum principle at neutrality

At $\rho=1$ the three functions $AW,BC,GD$ are periodic, and their sum is constant. At a stationary point of any one of them its sign equals the sign of the next one in cyclic order, since their derivatives are
$$
AC-xGW,\quad BD-AC,\quad xGW-BD.
$$
If the largest value among the three functions were $M>0$ and the smallest were $n<0$, the sum at a maximizer would be strictly greater than $M+n$ and at a minimizer strictly less. Hence either all three functions are nonnegative or all three are nonpositive.

Fix the initial log trough and the section, so $h(0)=i(0)=0$. Then $W(0)=C(0)=0$. The sign conclusion forces $C'(0)=0$ and thus $D(0)=a(0)j(0)=0$. This gives $j(0)=0$. The homogeneous jet with zero initial value vanishes by uniqueness, so the second component of the endpoint relation gives $\sigma=0$. In Lean, the needed uniqueness follows by multiplying $h^2+i^2+j^2$ by $e^{-(2+p+K)t}$ for an upper bound $K$ of $x$ and checking its derivative is nonpositive. The three shooting columns for initial acceleration, period and gain therefore have trivial kernel at neutrality. The implicit function theorem applies with the initial log trough as coordinate.

Now orient that coordinate by $h(0)<0$. At neutrality $W(0)=-a(0)h(0)>0$. Thus $L(0)>0$ by the sign conclusion and $J(0)>0$. This persists locally by continuity of the initial data, their variations and the normalized adjoint. Dividing (K3) proves $m_z=\theta(1-\rho)$ with $\theta>0$ for the chosen coordinate $z$. This is the sign needed in R5. The variation identities in R2–R4 are homogeneous in that direction and need only its orientation.

### V2. Returning to physical time

**AdjointFamily.lean** constructs the variation data of K3 from a smooth family on a fixed reference period $T_0$ with the adjoint equations above. For chart variable $z$, write $k(z)>0$ for the time scale so that the physical period is $k(z)T_0$. At physical time $t$ the reference time is $u=t/k(z)$. Subscripts $z$ in the next formula denote partial derivatives holding $u$ fixed. The physical variations at $(z,u)$ are
$$
h=X_z/X-u k'(z)v,\qquad i=v_z-u k'(z)a,\qquad j=a_z-u k'(z)g .
$$
The equations follow by commuting two partial derivatives of the smooth family, using the factor $k(z)$ in the reference-time equations. Advancing the reference time by $T_0$ gives the common endpoint shift $\sigma=-T_0 k'(z)$. The Lean construction uses these equations and derives the gain sign from them. Existence and smooth dependence of the underlying solutions and the positive Floquet data remain separate inputs.

## W. From transverse multipliers to one orbit

There is a connected set of initial conditions that meets every candidate cycle and misses both stable branches of the equilibrium. This gives a short replacement for the connected-complement argument in C7 and R5. It also specifies which multiplier must agree across the global, local and high-gain steps.

### W1. Coordinates and the set of initial conditions

Write $(x_0,y_0,z_0)$ for the concentrations in the project statement, $S=\kappa_3+\kappa_5$ and $t=S t_{\rm original}$. Before exchanging any filters put
$$
 X=\frac{\kappa_2\kappa_4}{\kappa_3 S}x_0,\qquad
 Y=\frac{\kappa_2}{S}y_0,\qquad
 Z=\frac{\kappa_2\kappa_5}{\kappa_3 S}z_0,\qquad
 b=\frac{\kappa_3}{S},\quad c=\frac{\kappa_5}{S}.
$$
Then $m=(\kappa_1-\kappa_4)/S>1$, $p=bc$, and the equations are exactly [Smith (1.2)](https://arxiv.org/pdf/1109.5204#page=2) with his $(k,k_3,k_5)=(m,b,c)$,
$$
 X'=X(m-Y),\qquad Y'=b(Z-Y),\qquad Z'=c(X-Z).
$$
In the scalar coordinates of **Reduction.lean** and **Basins.lean** the state is $(X,v,a)$, where $v=m-Y$ and $a=b(Y-Z)$. The first coordinate here is $X$. The lower-case $x$ of R1 is $pX$. We obtain
$$
 X'=vX,\qquad v'=a,\qquad a'=p(m-v-X)-a,
 \qquad X>0,\quad v<m,\quad a<b(m-v).
$$
The inverse is $Y=m-v$, $Z=m-v-a/b$. If $b>c$ we may first exchange the rates **on periodic solutions**. Indeed $\tilde Z=m-v-a/c$ satisfies $\tilde Z'=b(X-\tilde Z)$, so its periodic minimum is positive. This gives the other ordering with the same $X,v,a$. **Ordered.lean** proves the exchange and the reduction to $0<b\le1/2$. We apply Smith in the chosen ordering directly. We need no exchange of arbitrary forward initial data.

In this ordering take the open quadrant of the plane $v=0$ given by
$$
 \mathcal P=\{(X,0,a): X>m,\ a<bm\}
           =\{X>m,\ Y=m,\ Z>0\}.
$$
It lies in the positive domain. The origin's stable face $X=0$ and $E=(m,m,m)$ in concentration coordinates miss $\mathcal P$. By [Smith, Proposition 1.2](https://arxiv.org/pdf/1109.5204#page=3), the two other branches tending to $E$ have $Y<m$ and $Y>m$, respectively, at every finite time. Thus [Smith, Theorem 1.1(c)](https://arxiv.org/pdf/1109.5204#page=2) gives convergence from every point of $\mathcal P$ to a nonconstant periodic orbit. Such an orbit lies in the interior by his Theorem 1.4. Convergence means eventual membership in each open neighborhood of the orbit. No choice of asymptotic phase or uniform bound on the number of cycles is needed.

Conversely every cycle meets $\mathcal P$. Indeed
$$
 (a+v+p\log X)'=p(m-X).
$$
If $X\le m$ everywhere, the periodic primitive is nondecreasing and hence constant. This forces $X=m$, $v=a=0$, excluded by nonconstancy. At a global maximum of $X$ we therefore have $X>m$, $v=0$ and $a<bm$. The set $\mathcal P$ is used only to compare basins. No transversality of this whole plane is required.

### W2. Which multiplier is tested

Fix a nonconstant cycle with least period $T$ in R1 time. In $(\log X,v,a)$ the variational matrix is
$$
 J(t)=\begin{pmatrix}0&1&0\\0&0&1\\-pX&-p&-1\end{pmatrix}.
$$
The time-$T$ derivative fixes the nonzero velocity. In coordinates with the velocity as the last basis vector the upper left $2\times2$ block $B$ represents the action modulo this tangent. The change from $X$ to $\log X$ conjugates the period matrices because the coordinate differentials agree at the endpoints. Liouville's formula gives $\det B=e^{-T}$ by the trace of $J$. For smooth dependence, the variational equation and Liouville's formula see [Teschl, *Ordinary Differential Equations and Dynamical Systems*, §2.4 and (3.91)](https://faculty.sites.iastate.edu/shansen/files/inline-files/Teschl.pdf).

For two variations write $M_{ij}$ for their minors in rows $i,j$. Put $L=M_{12}$, $N=M_{13}+bM_{12}$, $P=M_{23}$. Differentiating gives
$$
 L'=N-bL,\qquad N'=P-cN,\qquad P'=pX L-P.
$$
The positive links form a directed cycle. Starting with any coordinate vector, the integrating-factor formulas preserve its positive component and give strict positivity successively to the other two at every positive time. Thus the matrix over one period is strictly positive. Its spectral radius $\rho$ is a simple positive eigenvalue by [Perron–Frobenius, LINMA2380, Theorems 7.3–7.4](https://oer.uclouvain.be/jspui/bitstream/20.500.12279/1004/7/LINMA2380%20-%20Matrix%20computations.pdf#page=130).

If $\xi,\eta$ are the two roots for $B$, the exterior square has eigenvalues $\xi,\eta,\xi\eta$ with multiplicities, as follows by triangularizing over $\mathbb C$. Since
$$
 \max(|\xi|,|\eta|)\ \ge\ e^{-T/2}> e^{-T}=\xi\eta,
$$
$\rho$ is itself a root for $B$. The other root is $e^{-T}/\rho>0$ and is strictly smaller by simplicity. In particular $\operatorname{tr} B<2\rho$. This argument permits a repeated unit multiplier for the full time-$T$ derivative at neutrality. It requires no diagonalization of that three-dimensional derivative.

These formulas identify the same $\rho$ in R, V and U. On the positive solution, $q=L'/L$ and $U=P/L$ obey (R1). Part V makes a constant invertible change of minor coordinates. Its positive adjoint can be obtained by propagating a positive left Perron vector backwards from $T$ with the transpose of the forward transition from $t$ to $T$, then extending by the reciprocal multiplier. In U the new time is $s=mt$, with $u=pX/m^3$, $v_{\rm fast}=bZ/m^2$ and $w=Y/m$. Multiplying $(L,N/m,P/m^2)$ by $e^{0.9hs}$ gives precisely U6, with multiplier $e^{0.9h(mT)}\rho$ over the fast period $mT$.

### W3. Formal scope of the basin argument

For fixed $b$ the intended relation $C(m,r)$ records a cycle of gain $m$ with larger transverse multiplier $r$ over its least period. Choosing the least period for this witness keeps it consistent with the pulse and shooting arguments even when the original path comes with a longer common period.

The two fields of **Basins.SpectralData** are hypotheses in Lean. The first is the convergence on $\mathcal P$ used in W1. The second supplies, for every actual cycle, a witness $C(m,r)$ together with a solution operator for all forward times from a neighborhood of the base point, its strict joint derivative at the return, tangent coordinates and the block identities and inequalities of W2. In ordinary analysis the positive domain is open and forward invariant. The bound $X(t)\le X(0)e^{mt}$ and the two linear filters rule out finite forward escape. Local smooth dependence along the finite traversal gives the joint derivative. A local backward extension at zero suffices for the two-sided derivative convention in Lean. The construction of these data from Smith's theorem, smooth flow theory and the positive system on minors remains outside the formal proof.

Given these inputs, **Spectrum.lean** diagonalizes the transverse block. **SectionFlow.lean** solves for a return time near $T$ by the implicit function theorem. The time correction has zero transverse projection. For $r<1$, **ReturnMap.lean** proves geometric decay of the section coordinates. The times between the chosen returns lie in $[T/2,2T]$. Finite-time dependence then gives convergence at **all** sufficiently late times, including between returns.

Finally **Basins.lean** proves that every cycle is represented on $\mathcal P$, each attracting basin cuts out an open subset there, and intersecting basins force equality of the orbits up to a time translation. These sets cover the connected quadrant by W1. Separating one basin from the union of all distinct ones rules out a second orbit. Thus **Basins.failure** turns a failure of the project's reduced existence-and-uniqueness statement into a witness $C(m,r)$ with $r\ge1$. Section X describes the remaining requirements for this same cycle relation.

## X. What remains to prove in Lean

The checked implication **RoundNine.project** uses the exact type of the five-rate statement. Its hypothesis **build** must produce **Inputs** for each $m_0>1$ and $0<b\le1/2$. The relation **cycles** specifies an actual positive scalar cycle, a least period and a nonnegative Floquet solution with strictly positive first component. All three constructions below have to work for that same relation.

* **Basins.SpectralData** needs Smith convergence on the quadrant in W1 and local flow derivatives identified with the transverse spectrum in W2. The proof derives the return time, local attraction for a strictly contracting transverse block and the connected-basin argument.
* **Shooting.Model** needs existence of forward solutions through the section and a continuous multiplier on the compact box, with its least-period interpretation, phase invariance and power law for repeated returns. The proof derives bounds, separation, a uniform period bound, exclusion of a zero-time return, and compactness of the failing gains. The witness $X(s)\le1$ distinguishes a return from the equilibrium since the initial crest is at least $m_0>1$.
* **RoundNine.Local** needs the smooth shooting residual and multiplier, their link to cycles, the identification of vectors in the shooting kernel with variational data, and smooth physical and adjoint families along the shooting zeros. The proof derives the kernel test, continuation, orientation, the turning-point and variation identities, and the strict negative derivative of the neutral multiplier.

**Adversarial checks.** The equal-rate case can make a formula with denominator $a-h$ singular. The response proof takes the integral form, including $a=h$. The truncated response in U3b is valid even if its cutoff time exceeds a period. A limit of shooting data could give zero elapsed time or the equilibrium, but the sample condition $X(s)\le 1$ excludes both. Returns after several traversals preserve the sign test by the positive power law. At neutrality the full three-dimensional period matrix can have a repeated unit eigenvalue. V uses the shooting kernel directly, and W diagonalizes only the two-dimensional transverse block.

**Local checks.** The combined file clears the project's static checks. The Lean compiler reports only propext, Classical.choice and Quot.sound for **RoundNine.high**, **RoundNine.strict** and **RoundNine.project**. In particular the reduction does not use the statement placeholder. **RoundNine.high** proves $\rho<1$ for the explicit cycle predicate at $m\ge11(1-b)$ without any of the three inputs above. **RoundNine.strict** handles every gain given the shooting and continuation inputs. **RoundNine.project** adds the global one. The exact project guard rejects the conditional theorem because its type has the extra **build** hypothesis. Until the data are constructed this is a proposed mathematical solution with a partial formalization.
