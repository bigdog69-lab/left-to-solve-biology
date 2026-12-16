# Global attraction for the Ross–Macdonald system with waning immunity

Write $x,u,r,w,z$ for the ratios of the five coordinates $(S_h,I_h,R_h,S_v,I_v)$ to their respective endemic values. Write $m=\mu_h$, $n=\mu_v$, $a=m+\delta+r_1$, $b=m+r_2$, $J=I_h^*/S_h^*$, $h=\beta_h I_h^*$ and $g=r_2R_h^*/S_h^*=r_1r_2J/b$. We have $0<g<aJ$. Using the equilibrium identities gives

$$
\begin{aligned}
x'&=m(1-x)+aJ(1-xz)+g(r-1),&
u'&=a(xz-u),& r'&=b(u-r),\\
w'&=n(1-w)+h(1-wu),&
z'&=n(wu-z).
\end{aligned}
$$

## Choosing the weighted host population

Choose $\eta\in[0,\delta]$ solving
$$
(\delta-\eta)[b+(r_1+\eta)J]=\eta r_2J .
$$
The left side minus the right side is nonnegative at $0$ and nonpositive at $\delta$, so such a choice exists. Put
$$
D=\delta-\eta,\quad P=(r_1+\eta)J/b,\quad B=1+J+P,\quad
v=\frac{x+Ju+Pr}{B}.
$$

This choice gives $bP=J(a-m-D)$ and $(b-m-D)P=g+D$. In particular
$$
v'=(m+D)(1-v)+D\,\frac{x-r}{B}.
$$
This identity is valid throughout the open orthant. No total population needs to start at equilibrium.

## A strict Lyapunov function

Let $\phi(y)=y-1-\log y$ and
$$
L=\phi(x)+J\phi(u)+\frac{aJ}{h}\phi(w)+\frac{aJ}{n}\phi(z)
+g\left[\frac{J}{Bb}\phi(r)+H(v)\right],\qquad
H(v)=
\begin{cases}
\phi(v)/D & D>0,\\
[\phi(v)+(2+1/P)|v-1|]/m & D=0.
\end{cases}
$$
Along each positive trajectory,
$$
\frac{d}{dt}H(v)\leq -\frac{(v-1)^2}{v} +\frac{(v-1)(x-r)}{vB}.
$$
For positive $D$ the difference between the right and left sides is $m(v-1)^2/(Dv)$. For $D=0$, the equality $v'=m(1-v)$ gives $(|v-1|)'=-m|v-1|$ even at $v=1$, and $x<Bv$, $Pr<Bv$ give the bound.

Write $A=xz/u$, $F=1/w$, $G=wu/z$, so $AFG=x$. Differentiating the first four terms of $L$ and negating gives
$$
m\frac{(x-1)^2}{x}+\frac{aJn}{h}\frac{(w-1)^2}{w}
+(aJ-g)(1/x+A+F+G-4)+g(r/x-r+A+F+G-3).
$$

Set $X=x/v$ and $t=r/v$. Then $0<X<B$ and $J(u-r)=v(B-X-(B-1)t)$. Incorporating the derivative of the bracket in $L$, the coefficient of $g$ in the final summand is bounded below by
$$
\frac{t}{X}-t + A+F+G+\frac1v-4 + \frac{(1-t)(B-X-(B-1)t)}{Bt}.
$$
Completing the squares gives exactly
$$
\frac{(\sqrt X-1)^2}{B}
+\frac{(B-X)(\sqrt X-t)^2}{BtX}
+ A+F+G+\frac1v+\frac2{\sqrt X}-6.
$$
The final six positive terms have product $AFG/(vX)=1$, so their sum is at least six. Similarly $1/x+A+F+G\geq4$. Consequently
$$
-L'\ \geq\
m\frac{(x-1)^2}{x}+\frac{aJn}{h}\frac{(w-1)^2}{w}
+(aJ-g)(1/x+A+F+G-4)
+g\left[\frac{(\sqrt X-1)^2}{B}
+\frac{(B-X)(\sqrt X-t)^2}{BtX}\right].
$$
The right side vanishes only at equilibrium. Indeed $x=w=1$, the squares give $X=t=1$, and then $v=r=u=1$. Equality in the four-term arithmetic–geometric mean inequality gives $z=1$.

## Stability and attraction

Each coordinate has a strictly positive coefficient on its individual entropy, and $\phi$ tends to infinity at both ends of $(0,\infty)$. Thus each sublevel of $L$ is compact in the positive orthant. Since $L$ is positive away from the equilibrium and nonincreasing, sufficiently small sublevels give Lyapunov stability. If a positive trajectory had a positive limiting energy, it would remain in a compact set excluding equilibrium, on which the displayed lower bound has strictly positive minimum. This would force the energy eventually below zero. Hence $L$ tends to zero, and compactness gives convergence to equilibrium.
