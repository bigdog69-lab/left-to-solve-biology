# Excluding the minimum value of M

Under the hypotheses and notation of [the spacing argument](spacing.md), we show that $M\ge4$. We use the [projection theorem](../../geometry/projection.md) and its [slack](../../geometry/front-slack.md), with no normalization assumption.

Two features of slack will be useful. A burn on an advancing row outside the union of all preceding forward outputs contributes one to the slack increment, just as a newly exposed guard outside those outputs does. This follows by counting the extra site in the sum of new guards and the new union, in the one-step proof. Also, a direction that restarts while both its neighbors stall necessarily incurs at least one such unit. To see this for $A$, its previous row was empty, the outputs of $B,F$ cannot burn because they stall, and $D$ is opposite. A step from a parent maximizing $C$ that raises both $C$ and $A$ would force $B$ to rise. Indeed the parent maximizes $A$ too, and at a site of parity $p$ the identity is $B=A+C+\sigma p$. The common step is from parity one when $\sigma=1$ and zero otherwise. Thus the parent maximizes $B$ and the common step raises it. The same applies to $E$ with $F$ in place of $B$.

## Setup

Suppose $M=3$. Thus $H_s=4s+1$, $c=s$ and $f=s-2$. All turns from 2 through $s$ have exactly four advances, since turn one had at least five and there were at least four thereafter. As in the spacing argument, the bits of $a,c,d,e,f$ equal $r$, whereas $P(b)=1-r$. Consequently $B,F$ both stall at $s$, while the other four advance. The two stalls of $F$ through $s$ occur at $s-1,s$ by parity. In particular $s\ge2$.

Put $\kappa=b+d-s$ and $\epsilon=\mathbf1_{\sigma=-1}$. The final consecutive inequality with slack gives
$$
\kappa+(B_t-b)+K+2R(t)\le2.
$$
Here $K\ge\epsilon-1$ and the minimum forces $B$ to advance at $t-1>s$, as shown in the chronology argument. Therefore
$$
\kappa\le 2-\epsilon-2R(t). \tag{1}
$$
Also $P(\kappa)=1-r$, $a+c+e=2s+3-\kappa$ and $b+d+f=2s+\kappa-2$.

If $s=2$, the direction $F$ that stalled on turn one must have positive sign, so $B$ is positive too. It advanced on turn one and cannot stall on turn two. Its two forward sites cannot both be guarded, since one guard was spent on turn one. Thus $s\ge3$.

At $s-1$ the stalls are $F$ and one other direction. If the other direction is $B$, then $B$ also stalled at $s-2$ by parity. This situation is impossible when $s=3$, since then $B$ stalled on turn one and $F$ would be another positive direction stalling on turn two after advancing on turn one. For $s\ge4$ in this situation, precisely one of $A,D,E$ stalls at $s-2$, since $C,F$ advance.

We have proved that some $J\in\{A,D,E\}$ stalls at $s-h$, where $h=1$ or $2$, and advances thereafter through $s$. For $h=2$, both $B,F$ stall at $s-1$. Write $r_h=P(s-h)$, also the parity of $J_{s-h}$.

## Three stopping choices

**If $J=A$**, stop $A$ at $s-h$, $B,F$ at $s$ and $C,D,E$ at $s-1$. The active run has two corners, with a mismatch only at $F$. We obtain
$$
2s\ge a+c+e-h-2+2+\sigma r_h,\qquad
\kappa\ge 3-h+\sigma r_h.
$$
In detail $B_{s-1}=b$ and $F_{s-1}=f$, and the active terms have linear part $C_{s-1}+E_{s-1}-b-f$. The constants including the mismatch total $2+\sigma$ before the stalled parities add $\sigma(r_h-1)$. But $A$ restarted at $s-h+1$ with both $B,F$ stalled, so $R(t)\ge1$. The lower bound is at least $1-\epsilon$, contradicting (1).

**If $J=E$**, stop $E$ at $s-h$ and the other five at $s$. The active directions $A,C,D$ give one corner and two mismatches at $B$. The linear part is $2a+c+d-b-h$, and the constant including parities is $1+\sigma r_h$. With $X=a+d-s$ this gives
$$
\kappa\ge 2X-h+1+\sigma r_h .
$$
Both $A,D$ advance at $s-1,s$, so opposite widths at $s-2$ give $X\ge2$. Thus $\kappa\ge3-\epsilon$, again impossible.

**If $J=D$**, stop $D$ at $s-h$ and the others at $s$. The three active directions $A,C,E$ give two mismatches at $B$. The linear part is $2(a+c+e)-(b+d+f)-h$ and the constant including parities is $-1+\sigma(2-r_h)$. Hence
$$
3\kappa\ge7-h+\sigma(2-r_h).
$$
For $h=1$ this is at least seven for positive $\sigma$ and at least four for negative $\sigma$, contradicting (1). For $h=2$ and positive $\sigma$ the only possible value is $\kappa=2$ with $r=1$. For negative $\sigma$ it is $\kappa=1$ with $r=0$. Both have $R(t)=0$.

## The tight D case

In either surviving case $h=2$, $\kappa=2-\epsilon$ and $r=1-\epsilon$. Both $A,D$ advance at $s-1,s$, so $X\ge2$ by opposite widths at $s-2$. Also $X\le3$ by $b+e\ge s$, and $P(X)=r$. Hence $X=2+r$ and $e-d=-2r$. Since $B$ stalled at $s-2,s-1,s$ and $D$ stalled at $s-2$ before advancing twice, we have $b\le s-3$ and $d\le s-2$ (the parity at $s-2$ forces a loss of at least two). Thus $s\ge5+\kappa=6+r$.

At a site realizing $C=s$ at turn $s$, the identity $C=B+D-\sigma r$ and the bound $B\le b-1$ on this parity give
$$
C\le b-1+d-\sigma r=s.
$$
Equality forces $D=d$. Taking the burning parent shows there is a common $C,D$ maximizer at $s-1$, because both maxima advanced at $s$.

We claim there is no common $D,E$ maximizer at $s-1$. Indeed $D$ restarted then. With zero slack its new row must come from previous forward outputs. The $B,D$ rows were empty at $s-2$, $F$ stalls at $s-1$, and $A$ is opposite. Thus the only possible sources are $C,E$, giving precisely the two possible endpoints of the $D$ capacity interval. Its length in sites is
$$
\frac{2+(s-1)+(e-1)-(d-1)+\sigma(1-r)}{2}
=\frac{s-r}{2}\ge3.
$$
Both adjacent directions are active, so the prescribed $C,D$ and $D,E$ corners are the opposite endpoints. The first is present. If the second were present as well, the $D$ row would be disconnected on a splitting step (positive $D$ at odd parity or negative $D$ at even parity), contradicting zero slack at $s$.

Finally $D,E$ advance together from $s-1$ through $t$, so a common maximizer at $t$ would trace back through common maximizing parents to one at $s-1$. There is none. Consequently the union of the actual $D,E,F$ rows at $t$ misses the $D,E$ corner in the union of their three full capacity intervals. This saves at least one further site beyond the two corner savings, adding two to the final doubled bound. It contradicts (1) with $\kappa=2-\epsilon$.

This excludes $M=3$, proving $M\ge4$.
