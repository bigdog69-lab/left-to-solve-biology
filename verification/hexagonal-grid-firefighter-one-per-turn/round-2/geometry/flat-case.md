# A stationary middle height forces positive slack

This is a further exclusion for the remaining consecutive case. It uses the [chronology](chronology.md), [advancing-set widths](widths.md) and the slack estimate with advancing sites in the [row argument](lagged-rows.md). It applies to every play, without any deadline normalization.

Suppose the first turn $t$ with fewer than four advancing directions has $A,B,C$ stalled and $D,E,F$ advancing. Reflect if necessary so that $F$ was the last of $D,E,F$ to stall, at time $s$. Then

$$
\boxed{B_t\text{ at its minimum first-turn height}\quad\Longrightarrow\quad R(t)\ge1.}
$$

The minimum is one for $B=D_Y$ and zero for $B=E_Y$. The conclusion allows earlier stalls of both outer directions. It leaves histories with positive slack or a higher middle front open.

## Setup

Assume the minimum and $R(t)=0$, so the slack vanishes throughout. In the original heights the chronology bound gives
$$
M=A_s+B_s+D_s+E_s-2s\ge3.
$$
Put $z=z_A$, the first stall of $A$ after $s$. There is a stall $k$ of $C$ in $[s+1,z)$, and the first advancing-set width bound gives
$$
2|U_A(k)|\ge M+v-1\ge3.
$$
The chronology bound (1) with all stops at $t$ gives at least three stalls of $A$ after $s$, so $t\ge z+2$.

For the path argument take coordinates with
$$
A=2X-p,\quad B=p-2Y,\quad C=2Z-p,\qquad D=-A,\quad E=-B,\quad F=-C.
$$
In the opposite orientation use $(-X,1-Y,-Z)$ with parity $1-p$ as in the row argument. This subtracts one from the first three heights and adds one to the last three. We use these adjusted heights below in that orientation. Advancing sets, stalls, forward outputs and slack increments are unchanged. The starting point is $(0,0,0)$ or $(0,1,0)$ respectively.

Write $b$ for the constant value of $B$ from turn one on. In the first orientation $b=1$, since at least two of the three first neighbors burn, and in the second $b=-1$ after adjustment. In the second orientation the original first guard had to be $+e_Y$ to keep the original $B$ at zero.

## One starting site

Since $F$ advances at $s+1$, it also stalled at $s-1$ by parity. In the original labeling $F_1=1$ in either case, so $s\ge3$. Both $B,F$ stalled at $s-1$ and $s$. Hence $A,C$ advanced on those two turns by the definition of $t$.

Let $l$ be the beginning of the uninterrupted run of $A$ through $z-1$. At $l$ the row consists of one site where both $A,F$ reach new maxima. For $l=1$ this is $+e_X$ in the original positive orientation and the original $+e_Z$ in the opposite orientation. For $l>1$ every site of $U_A(l)$ comes from a forward output at $l-1$ by zero slack. The source cannot be $A$ since it stalled, or $D$ since it is opposite. If the source is $B$ or $F$, that direction advances and shares the site. If it is $C$ or $E$, respectively $B=A+C+p$ or $F=A+E+p$ also advances and shares the site. Indeed both summands reached new maxima while the parity correction changes by at most one, and all newly burned sites have the same parity. Since $B$ never advances after turn one, only the $F$ corner is possible. These two maxima determine the site. In particular $l\le s-2$.

Let $y$ be its $Y$ coordinate. Since $F=A+2Y$ and $F$ missed at least two turns of the uninterrupted $A$ run, every site of $U_A(k)$ has
$$
Y\le(F_k-A_k)/2\le (F_l-A_l)/2-1=y-1.
$$

## A second decrease is impossible

On an advancing $A$ path, $Y$ stays fixed or decreases by one. Decreases are possible only on splitting steps from parity one. Thus through the first two steps after $l$, the minimum $Y$ of the row can decrease at most once. Every site of a later advancing row in the same run descends from the preceding row.

Suppose the minimum first drops below $y-1$ at turn $r+1$ of this run. Then $r$ is a splitting turn with $l+2\le r\le z-2$. Put $m=(A_r+1)/2$, so $m\ge2$ since $A_l\ge0$ and $A_r$ is odd. This is the first arrival at $X=m$. The minimum $Y$ on that row is $w=y-1$, attained at a site $u$ whose child $u-e_Y$ burns at $r+1$.

From $u$ follow $-e_Y,+e_Z$ and then repeat $-e_Y,+e_X$. Stop upon first reaching either $B=b+1$ or $A=A_{z-1}+1$. The first pair preserves $A$ in total, and each further step raises $A$ by one, so the stop is by $z+2$. The first step burns under the supposed decrease. From the second step on every site is one $Y$ unit below any possible first threat at the same $A$ height. More precisely, for $X=m+h$ with $h\ge0$ the path has
$$
Y=w-h-1\quad(p=1),\qquad Y=w-h-2\quad(p=0).
$$
An uninterrupted forward $A$ path from the row at $r$ to these levels can lower $Y$ at most $h$ or $h+1$ times respectively. At the initial height itself the delayed site with $Y=w-1$ cannot even be threatened at $r$. Every threat at height $A_r$ on that turn comes from $U_A(r-1)$ by a nonsplitting step preserving $Y$, and all those parents have $Y\ge w$ by the choice of the first drop. Thus the potential first exposure two turns before the scheduled path time is excluded at every level, including the final $A$ output from $z-1$. All earlier times are excluded by height, and the intervening turn has the wrong parity.

The first guard, if any, is therefore due at its scheduled time. If the path meets no guard, its endpoint must breach $A$ at $z+2$ since $B$ cannot breach $b$. It is an advancing site because $A$ stalled at $z$ and must also stall at $z+1$ by parity.

Either outcome costs a unit of slack. Indeed $B$ was inactive, $C=B-2X\le b+1-2m\le-2$, and $D<0$. Both $C,D$ were already at least $-1$ initially. Also $E,F$ stay below their values at $u$ after the first pair, by the path directions. Finally the path lags the advancing $A$ levels by two until the stall and there are no $A$ outputs from $z,z+1$. Thus the selected guard or advancing site lies outside all previous forward outputs. This contradicts zero slack and rules out a drop below $y-1$.

Consequently every site of $U_A(k)$ has $Y\ge y-1$. Together with the upper bound, the entire row has the single value $Y=y-1$. Fixed $A,Y$ and parity determine at most one site, contradicting $2|U_A(k)|\ge3$.
