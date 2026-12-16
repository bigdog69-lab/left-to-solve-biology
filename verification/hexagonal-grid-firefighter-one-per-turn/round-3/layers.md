# Bounding the C row by slack and middle advances

Here is an argument using the projection and slack identities, without deadline normalization. The terminal horizon may be the first return of the total height to four times the clock, or one turn earlier in the terminal parity case.

## Coordinates and assumptions

Use the [adjusted coordinates](../round-2/geometry/lagged-rows.md). When the original signs of $A,C,E$ are negative, the switch is $(X,Y,Z)\mapsto(-X,1-Y,-Z)$ with parity reversed. In this file the letters for heights always refer to the adjusted values. Thus

$$
 A=2X-p,\quad B=p-2Y,\quad C=2Z-p,\quad D=-A,\quad E=-B,\quad F=-C,\quad p=X+Y+Z\in\{0,1\}.
$$

Write $p_u$ for the parity of new sites at turn $u$. It alternates, possibly beginning at one on turn zero. In the orientation with $p_0=1$ the adjusted heights $A,B,C$ are one lower than the original heights and $D,E,F$ one higher. Changes of height and slack are unaffected.

Assume $s$ is the last earlier stall of $F$, and $D,E,F$ advance on every turn from $s+1$ through the horizon $T$. Write $a,b,c,d,e,f$ for the adjusted heights at $s$. Suppose $A$ advances from $s+1$ through $i-1$, then stalls at $i$. Suppose $B$ stalls at $z_B$ with $s<z_B\le k<i$, and $C$ stalls at $k$ then advances from $l=k+1$ through $i$. Assume $i<T$, $B,C$ both stall at $T$, and $i-k\ge2$. Put $B^*=B_{z_B}$,

$$
 y_D=(D_l-C_l)/2=(d-c+n_C(k))/2,\qquad
 n_C(v)=\#\{s<u\le v:C\text{ stalls at }u\}.
$$

The value $y_D$ is integral and unchanged along the $C$ run. The full $C,D$ corner $Q_u$ at $u\in[l,i]$ is the unique point with $Y=y_D$ on the $C$ row of height $C_u$. Set $V_u=|U_C(u)\setminus\{Q_u\}|$. Write $N$ for the number of turns $u\in(l,i)$ with $p_u=1$, the splitting turns strictly after the restart. Put $\chi=p_l$.

Suppose

$$
 n_C(T)-n_C(k)\ge 2N+1.
$$

Then

$$
 \boxed{V_i\le R(T)-R(k)+\lfloor B_T/2\rfloor-\lfloor B^*/2\rfloor+\chi.}
 \tag{1}
$$

## The set where guards will be counted

If $i=l+1$ and $p_l=0$, the only step from $l$ to $i$ is nonsplitting, hence $V_i\le V_l$. The initial-site argument at the end then directly proves (1), taking $r=l+1$. Otherwise let $r$ be the first turn in $[l,i)$ with $p_r=1$. Fix the set

$$
 P=\{Y<y_D,\quad X\le\lceil A_i/2\rceil,\quad Z\ge m_r\},\qquad m_r=(C_r+1)/2.
$$

For $r\le u\le i$, all sites of $U_C(u)$ except possibly $Q_u$ are in $P$. Indeed $X\le\lceil A_i/2\rceil$ from the height bound, $Z$ never decreases along the run, and $2Y=D-C\le D_u-C_u$. Every $C$ forward step preserves $P$. Every active $B$ site from $r$ onward has $2Y=p_u-B_u\le-b<2y_D$ by $2y_D=d-c+n_C(k)\ge1-b$.

No output of $A,D,E,F$ from turns $r$ through $T-1$ lies in $P$. For $D$, at an output due at $v$ one has $C\le C_r+v-r$, so $D=C+2Y<D_r+v-r=D_v$ in $P$. For $E$, a site attaining $D_r$ has $Y\ge y_D$, giving $E_r\ge2y_D-1$ while $E\le2y_D-2$ in $P$. For $F$ use $C\ge C_r$. For $A$, from turn $i$ on any forward output has $A\ge A_i+2$ since $A$ stalls at $i$. At turn $r$ no site attains both $A_r,C_r$, since both rose and a positive step cannot raise both. Hence $B_r\le A_r+C_r-1$, using $B=A+C+p$ and parity. For old sites both maxima are at least one lower, and for new sites of parity one at least one height is two lower. An $A$ output due at $v\in[r+1,i]$ would have $B=A+2Z\ge A_r+v-r+C_r+1$, exceeding any exposed site's possible $B$.

## A counting budget for guards in P

Track the union of the $B,C$ advancing rows restricted to $P$, starting at $r$. Its initial size is $V_r$ because any $B$ site in $P$ then necessarily reaches $C_r$. Its terminal size is zero. Every output of one of these two directions in $P$ becomes a newly exposed guard or a new advancing site there. All additional such guards and advancing sites are paid for by slack because the other four directions have no outputs in $P$.

For $J=B,C$ let

$$
 g_J(u)=|W_J(u)\cap P|-|U_J(u)\cap P|.
$$

If both inputs share a retained site then they also share its retained common forward output, a step $+e_Z$ at parity zero or $-e_Y$ at parity one. There is at most one common site, so passing to a union cannot increase the growth beyond $g_B(u)+g_C(u)$. On a nonsplitting step the increment of a retained row is zero. Indeed any active $C$ site from $r$ on already satisfies $Z\ge m_r$ and the only step is $+e_Z$. Any active $B$ site already has $Y<y_D$ and the only step is $-e_Y$. On a splitting step it is at most the number of consecutive intervals on the full input row. For $C$, use coordinate $X$, with lower retained endpoint moving down one and upper endpoint fixed, and forward shifts $0,-1$. For $B$ use $X$, with fixed upper endpoint from the $X$ cut, the upper endpoint from the $Z$ cut increasing one and no lower endpoint, and shifts $0,+1$. In each case every full input interval contributes at most one beyond its retained size.

Let $G_P$ count all guards in $P$ due from $r+1$ through $T$. New exposures outside the entire forward union and new advancing sites there give disjoint contributions to $R(u+1)-R(u)$, in addition to excess intervals. This is the [slack estimate](../geometry/front-slack.md) with the extra advancing sites retained. In detail each member of the forward union accounts for one new guard or one site of the next advancing union. Every member of these two disjoint classes outside the forward union is additional.

Let $e_J(u)$ be the number of intervals beyond one at an active split, zero otherwise. These costs and the extra guards and advances above are distinct units in the slack estimate. Summing the increments of the restricted union plus the new guards, and using $g_B(u)\le\mathbf{1}_{B\text{ active and splitting}}+e_B(u)$, gives
$$
G_P\le V_r+\sum_{u=r}^{T-1}(g_C(u)-e_C(u))+
\lfloor B_T/2\rfloor-\lfloor B_{r-1}/2\rfloor+R(T)-R(r).
$$
The floor difference counts exactly the active $B$ splits, including when some adjusted heights are negative.

At a $C$ split in $[r,i)$ let $x_u$ be the largest $X$ on its row. Both children of each parent have $X\le\lceil A_i/2\rceil$, and excluding the corner discards exactly one output if and only if it discards one input. To see this, the $-e_Y$ step from the corner enters the retained part, whereas its $-e_X$ step stays at the corner. All outputs from retained sites remain inside. Thus $g_C(u)=1+e_C(u)$ on these steps. The number of actual retained $C$ output guards from turns $r$ through $i-1$ equals

$$
 V_r+\sum_{u=r}^{i-1}g_C(u)-V_i
$$

because all $C$ inputs at the next turn descend from the previous row. Call this set of guards $G_0$.

## Later layers with a common deadline

For $h=C_i,\ldots,C_T+1$ let $S_h$ consist of all burns in $P$ at height $C=h$ by time

$$
 T-(C_T+1-h).
$$

Thus $S_{C_T+1}$ is empty. Each ordinary first row $U_C(u)\cap P$ at height $h\le C_T$ belongs to $S_h$ since $C$ stalls at $T$. For each such $h\ge C_i$ let $u(h)$ be its first arrival. Take as $G_1$ the union, over these heights, of the guards on the $C$ forward images of $S_h$ and the guards on $W_C(u(h))\cap P$. Guards at different heights are distinct. They are all due by $T$ and after $i$. At each step with $S_h$ nonempty the forward image has size at least $|S_h|+\mathbf1_{h\text{ odd}}$ and all its unguarded sites are in $S_{h+1}$. If $S_h$ is empty, the retained ordinary input is also empty and the retained ordinary output has size $g_C(u(h))$. In either case the number of guards included at height $h+1$ is at least

$$
 |S_h|-|S_{h+1}|+g_C(u(h))-e_C(u(h)).
$$

Therefore $|G_1|\ge |S_{C_i}|+\sum_{u=i}^{T-1}(g_C(u)-e_C(u))$.

Let $G_2$ be any further set of guards in $P$ due from $r+1$ through $T$, disjoint from $G_0,G_1$. The counting budget, subtracting the last two estimates and canceling growth costs, now gives

$$
 |G_2|+|S_{C_i}|-V_i
 \le R(T)-R(r)+\lfloor B_T/2\rfloor-\lfloor B_{r-1}/2\rfloor
       -\sum_{u=r}^{i-1} e_C(u). \tag{2}
$$

Here the $B$ floor difference counts exactly its active splitting steps from $r$ through $T-1$.

## Delayed paths to supply the left side

Call a split $u\in(l,i)$ useful if the $-e_Y$ child at $X=x_u$ burns, and no guard was exposed on turn $u$ at $Z=m_u=(C_u+1)/2$, $X>x_u$. Let $L$ count useful splits. We omit the possible split at $u=l$. On this restart row, a guard beyond the endpoint may have been exposed earlier in a previous failed crossing, even before $l$. Then

$$
 V_i\le V_l+\chi+L+\sum_{u=r}^{i-1}e_C(u). \tag{3}
$$

Indeed at a split the potential gain is $1+e_C(u)$ and a guarded $-e_Y$ endpoint loses one. If a split is excluded by an already exposed guard at $u>l$, this guard was one of the previous nonsplitting $C$ outputs and already caused a loss of one in the retained row. Its $Y$ is below $y_D$ and its $X$ is within the cutoff since $u<i$. In the case $r=l+1$ the initial nonsplitting loss is measured by $V_l-V_r$. The possible splitting step at the restart is covered by $\chi$.

Keep all $L$ useful splits, and assign indices $j=1,2,\ldots$ in decreasing order of turn $u$. From the endpoint $(X,Z)=(x_u,m_u)$ take $j$ pairs $-e_Y,+e_X$ and then repeat $-e_Y,+e_Z$ until reaching height $C_i$. The route is scheduled to finish at $i+2j$, no later than the deadline $i+n_C(T)-n_C(k)-1$ for $S_{C_i}$ by the hypothesis. Even if a horizontal step touches height $C_i$, finish the prescribed pairs before proceeding to the endpoint. From the first step onward it is in $P$. In detail $X$ never exceeds $x_u+j$, and $x_u\le\lceil A_u/2\rceil-1$ since $A,C$ both rose and cannot share a maximum at parity one. With $j\le\lceil(i-u)/2\rceil$ and $A_i=A_u+i-u-1$, this gives $x_u+j\le\lceil A_i/2\rceil$.

The paths are disjoint. In the $(X,Z)$ coordinates they move first at fixed $Z$ and then at fixed $X$. Earlier $u$ has smaller $m_u$ and strictly larger $x_u+j$, since $x_u$ is nonincreasing along the run. No path hits any member of $G_0$. The first step burns, and all later steps have $X>x_u$. At the initial height no such prior threat occurred by usefulness, and all subsequent ordinary $C$ outputs up to $i$ have $X\le x_u$. In particular $u>l$ implies $C_{u-2}=C_u-2$. A guard at height $C_u$ cannot have been due before $u$, even if it was placed in advance. The height bound and the possible first threats just described also exclude earlier guards at every higher visited level. All path sites have $C\le C_i$, so none hits $G_1$. If a path hits a first guard it is due by $T$ and after $r$, and may be included in $G_2$. Otherwise its endpoint is an extra member of $S_{C_i}$ outside the initial $V_i$ sites. This proves $|G_2|+|S_{C_i}|-V_i\ge L$.

## Initial sites

All $V_l$ sites at the restart incur distinct advancing-site units of $R(l)-R(k)$ except at most one. In fact $C$ was stalled and $F$ is opposite. An output of $D$ attaining the new $C_l$ is the excluded corner. A common advancing step of $E,C$ uses $-e_X$ from parity one. Its parent attains $D_k=C_k+E_k+1$ by $D=C+E+p$, so this step also raises $D$ to that corner. An output of $B$ fixes $B=B_k+1$, leaving at most one possible site. An output of $A$ also raising $C$ uses $-e_Y$ from parity one, and attains $B_k+1$ since the parent attains both $A_k,C_k$ and $B=A+C+p$. Thus there is only one exceptional position in all. At parity one an exception needs $B$ active at $k$, so $B_{r-1}=B_k$ is even and exceeds $B^*$. At parity zero the exception is a burn and implies $B_{r-1}=B_l$ is even and exceeds $B^*$. In either case the floor difference between $B_{r-1}$ and $B^*$ pays for the exception.

Combining (2), (3) and this initial estimate, with $R(r)\ge R(l)$, proves (1).
