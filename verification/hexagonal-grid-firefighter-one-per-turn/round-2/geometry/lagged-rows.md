# A delayed charge along rows after a front restarts

This is a necessary condition in the one-firefighter game on the honeycomb. It refines the [projection argument](../../geometry/projection.md) and its [slack estimate](../../geometry/front-slack.md) in histories normalized by the deadline exchanges of thatoneguy006 and [TheBeems](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). It allows arbitrary subsequent motion of the delayed front. The result alone does not exclude all restarts. It is a pencil-and-paper argument for review.

## Statement

Use coordinates $(X,Y,Z)$ summing to $p\in\{0,1\}$. The origin is initially $(0,0,0)$. Abbreviate the heights in cyclic order by

$$
A=2X-p,\quad B=p-2Y,\quad C=2Z-p,\quad D=-A,\quad E=-B,\quad F=-C.
$$

A subscript denotes the maximum attained by the whole burn through that turn. In particular $B=C+2X$ at each vertex, and $A=B+F-p$. A direction advances on a turn precisely when its maximum rises. Write $U_J(u)$ for the new row at a strictly increased maximum of $J$ on turn $u$, empty on stalled turns, and $W_J(u)$ for all forward neighbors of that row, before charging guards at turn $u+1$.

Use the nondecreasing slack $R$ of the projection argument. We will spend only the following units of $R(u+1)-R(u)$.

1. One for each newly exposed guard **or advancing vertex** outside the union of the six $W_J(u)$. Here an advancing vertex is in the union of the $U_J(u+1)$.
2. On a splitting step from an active row, one for each interval beyond the first on that row of fixed height and parity, added over all such directions.

For item 1 the inclusion of advancing vertices follows immediately from the proof of the slack estimate. Each member of the output union burns on an advancing row or exposes a new guard, so when bounding $G_{u+1}-G_u+|\bigcup U_J(u+1)|$ one may add the members of both classes outside the output union. The estimate counts each site once regardless of how many rows use it.

For an integer $m\ge 2$ let $s_m$ be the first time any site with $X=m$ burns, when such a time exists. Its first sites have $p=1$ and height $A=2m-1$. Define

$$
q_m=\max\{B(v):X(v)=m,\ v\text{ burns at }s_m\}.
$$

Fix a turn $s\ge2$ at which $B$ stalls and a horizon $t>s$. Put $b=B_t$. Count rows $m\ge2$ satisfying all of the following conditions.

* $s_m\ge s+1$ and $s_m+2\le t$. Direction $A$ advances on all five turns from $s_m-2$ through $s_m+2$, inclusive.
* $q_{m+1}=q_m+2$.
* $b<2m+C_s$ and $s_m+b-q_m+1\le t$.

Let $N$ be the count. Then

$$
\boxed{N\le R(t)-R(s-1)+B_t-B_s.}
$$

When $B$ remains stationary the last term vanishes. In particular, consecutive rises of the $q_m$ by two produce guards with a common upper bound on their deadline, since $s_m-q_m$ stays fixed during that run.

The same test applies to the opposite choice of signs. To take the original $D_X,E_Y,D_Z$ as the three directions, apply the formula above in coordinates $(-X,1-Y,-Z)$ of parity $1-p$. The starting point then has coordinates $(0,1,0)$. The first three height functions in the new coordinates equal the original three chosen heights minus one, and the other three change by plus one. Use the transformed heights and the original slack increments. The advancing sets and their splitting steps are unchanged up to relabeling, and $D,E$ are nonnegative at the new starting point.

## A distinct threatened guard per row

Fix a counted row and put $r=s_m$. The first $A$ sites in row $m-1$ occur at $r-2$. If $U_A(r-2)$ is disconnected, pay for this row with one interval beyond the first at turn $r-2$, a splitting step. Different rows use different turns. These payments start at $s-1$.

Otherwise the $A$ row at $r-2$ is a single interval. Its two forward translates give a single interval at $r-1$. Every interior point of that interval has two parents and therefore burns by the normalized one-early-contact rule. Either or both endpoints can be guarded, so the surviving row is still an interval. It is nonempty by advance. The next step in direction $A$ has one choice per site. Adjacent outputs there share a neighbor on the following level, which is still unreached and unexposed because of its height. Accordingly these outputs are linked in the sense of PR 346 and are homogeneous by guard independence and the early-contact rule. Since $A$ advances at $r$, all of them burn. This also holds for a single output. These are all possible newly exposed sites with $X=m$ at turn $r$, by the height increase. In particular no guard on the row is due by $r$.

Start at the site of row $m$ realizing $q_m$ and follow the ray that preserves $X=m$ while increasing $B$ by one per step. Its steps alternate $-e_Y,+e_Z$. The first step must burn. Indeed, reaching the site of height $q_{m+1}=q_m+2$ at $r+2$ uses a predecessor on row $m$ at $r+1$ with $B=q_m+1$, which is this first step by uniqueness at fixed $X,B,p$.

By the time $r+b-q_m+1$ the ray would exceed $b$, so it meets a guard whose first exposure is no later than that time. Take the first such guard $g_m$. Its height satisfies $q_m+2\le B(g_m)\le b+1$. It cannot be due at $r+1$ because any possible predecessor at that step would have $X=m$ and $B\le q_m$, or have $X=m+1$ before that row is reached. Its deadline $d$ lies in $[r+2,t]$, including when reached sooner than the ray predicts.

At $g_m$ both $F=2m-B$ and $E=-B$ have decreased from the starting point of the ray. Also $D<0$, $C=B-2m\le C_s$, and $A\le2m=A_{r+1}$. Thus the guard cannot lie in any $W_J(d-1)$ except possibly $W_B(d-1)$. All guards outside that last set use distinct slack payments of item 1. It remains to bound the number reached by the $B$ outputs.

## Accounting for a moving B front

Consider the entire set of $X$ values of the $B$ advancing row. For a nonsplitting step the output has exactly those same values. For a splitting step the output has their union with their translate by one. New values number exactly the number of consecutive intervals at the input. These statements remain upper bounds on the number of added values after restricting the sets to any fixed collection of rows. Use the collection of counted rows remaining after the first disconnected-row payments. A fixed $X$ value at one $B$ output corresponds to one site since its parity and $B$ height are fixed.

Partition the active turns of $B$ in $[s+1,t]$ into maximal consecutive runs. Consider a run of length $l$.

* Count each new advancing $B$ site on a retained row that is outside **all** previous forward sets using item 1. This payment differs from any guard payment. If a site in the new $B$ row comes from a different direction's output and $B$ was already active at the prior step, its parent must also be in the prior $B$ row by the height increase. Hence it was already present in the $B$ outputs.
* At the first turn $u$ of the run there can be at most one additional site on the retained rows coming from another direction. Indeed $D$ cannot contribute at $X=m\ge2$, $E$ cannot contribute when $B$ advances, and $C=B-2m<C_s$ excludes $C$. A site from $W_A(u-1)$ must attain the new $A$ maximum. A site from $W_F(u-1)$ increasing both $F$ and $B$ uses a $+e_X$ step. Its parent of parity zero attains both prior maxima and therefore also the prior $A$ maximum by $A=B+F-p$. This site too attains the new $A$ maximum. The simultaneous $A,B$ values determine the site.
* Each subsequent forward image, including the one at the end of the run if its due turn is at most $t$, introduces at most one new row per split plus the extra intervals already charged to item 2. Losses of rows can only reduce the number of distinct values counted.

This counts all distinct retained $X$ values that can supply $B$-output guards in that run. Apart from the slack payments the count is at most $1+\lceil l/2\rceil$, hence at most $l$ when $l\ge2$. For $l=1$ the only possible overcount occurs when the single turn is a split and the extra first site is present. Then $p=0$ and that site is at the current $A$ maximum, say $2M$. The split's rightmost new value $X=M+1$ is unusable. No such row has yet burned, and its selected guard cannot be due before two turns after its first burn. This saves one from the full interval count even if that value was outside the retained collection anyway. The bound by $l$ follows in every case.

The sum of run lengths is exactly $B_t-B_s$. Each $g_m$ uses a distinct row. All slack payments were distinct and between steps $s-1$ and $t-1$, which proves the displayed inequality.

## Relevance and limitation

In the first consecutive triple case of [the projection argument](../../geometry/projection.md), write $p=t\bmod 2$ and $p_B=B_t\bmod 2$ in the original coordinates. When the three stalled directions are $E_X,D_Y,E_Z$, [the slack bound](../../geometry/front-slack.md) gives

$$
2N\le 2t-B_t-D_t-F_t-2p+p_B-2R(s-1)+2(B_t-B_s).
$$

This rejects histories that appear affordable when only the six current extrema are counted. An all-time proof would still need to force enough qualifying rows, or rule out the alternate behavior in which a front restarts but its endpoint values do not increase sufficiently.

## Charging through the very next restart

There is a stronger version for rays already aimed at the current maximum. Fix $t>s$, use $b=B_{t-1}$ in the test for $N$, and require $s_m+2\le t-1$. The same inequality holds with $B_{t-1}-B_s$ on the right. Indeed, if a ray reaches a site of height $b+1$ that burns, that site can burn only at $t$ and belongs to $U_B(t)$. Count this site in place of its guard. All the preceding arguments apply to the selected sites, including the lower bound of $s_m+2$ on their due times. A burning site of this kind either lies outside the previous output union or is in $W_B(t-1)$. The run count uses only active turns up to $t-1$ and includes their last outputs. Thus even ending a long stall of $B$ on turn $t$ does not avert the charge.

Both versions work without any normalization if for each counted row no guard at $X=m$ was exposed through $s_m$. Under this direct hypothesis one skips the disconnected-row argument entirely.

## A family with zero initial slack and an unavoidable jump

Fix $k\ge2$. Through $u=4k+1$ place these guards and no others.

* $Q_i=(1,i,-i)$ at $2i+1$ for $0\le i<k$.
* $P_j=(1-j,-1,j)$ at $2j$ for $1\le j\le2k$.

This is a legal prefix. Each guard has graph distance equal to the specified turn, as seen from the $F$ or $C$ height for $Q_i$ or $P_j$ respectively. The routes repeating $+e_Y,-e_Z$ to reach the parents of $Q_i$, and repeating $+e_Z,-e_X$ to reach those of $P_j$, avoid all guards. Hence $G_u=3k$.

The same two routes and the route repeating $+e_Y,-e_X$ show that $C,D,E,F$ advance on every turn. Through $u$ we have $B=1$ from turn one on. To see this, consider the first visit to $Y=-1$. If $X\le0$ it would hit a $P_j$ since $C=2j$ there and $2j\le u$. For $X\ge1$ it must first pass through $X=1$ with $Y\ge0$. Such a first crossing must have $Y\ge k$ by the $Q_i$, so it occurs no earlier than $2k+1$ by the $F$ height, with $B\le1-2k$. It requires at least $2k+1$ more steps to reach $B=2$.

Thus $A_v=\max(0,v-2k)$ through $u$. The crossing estimate gives the upper bound, and the path through $(1,k,-k)$ continuing by alternating $-e_Y,+e_X$ attains it. For $1\le m\le k+1$,

$$
s_m=2k+2m-1,\qquad q_m=2m-2k-1.
$$

For the second equality, all earliest routes must take the first crossing at time $2k+1$ with $B=1-2k$, after which $B$ increases at most once per turn. The displayed path realizes the bound. No guard on $X\ge2$ is exposed in the prefix.

At $u$ the sizes of $U_C,U_D,U_E,U_F,U_A$ are respectively $1,2k+2,2k+1,k+2,k+1$. For $C$, maximizing requires every positive step to use $Z$ and every negative step to use $X$ since $Y=-1$ is forbidden. For $D$ the positive steps may be distributed freely between $Y,Z$ and for $E$ the negative ones between $X,Z$. For $F$ the first $k$ positive steps must use $Y$ by the first crossing bound and the remaining $k+1$ can use $X$ or $Y$. For $A$ the $k$ negative steps after the first crossing can use $Y$ or $Z$. In this order each adjacent pair shares one endpoint, with no other intersections. The union size is $6k+3$ and the sum of the six $b_J$ at $u-1$ is $9k$. Therefore $R(u)=0$.

Now use the strengthened test at $t=u+1$ with $s=2k$ and $b=1$. Every $m=2,\ldots,k$ qualifies, with $s_m+b-q_m+1=4k+2$. It follows that **every continuation** has

$$
R(4k+2)\ge k-1.
$$

This step also follows directly. The $k-1$ sites $(m,-1,1-m)$ for $2\le m\le k$ are newly threatened at $4k+2$ by the rays, and none is a forward output at $u$. Whether guarded or burned they all contribute to the increase in slack. In particular, if the first fall below four active directions later has stalled triple $A,B,C$ in this labeling, the two-corner bound requires

$$
(v-D_v)+(v-F_v)\ge 2(k-1)+B_v-(B_v\bmod 2)+2(v\bmod 2)
$$

at that turn $v$. It must accumulate at least $2(k-1)$ total stalls of $D,F$ after the prefix, although neither had stalled in the prefix. This conclusion is conditional on the indicated labeling of the first fall.
