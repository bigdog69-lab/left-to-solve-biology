# A charge on the shoulder of a restarted outer direction

This extends [the row argument](lagged-rows.md) to the last-restart order. It is a necessary condition for the remaining case of the [projection theorem](../../geometry/projection.md), with the same normalization as in the row argument. It does not settle the case.

Use the notation $A=2X-p$, $B=p-2Y$, $C=2Z-p$, $D=-A$, $E=-B$, $F=-C$ and the slack $R$. In particular $F=2X+E$. Subscripts denote maxima of the burned set. For reversed signs use the change of coordinates in the row argument.

Suppose $s\ge1$, $z>s+1$ and $t\ge z+2$. Assume

* $F$ stalls at $s$ and advances every turn from $s+1$ through $t$,
* $E$ advances on those same turns,
* $A$ advances every turn from $s+1$ through $z-1$, then stalls at $z$.

Let $r_m$ be the first burning time at $X=m$ and let $y_m$ be the **maximum** $Y$ of that first row. Call $m\ge2$ eligible if $s+3\le r_m\le z-2$ and the site at $X=m$, $Y=y_m$, parity zero burns at $r_m+1$. In other words the endpoint toward $F$ at the splitting step survived. The first row itself has parity one. Put

$$
Y_0=\min\{Y(v):v\in U_F(s+2)\}.
$$

## A single endpoint already forces a charge

For an eligible $m$ put $r=r_m$ and take its endpoint $v$ at time $r$, with $X=m$, $Y=y_m$ and parity one. Then

$$
F(v)<F_r\quad\Longrightarrow\quad R(z+2)\ge R(s)+1.
$$

Thus if the slack stays constant, any surviving endpoint of this kind must lie on the simultaneous $A,F$ corner when it is born. An endpoint with $y_m<Y_0$ cannot do that.

**First-row observation.** The row at $r-2$ is a splitting advancing row for $A$. If it is disconnected, charge one of its excess intervals to $R(r-1)-R(r-2)$ and finish. Otherwise the first-row argument of [the row note](lagged-rows.md) shows that no guard at $X=m$ was exposed through $r$. This last conclusion can also be checked directly instead of assuming normalization.

All $A$ outputs from turns $r$ through $z-1$ have $Y\le y_m$. Indeed their parents, followed backwards through consecutive advancing levels, come from the first burning row at $r$ and an $A$ step never increases $Y$. The same bound holds for the threats on $X=m$ at $r$ itself. In particular for $x\ge m$ whose first arrival is in that run we have $y_x\le y_m$.

**A delayed path.** Starting at $v$ take $-e_Z,+e_Y$ and then repeat $-e_Z,+e_X$, stopping upon reaching $A_{z-1}+1$. The first step burns by eligibility. From the second step on, $Y=y_m+1$. The first pair preserves $A$ in total. Every subsequent step increases $A$, so the endpoint is scheduled for $z+2$.

At each step from the second on, no burn or guard exposure can precede the scheduled time. Without the two-step delay, the corresponding height of $A$ is first threatened two turns earlier, between $r$ and $z$, and the first-row observation excludes this value of $Y$ then. The intervening turn has the wrong parity. Here a guard's exposure time has the parity of the guard site since it is one more than the earliest burn time of a neighbor.

The first guard, if there is one, must therefore be due at its scheduled time. If none is met, the endpoint burns at $z+2$ and is an advancing $A$ site because $A$ cannot rise at $z+1$ by parity. The selected guard or advancing site is outside every previous forward set. For $A$ its height lags the advancing maximum until the final stall, and $A$ is inactive at $z,z+1$. Directions $B,C,D$ cannot contribute since $X,Y$ do not decrease along this path, the starting parity is one, and their heights are $p-2Y,p-2X-2Y,p-2X$. Finally $F(v)$ is at least two below $F_r$ by parity. Since $X\le m$ throughout the burned set at $r$, $F_r\le 2m+E_r$ also puts $E(v)$ at least two below $E_r$. Both maxima advance every turn, so neither direction can contribute. The slack estimate with advancing sites gives the result.

## Several disjoint paths

Select any $N\ge1$ eligible indices $m_1<\cdots<m_N$. Choose integers $j_i\ge1$ such that $h_i=y_{m_i}+j_i$ are strictly decreasing and all less than $Y_0$. Require

$$
2\max_i j_i\le t-z-(A_t-A_{z-1}).
$$

For instance $j_i=N+1-i$ works if $y_{m_1}+N<Y_0$ and $2N$ fits the time bound. Let $S_A$ be the number of active splitting rows of $A$ at turns in $[z+1,t-1]$. Then

$$
\boxed{N\le R(t)-R(s)+S_A.}
$$

Only active splitting steps of $A$ after the initial stall enter this cost. If $A$ never restarts it vanishes.

**Proof.** Pay for any disconnected predecessors as in the first-row observation, using different turns for different indices. Remove those indices, retaining the original $h_i,j_i$ on the rest. For an index that remains put $m=m_i$, $r=r_m$. Start at $(X,Y)=(m,y_m)$ with parity one. Take $j_i$ pairs $-e_Z,+e_Y$ and then repeat $-e_Z,+e_X$ until reaching $A_t+1$. These paths are disjoint. The first parts run at strictly increasing fixed $X$ values and the second parts at strictly decreasing fixed $Y$ values. An earlier path's second part lies above the entire later path and its first part lies to the left.

The endpoint is scheduled for $z+2j_i+(A_t-A_{z-1})\le t$. Each path therefore meets a first guard due by $t$. The first step burns by eligibility, and every later site has $X\ge m$ and $y_m<Y\le h_i$. In particular no selected guard was due through $r$, and none can be an $A$ output up through the step from $z-1$ to $z$, by the first-row observation.

Each selected guard is outside the $B,C,D$ outputs by comparison with the initial site. Also every $F$ output from $s+2$ on has $Y\ge Y_0$, since $F$ advances continuously and forward $F$ steps never decrease $Y$. Every $E$ output there has $Y\ge Y_0$ too, since $E$ increases continuously and an $F$ site with $Y=Y_0$ already burned at $s+2$. This leaves only $A$ outputs after the stall. Guards outside those outputs are paid for directly by $R$.

All the remaining guards occur on the second parts of the paths. In fact the first parts have $X=m$ and hence $A\le 2m=A_{r+1}\le A_{z-1}$. Thus the remaining guards have distinct $Y$ values in the set of retained $h_i$.

Track these $Y$ values on $A$ rows from $z+1$ on. At the first turn of an active run, any such incoming site must cost one unit of slack. It cannot come from $F,E$ by the threshold $Y_0$, nor from $B,C,D$ by comparison with the corresponding initial path site, since the new $A$ maximum is beyond $A_{z-1}$. There is no prior $A$ output. On consecutive active turns every new site must come from the prior $A$ output. A nonsplitting output preserves the set of $Y$ values, while a splitting output adds at most one value per interval by taking the union with its translate by $-1$. Restricting to the retained $h_i$ can only reduce the number added. The extra intervals beyond the first cost slack on those steps. All these payments differ from the earlier ones and from the guard payments. The one free addition per split contributes at most $S_A$ in total, proving the bound.

## Scope

The one-endpoint result has no penalty for restarting $A$. The several-path bound allows arbitrary later restarts at the displayed cost. Neither argument forces a surviving endpoint far from the simultaneous corner in every possible history. In particular the case of repeatedly guarding that endpoint requires additional constraints.

## Eliminating the future splitting cost

The next bound uses the delay of each active run to avoid paying for all the subsequent splits. Define

$$
y_*=(F_r-A_r)/2,\qquad G_{\rm gap}=Y_0-y_*,\qquad \lambda_m=y_*-y_m.
$$

Here $r$ is any turn from $s+1$ through $z-1$. Both directions advance throughout, so $y_*$ is a fixed integer. For the first endpoint $v_m$ at $r_m$, $2\lambda_m=F_{r_m}-F(v_m)\ge0$. Also $G_{\rm gap}\ge0$ since $F_{s+2}-A_{s+2}\ge 2y_*$ and each site of the advancing $F$ row at $s+2$ has $2Y=F_{s+2}-A(v)$.

Take $N$ eligible rows in **decreasing** order of $m$, and assign them strictly increasing positive integers $j$ with

$$
j\le G_{\rm gap},\qquad 2j\le t-z-(A_t-A_{z-1}).
$$

For the row assigned $j$ associate the integer interval

$$
I_j=[j-\lambda_m+1,\ j-1]\cap\mathbb Z.
$$

Let $L$ be the maximum of one and the largest number of these intervals covering a common integer. Then

$$
\boxed{N\le L\big(R(t)-R(s)\big).}
$$

In particular if $\lambda_m\le\Lambda$ for all selected rows then $L\le\max(1,\Lambda-1)$. For lags of two or four in $F$ height this charges the full $N$, even if $A$ repeatedly restarts. The same full charge holds whenever the intervals are disjoint.

**Proof.** Write $\delta(d)=d-z+1-(A_d-A_{z-1})$ for the number of stalls of $A$ from $z$ through $d$. On an active turn this value is even, since $A$ matches the parity of that turn. The earliest $d_j$ with $\delta(d_j)=2j$ exists by $t-1$ because the displayed time condition gives $\delta(t)\ge2j+1$. Direction $A$ is stalled at $d_j$.

Again charge disconnected predecessors separately. All other selected rows have $\lambda_m\ge1$ since $G_{\rm gap}\ge1$. Indeed simultaneous $A,F$ maxima on such a row would require $Y=y_*<Y_0$. Use the same disjoint paths with $h=y_m+j<Y_0$ but terminate the path for $j$ upon reaching $A_{d_j}+1$. Their $h$ values increase strictly in the chosen decreasing order of $m$. This follows because the earliest-row maxima $y_m$ are nonincreasing with $m$ during the uninterrupted $A$ run. Terminating earlier preserves disjointness.

The endpoint is scheduled at $d_j+1$. If no guard intervenes the endpoint burns then and belongs to $U_A(d_j+1)$. In this case it is outside all forward outputs since $A$ stalled at $d_j$ and the other five outputs are excluded as before. Otherwise take the first guard. If it lies outside all forward outputs, charge it directly as before. The remaining possibility is a guard on an $A$ output, necessarily on the horizontal part at $Y=h$.

Suppose that output comes from an active row at $d<d_j$ after the initial stall. Write $\delta(d)=2\ell$. Then $\ell\le j-1$. At any such active turn, any site of the advancing row satisfies

$$
Y=(F(v)-A_d)/2\le(F_d-A_d)/2=y_*+\ell\le y_*+j-1<Y_0.
$$

In fact equality in the first inequality would give a site in the advancing $F$ row below $Y_0$, impossible. The output cannot increase $Y$, so

$$
y_*-\lambda_m+j=h\le y_*+\ell-1,\qquad \ell\in I_j.
$$

Trace the generating parent back through this active run of $A$ to its first advancing site. The delay $2\ell$ stays constant, so the first site too is strictly below $Y_0$. Its $Y$ is at least $h$ and its $X$ at least $m$ by the new $A$ maximum. It is outside all prior outputs. The previous $A$ row is stalled, the $F,E$ outputs are above it, and $B,C,D$ are excluded by comparison with the initial path site. It therefore consumes an advancing-site unit of slack at the restart.

A restart unit with delay $2\ell$ can serve only the assigned indices whose intervals contain $\ell$. A direct advancing endpoint at $d_j+1$ cannot also serve another path as a restart unit. Its delay is $2j$ and its $Y$ equals the corresponding $h$. Any path using this restart would require a strictly larger $Y$, since its assigned index is larger than $j$. The guard and disconnected payments are distinct as well. Thus each unit serves at most $L$ paths.

## The missing part of the outer row

Suppose $t$ is the first fall with stalled triple $A,B,C$ as in [the projection theorem](../../geometry/projection.md). At $t$ the capacity interval for $F$ has lower endpoint in $Y$ given by

$$
Y_{\rm low}=\left\lceil(F_t-A_t)/2\right\rceil
             =y_*+\left\lceil\delta(t)/2\right\rceil.
$$

Every site with $Y<Y_0$ in this interval is missing. These sites are distinct from the corner counted at $E,F$, since the maximum possible $Y$ on the interval is at least $Y_0$ by activity. Hence the same final two-corner estimate can replace $R(t)$ by

$$
R(t)+\max(0,G_{\rm gap}-\lceil\delta(t)/2\rceil).
$$

For example, suppose $M_0$ eligible rows have $\lambda_m\le2$. Since $\lfloor(\delta(t)-1)/2\rfloor=\lceil\delta(t)/2\rceil-1$, select up to this many of those rows with consecutive indices beginning at one, subject to the cap $G_{\rm gap}$. The combined charge satisfies

$$
R(t)+\max(0,G_{\rm gap}-\lceil\delta(t)/2\rceil)
\ \ge\ R(s)+\min\big(M_0,\max(0,G_{\rm gap}-1)\big).
$$

This version no longer involves the length of the final waiting period or the number of intermediate restarts. It still depends on the location of the restarted $F$ row and on the supply of eligible endpoints.

## The other endpoint cannot escape a deadline

Here is a complementary test for a run with no slack increase. Assume $R(z+2)=R(s)$ and use $b'=B_{z+1}$. For a first row at $r=r_m$ with $m\ge2$ and $s+3\le r\le z-2$, write $q_m$ for its largest $B$ as in [the row note](lagged-rows.md). If the endpoint toward $B$ burns at $r+1$ with $B=q_m+1$, then

$$
r+b'-q_m+1\le z+2.
$$

**Proof.** Otherwise $b'\ge q_m+z+2-r$. Since the maximum advances by at most one at a time, $B_{r+1}\ge q_m+2$. This implies $B_r\ge q_m+2$ as well. Indeed if $B_r=q_m+1$ then $B$ cannot advance at $r+1$ by parity. The maximum $B_r$ must occur at $X\le m-1$, so $C_r\ge q_m+4-2m$.

Now mirror the single-endpoint path. Step $-e_Y,+e_Z$ from the first site attaining $q_m$, then repeat $-e_Y,+e_X$ to reach $A_{z-1}+1$ at $z+2$. The same first-row argument and parity ensure no earlier exposure from the second step onward. At $X=m+h$ the sites after the first step have $Y$ below the first row's minimum by $h+1$ at parity one and $h+2$ at parity zero. These decreases exceed by one the maximum possible on an uninterrupted $A$ path from the first row, so the earlier threats are excluded at each level. At step $i\ge2$ the site has $B=q_m+i\le B_{r+i-1}$ by the assumed lower bound on $b'$, and $C\le q_m+3-2m<C_r$. The opposite heights $E,F$ are below their initial values, and $D$ never exceeds its initial value. As before $A$ cannot contribute. The first guard or advancing endpoint therefore costs slack, a contradiction.

## Width loss when the slack is constant

Suppose also that $G_{\rm gap}\ge1$. Let $s'\ge2$ be any stall of $B$ with $s+1\le s'\le z-1$. Take a consecutive list of first rows $m=m_0,\ldots,m_1$, all at least two, with $r_{m_0}\ge\max(s+3,s'+1)$ and $r_{m_1}+2\le z-1$. Assume $b'<2m_0+C_{s'}$. Put $w_m=\max Y-\min Y$ on the first row at $m$. Then

$$
\boxed{m_1-m_0+1\le w_{m_0}-w_{m_1+1}+b'-B_{s'}.}
$$

Indeed the $F$ endpoint can never survive on this list by the single-endpoint charge and $G_{\rm gap}\ge1$. Hence $y_{m+1}\le y_m-1$. The minimum $Y$ can decrease by at most one, and does so only when $q_{m+1}=q_m+2$. In that case the preceding endpoint toward $B$ survived, so the deadline just proved applies. All such decreases thus count in the strengthened row test with horizon $z+2$, initial stall $s'$ and $b'=B_{z+1}$. There are at most $b'-B_{s'}$ of them. Summing proves the bound. In particular if $B$ stays fixed, the width contracts by at least one at every included two-turn step.
