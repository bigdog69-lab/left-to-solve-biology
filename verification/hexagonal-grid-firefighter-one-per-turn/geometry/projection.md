# A projection inequality with independent stopping times on the honeycomb

This is a partial result for [the one-firefighter problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The proof applies to every play from one source. It uses no minimality or assumptions on detours. It leaves the full problem open.

The starting point is the six directed fans of [TheBeems, PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), together with the moving-front potential method of [Feldheim and Hod](https://arxiv.org/abs/1005.1694). Here each direction can stall, restart and stop counting at a separately chosen time. The growth estimate counts a union, so a guard shared by several directions costs one.

## Setup

Vertices are triples of integers with sum $p=0$ or $1$. A step adds a unit coordinate vector at parity zero and subtracts one at parity one. Start at the origin. At turn $t\ge1$ one may protect one new vertex before the fire spreads. Let $C_t$ be the entire burned set after that spread and $C_0=\{0\}$. Let $G_t$ count distinct protected vertices adjacent to $C_{t-1}$, hence $G_t\le t$. A guard placed early counts only when first threatened. Put $G_0=0$.

Use the six heights $E_i(x)=2x_i-p$ and $D_i(x)=-E_i(x)$, with cyclic order $E_1,D_2,E_3,D_1,E_2,D_3$. Every step changes every height by $1$ or $-1$. For a direction $j$ write $h_j(t)=\max_{x\in C_t} j(x)$. These maxima start at zero and rise by zero or one at each turn. Call direction $j$ **active** at turn $t$ if it rises. Put

$$
U_j(t)=\{x\in C_t:j(x)=h_j(t-1)+1\}.
$$

Thus $U_j(t)$ consists of freshly burned vertices and is empty exactly when the direction stalls. For a nonnegative integer $h$ define $b_{E_i}(h)=\lceil h/2\rceil$ and $b_{D_i}(h)=\lfloor h/2\rfloor$. At the first step put $A_{E_i}=\{e_i\}$ and $A_{D_i}=\{e_k:k\ne i\}$.

## Projection theorem

Choose any subset $J$ of the directions and any integers $1\le s_j\le t$ for $j\in J$. Write $J_u=\{j\in J:s_j=u\}$. Then

$$
G_t\ \ge\ \left|\bigcup_{j\in J} A_j\right|
 +\sum_{j\in J} b_j(h_j(s_j-1))
 -\sum_{u=1}^t\left|\bigcup_{j\in J_u} U_j(u)\right|. \tag{1}
$$

One can replace the last sum by $\sum_{j\in J}|U_j(s_j)|$ for a weaker separable bound. In particular each direction can take its best past lower bound, even if the corresponding times differ.

**One-step proof.** Fix the directions continuing beyond turn $u$ and call this set $L$. From each $U_j(u)$ with $j\in L$ take all neighbors one step forward in direction $j$, forming $W_j$. If the direction is active, the forward set is a translate of $U_j(u)$ or the union of two different translates. In the second case it gains at least one vertex since a finite nonempty set cannot be invariant under a nonzero translation. This second case occurs for $E_i$ at odd $u$ and for $D_i$ at even $u$, exactly when $b_j(h_j(u))-b_j(h_j(u-1))=1$. A stalled direction contributes zero on both sides.

We check overlap before counting guards. If $y$ belongs to at least two of the $W_j$, every generating parent $x$ must belong to all the corresponding $U_j(u)$. Indeed $j(y)=h_j(u)+1$ forces $j(x)=h_j(u)$, and each direction under consideration advanced. The opposite signs of one coordinate cannot both occur. Two distinct maximizing coordinates determine the parent uniquely since all the parents have the same coordinate sum. Thus every repeated output has just one parent.

For such a parent, let $m$ be the number of generating directions at it, and $k$ the number among these having two forward choices. The total number of forward edges counted with multiplicity is $m+k$. Their union has at least $1+k$ edges. This is immediate for $k=0,1$, and for $k=2$ the two distinct pairs cover all three edges. The case $k=3$ is impossible. At even parity it would mean all three $D_i$ rose to strictly positive values at the parent, forcing three negative coordinates of sum zero. At odd parity it would mean all three $E_i$ rose to strictly positive values, forcing three positive coordinates of sum one. So the repetition loss at this parent is at most $m-1$. Summing shows that the overlap loss of the outputs is at most that of the inputs. Consequently

$$
\left|\bigcup_{j\in L} W_j\right|\ \ge\
\left|\bigcup_{j\in L} U_j(u)\right|+
\sum_{j\in L}\big(b_j(h_j(u))-b_j(h_j(u-1))\big).
$$

Every output is two levels above the corresponding maximum in $C_{u-1}$, so it had no earlier burned neighbor. Hence all outputs either belong to the next union of advancing sets or cost distinct newly threatened guards in $G_{u+1}-G_u$. This argument also covers pre-positioned guards.

**Telescoping.** Initially $G_1+|\bigcup_{j\in J}U_j(1)|\ge |\bigcup_{j\in J} A_j|$. At each turn remove the directions stopping then, losing at most the size of their union. Apply the one-step inequality to the continuing directions and iterate. For direction $j$ the growth increments telescope through turn $s_j-1$. Removing the last directions gives (1).

For example, at extinction the inequality recovers $G_t\ge3+\sum_i(\max_{C_t}x_i-\min_{C_t}x_i)$. Indeed the positive ceiling and the negative floor recover the extremal coordinate and the negative minimum, respectively.

## Exact geometric capacities

Fix a turn $t$, set $p=t\bmod2$, abbreviate $h_j=h_j(t)$, and write $l,r$ for the two cyclic neighbors of $j$. For an active direction let $m_j$ count how many of $h_l,h_r$ have parity different from $p$. Put $\sigma_j=1$ for an $E$ direction and $-1$ for a $D$ direction. Then

$$
2|U_j(t)|\le 2+h_l+h_r-h_j-\sigma_j p-m_j.
$$

For $E_i$, the $i$th coordinate equals $(h_j+p)/2$ and each of the two remaining coordinates is bounded below by $\lceil(p-h_{l,r})/2\rceil$. Count the integer possibilities with the prescribed sum. For $D_i$, the $i$th coordinate equals $(p-h_j)/2$ and the others are bounded above by $\lfloor(h_{l,r}+p)/2\rfloor$. This proves the formula. With $c_j=2$ for $E$, $c_j=4$ for $D$, define

$$
L_j=\begin{cases}
 h_j+\sigma_j (h_j\bmod2), & j\text{ stalled},\\
 2h_j-h_l-h_r-c_j+m_j, & j\text{ active}.
\end{cases}
$$

In the active case $h_j$ has parity $p$ and the preceding maximum is $h_j-1$, so $L_j\le2b_j(h_j(t-1))-2|U_j(t)|$. For a stall there is equality. In particular if $J$ contains at least four directions, or all three signs of one kind, its first-step union has size three and

$$
2t\ge 6+\sum_{j\in J}\max_{1\le u\le t} L_j(u). \tag{2}
$$

Here the notation $L_j(u)$ means the displayed current-time expression evaluated at turn $u$. The first-step observation follows because each $e_i$ occurs in three of the six sets $A_j$.

## A restriction on the first fall below four advancing directions

Let $H=\sum_j h_j$. The following bounds hold at every turn, with no assumption on earlier plays.

| Active directions | Upper bound for $H$ |
| --- | --- |
| None | $2t-3$ |
| One | $3t-3$ |
| Two adjacent | $4t-2$ |
| Two with one direction between | $(7t-5)/2$ |
| Two opposite | $3t-3$ |
| Three alternating | $4t-3$ |

Write $Q$ for the active set, $N$ for its complement. In the first two cases apply (2) to $N$, using only the current values. There are at most three negative parity charges and each omitted height is at most $t$.

For two adjacent directions, apply (2) to all six at the current turn. The active constants cancel the initial six. Write $h_a,h_b$ for the outside neighbors of the active pair. The four inactive directions contain two negative signs. We obtain

$$
2t\ge H-h_a-h_b-2+\mathbf{1}_{h_a\not\equiv p\ (2)}+
\mathbf{1}_{h_b\not\equiv p\ (2)}.
$$

Each outside height is at most $t-1$ and a height equal to $t-1$ incurs the mismatch charge. Thus $2t\ge H-2t+2$.

For two nonadjacent directions take one third of the all-six bound and two thirds of the bound on $N$. Each active height has coefficient $2/3$. Each inactive height has coefficient $1-k/3$, where $k$ of its neighbors are active. For opposite directions all four inactive heights have coefficient $2/3$, the two negative inactive parity charges cost at most two, and the active constants cost two. This gives $2t\ge2+2H/3$. With one intervening direction, that height has coefficient $1/3$ instead of $2/3$, losing at most $t/3$. All others have coefficient at least $2/3$. The two active signs agree. For two positive signs the constant is at least $6-3-4/3=5/3$, and for two negative signs it is at least $6-1-8/3=7/3$. This gives $2t\ge5/3+2H/3-t/3$.

For three alternating directions take one quarter of the all-six bound and three quarters of the bound on $N$. Every height has coefficient $1/2$. The constant is at least $6-3-6/4=3/2$ for three active positive signs and $6-12/4=3$ for three active negative signs. The last row follows.

At least five directions advance on turn one. If $t$ is the first turn with $k\le3$ active, then $H(t)\ge4(t-1)+1+k$. Comparing with the table forces $k=3$ and excludes alternating triples. Therefore **the first fall below four advancing directions, if it occurs, has a mixed triple of active signs**. Up to symmetries the possibilities are three consecutive directions or a triple with cyclic gaps $1,2,3$. We next exclude the second possibility.

## Excluding the mixed triple with gaps 1, 2 and 3

Two refinements are useful.

**Corners.** When two consecutive directions are active and are both stopped in (1) at this same turn, the sum of their capacities overestimates the size of their union by at least one. The two integer intervals used in the capacity proof each contain as an endpoint the point at which both maxima hold. The two prescribed coordinates are integral because both heights match the current parity. The third is fixed by the sum. Each interval is nonempty by activity. For a run of $k$ adjacent active directions stopped together, take the union of their full intervals in order. Each interval after the first intersects the previous one, so the union gains at most the length of that interval minus one, even if a shared endpoint has appeared several times. The actual union is a subset of this union. This gives $k-1$ savings, each adding two to the doubled bound. One can sum the savings over disjoint runs.

**Opposite widths.** Before the first fall below four active directions, every pair of opposite heights sums to at least the turn number. Indeed, at a first violation on turn $u$, both opposite directions stall and all four others are active. Write $a,b$ for the opposite heights. The active directions consist of two adjacent pairs. Applying (1) to all six at turn $u$, and adding two corner savings, gives

$$
2u\ge H(u)-2(a+b)-2.
$$

Here the linear part is $H(u)-2(a+b)$, the constant is $6-12+4=-2$, and the parity and mismatch terms sum to a nonnegative number. In detail, each of the opposite stalled signs contributes $\sigma_j(h_j\bmod2)$ plus twice its mismatch with $u$, which is at least $\sigma_j(u\bmod2)$. But $H(u)\ge4u+1$ and $a+b\le u-1$, a contradiction.

Now let $t$ be the first turn with fewer than four active directions. Suppose the stalled directions have gaps $1,2,3$. Label the six directions cyclically $A,B,C,D,E,F$, reversing the order if necessary, so that $A,B,D$ stall. Use these letters also for their heights at $t$, and subscripts for earlier turns. Let $\sigma$ be the sign of $A,C,E$. Write $p_j$ for the current parity of height $j$, $p=t\bmod2$, and $m(j)=|p_j-p|$. We have $H(t)\ge4t$.

For each of $C,E,F$ use its most recent stalled turn before $t$, or zero if there was none. Let $s$ be the largest of these times and $d=t-s$. All three heights grow by exactly $d$ after $s$. If $s>0$, the height of a direction stalled then has parity $s\bmod2$ because it advances at $s+1$. Ties may be broken in any order. The three cases use (1) and the capacities above. A direction charged at a prior stall contributes its height then plus its signed parity.

**Case 1.** If $s=0$ or $C$ stalled at $s$, stop $C$ at $s$, omitting it altogether when $s=0$. Stop all other directions at $t$. Use the $E,F$ corner saving. The constants from the active pair cancel the initial six and the corner adds two. The linear part is $B+C_s+E+F$. The remaining parity correction is

$$
\sigma(p_A-p_B-p_D+(C_s\bmod2))+m(A)+m(D)\ge-1,
$$

because $\sigma p_A+m(A)\ge\sigma p$ and $-\sigma p_D+m(D)\ge-\sigma p$. Hence

$$
2t\ge B_s+C_s+E_s+F_s+2d+1.
$$

For $s=0$ this is impossible. For $s>0$, the height identities at each vertex give $A_s\le B_s+F_s+\mathbf{1}_{\sigma=-1}$ and $D_s\le C_s+E_s+\mathbf{1}_{\sigma=1}$. Thus $4s+1\le H(s)\le2(B_s+C_s+E_s+F_s)+1$. Again a contradiction.

**Case 2.** Suppose $s>0$ and $E$ stalled at $s$. Stop $E$ then and all other directions at $t$. The active $C,F$ constants cancel the initial six. The linear part is $2C+2F+E_s-E=2(C_s+F_s)+3d$. The parity correction is

$$
\sigma(p_A-p_B-p_D+(E_s\bmod2))+m(A)+m(B)+m(D)
\ge\sigma((s\bmod2)-p)\ge-1.
$$

Since $C_s+F_s\ge s$ by opposite widths, $2t\ge2(C_s+F_s)+3d-1$ forces $d=1$ and $C_s+F_s=s$. Apply (1) again to the four stalled terms $A,B,D$ at $t$ and $E$ at $s$. At most two negative parity charges occur. This gives

$$
2t\ge A+B+D+E_s+4\ge H(s)-(C_s+F_s)+4\ge3s+5,
$$

impossible when $t=s+1$.

**Case 3.** Suppose $s>0$ and $F$ stalled at $s$. Use two bounds. First stop all six at $t$, taking the $E,F$ corner. Second use only $A,B,D$ at $t$ and $F$ at $s$. Their sum gives

$$
4t\ge(2C+E+F-D)+(A+B+D+F_s)+1
       = H(t)+C+F_s-D+1 .
$$

For clarity, in the first bound the constants including the corner are $0$ for $\sigma=1$ and $-2$ for $\sigma=-1$. The second bound contributes six. Together the signed parity terms are $2\sigma(p_A-p_B-p_D)-\sigma(F_s\bmod2)$, at least $-5$ and $-2$, respectively. All mismatch terms are nonnegative. Finally $C+F_s=C_s+F_s+d\ge t\ge D$. This contradicts $H(t)\ge4t$.

## Consecutive triples

Label the stalled run $A,B,C$ and the active run $D,E,F$ in cyclic order. Keep $\sigma$ for the sign of $A,C,E$. Stop all six at turn $t$. The two corners of the active run give

$$
2t\ge B+D+F+1-\sigma
   +\sigma(p_A-p_B+p_C)+m(A)+m(C)
   \ge B+D+F+1-\sigma+\sigma(2p-p_B).
$$

In particular, the deficits $(t-D)+(t-F)$ total at least $B-1$. They cannot both be zero. Indeed, if $D=F=t$ and $\sigma=1$, then $B$ is a negative direction and has height at least one after the first turn. The displayed inequalities force $B=1$, $p=0$ and $p_A=p_C=0$. If $D=F=t$ and $\sigma=-1$, then $B=0$, $p=1$ and $p_A=p_C=1$. In both cases $A,C$ already had parity $p$ at $t-1$ because they stalled at $t$. Neither could have risen at $t-1$, since fresh burns have the parity of their turn. Also $B$ held its first-turn value throughout. This contradicts minimality of $t$ for $t\ge3$. For $t=2$ it contradicts the fact that at least five directions rise on turn one.

**Conclusion.** In any finite containment, the first turn with fewer than four advancing directions must have exactly three consecutive advancing directions and the other three consecutive directions stalled. At least one of the two outer advancing directions must have stalled previously. The argument leaves open the case of such a restart.
