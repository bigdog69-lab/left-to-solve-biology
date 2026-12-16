# An accumulated charge for disconnected advancing sets

Keep the notation of the independent stopping time projection. For $u≥1$ put

$$
R(u)=G_u+\left|\bigcup_{j=1}^6 U_j(u)\right|-3-\sum_{j=1}^6 b_j(h_j(u-1)).
$$

At each turn $u$, form the six forward sets $W_j$ from all advancing sets, as in the one-step proof of (1). Let $a_u$ count newly threatened guards at turn $u+1$ outside their union. Let $r_j(u)$ count the number of maximal consecutive intervals in the finite set $U_j(u)$ on its line of fixed coordinate and parity. Consecutive lattice points on that line differ by a unit transfer between the other two coordinates. Sum over active directions $j$ with two forward choices at this turn. Then

$$
R(u+1)-R(u)\ge a_u+\sum_j(r_j(u)-1).
$$

Indeed for each such $j$ the two forward translates differ by exactly one unit transfer. Their union has size $|U_j(u)|+r_j(u)$, since one new endpoint is added per interval. The overlap argument of (1) bounds the loss in passing to a union by the same amount as before. The newly threatened guards outside the union are counted separately. Each advancing direction with two choices contributes precisely one to the increment of the sum of the $b_j$. Subtraction proves the inequality. Also $R(1)=0$, since all three possibilities at turn one either burn or are guarded.

Suppose the first turn $t$ with fewer than four advancing directions has the consecutive configuration of the projection note. Label the stalled run $A,B,C$ and the advancing run $D,E,F$, and write the same letters for heights at $t$. Write $p=t\bmod2$, $p_B=B\bmod2$, and $\sigma$ for the sign of $A,C,E$. Keeping $R(t)$ in the two-corner bound gives

$$
2\sum_{u=1}^{t-1}\left(a_u+\sum_j (r_j(u)-1)\right)
\le 2R(t)\le
 2t-B-D-F-1+\sigma-\sigma(2p-p_B).
$$

The inner sum uses only the active directions with two choices at $u$. This limits both disconnected advancing sets on expanding steps and expenditure beyond the six projections. The estimate does not exclude all restarts.
