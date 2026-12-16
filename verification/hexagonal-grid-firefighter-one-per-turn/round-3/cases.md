# Two parity reductions and the last run of A

This file uses the three cases of the [parity calculation](parity.md). Here the **unprimed** letters are back in the original orientation. The symbol $G_j$ in this file denotes a height difference, separate from the guard count in the projection theorem.

Use the first positive return $H(t)=4t$, with the latest outer stall $F$ at $s$ and $A,B,C$ stalled at $t$. Set $\eta_j=H(j)-4j$, $G_j=2j-B_j-D_j-F_j$, $G=G_s$, $\epsilon=\mathbf 1_{\sigma=-1}$. Assume the strengthened terminal estimate
$$
G\ge 1+\epsilon+B_t-B_s+2R(t-1).
$$
Adjusted heights $A',B',C'$ are the originals minus $\epsilon$, and $D',E',F'$ are the originals plus $\epsilon$. The adjusted parity $p'_j$ is the parity of $j+\epsilon$. In these coordinates the identity at each vertex is $C'=B'+D'-p'$. Use lower-case letters for heights at $s$. In the following three cases $R(s)=0$, and $D,E$ advance at $s$ by the exclusion of ties in the chronology argument.

| Case | $\eta_s$ | $b'+d'-c'$ | parity of $b'$ | parity of $c'$ | $p'_s$ |
| --- | --- | --- | --- | --- | --- |
| I | 1 | 1 | 1 | 0 | 0 |
| II | 1 | 2 | 1 | 0 | 1 |
| III | 2 | 1 | 1 | 1 | 1 |

## A consequence of zero slack

If a row restarts on a turn with zero slack, every site on it must also attain an advancing maximum in a neighboring direction. In fact the site must come from a prior forward output. Its own previous row is empty and the opposite direction is impossible. If the generating direction is two positions away, the intervening height at the site is the sum of those two heights plus or minus the parity. Both summands reach new maxima. Their sum has gained two over the sum of the preceding maxima, while the parity correction can change by at most one. Thus the intervening height also advances, and this site attains it since all fresh sites have the same parity. We use this observation here and in the [last step](last.md).

## Excluding Case II and an advance of B in Case III

In Case II, both $C,F$ stall at $s$, by parity for $C$ and by hypothesis for $F$. With opposite stalls the other four directions all advance, since a triple stall would have to be consecutive. In Case III, a site first attaining $c'$ must attain $d'$ too, by $c'=b'+d'-1$ and odd parity. Thus $C$ advances at $s$. If $B$ advances at $s$ as well, both this case and Case II satisfy
$$
B'_{s-1}+D'_{s-1}=C'_{s-1},\qquad p'_{s-1}=0,
$$
with both terms on the left even. Here $s\ge2$ by the stall and ensuing restart of $F$.

At $s-2$ take a site with $C'\ge C'_{s-1}-1$. It cannot have odd parity, since that would lower both $B',D'$ by at least one from their even maxima at $s-1$ and hence put its $C'$ at most $C'_{s-1}-3$. Thus it has even parity and attains $C'_{s-1}$, forcing both other maxima as well. All of $B,C,D$ stalled at $s-1$. But $F$ stalled at $s-1$ too, since $F$ stalled at $s$ and advanced at $s+1$. Four stalls are impossible.

## No stall of A from the first turn after q through s

In Cases I and III let $q$ be the latest stall of $D,E$ before $s$, using zero if there was none. In both cases $B$ stalls at $s$, by parity in Case I and by the preceding argument in Case III. A stall of $A$ at $s$ would leave the active triple $C,D,E$. The consecutive estimate gives
$$
2s\ge a+c+e-\epsilon=2s+\eta_s+G-\epsilon,
$$
a contradiction. Thus $A$ advances at $s$.

For $q\le j\le s$, $D'_j=d'-(s-j)$, of parity $p'_j$. Hence $C'_j\ge b'+D'_j-1$. At any vertex burned by $j$, the odd value of $b'$ and the identity for $C'$ give the reverse inequality, with equality only at parity $p'_j$. Indeed odd parity pays one in the identity, while even parity lowers $B'$ by at least one. The wrong parity also lowers $D'$. Consequently
$$
C'_j=b'+D'_j-1,
$$
and $B'_j=b'$ at adjusted odd turns. Thus $B$ is constant from $q+1$ through $s$, and $C,D,E$ advance on every turn from $q+1$ through $s$.

On any turn $j$ from $q+2$ through $s$ a simultaneous stall of $A,F$ is impossible. The consecutive bound would give
$$
2j\ge A_j+C_j+E_j-\epsilon=2j+\eta_j+G_j-\epsilon.
$$
In fact $G_j=(j-C_j)+(j-F_j)+\epsilon-1\ge\epsilon$ since $F$ stalled. As $B$ is stalled throughout these turns, $\eta_j$ never decreases and rises by one each time $A,F$ both advance.

Suppose $A$ stalls at least once from $q+1$ through $s-1$. Let $l$ be its last restart through $s$. All sites of that restart come from prior forward outputs by $R(s)=0$. Since $B$ stalls, these sites must also attain an advancing $F$ maximum, by the zero-slack observation above. There is exactly one such $A,F$ corner. Thus $\eta_l\ge2$, excluding Case I. In Case III both $A,F$ cannot advance again together by $s$, so $F$ stalls throughout $l+1,\ldots,s$.

There are an even number $s-l$ of these stalls since $F$ advances at $s+1$. From the corner at $l$, $Y$ decreases at most once per pair of $A$ steps. But the identity $2Y=F'-A'$ and the stationary $F$ maximum force a decrease of at least $(s-l)/2$ by $s$. Thus $|U_A(s)|=1$.

Apply the projection at $s$, retaining $U_A(s)$ and enlarging the other advancing directions $C,D,E$ to their full intervals, saving both corners. The linear part is $a+c+e$ and the correction is $\sigma(2-3(s\bmod2))=-1-\epsilon$, since the original parities of $b,f$ equal that of $s$ in Case III. Hence
$$
2|U_A(s)|\ge\eta_s+G-1-\epsilon=1+G-\epsilon.
$$
Only $G=1+\epsilon$ remains. This forces $B_t=b$ and $R(t-1)=0$. Also $s-c=0$ and $s-f=2$ by the formula for $G_s$ and the two stalls of $F$ before its restart. Thus $l=s-2$.

## The remaining singleton

Write $z=z_A$ and take a stall $k$ of $C$ in $[z_B,z)$, so $2|U_A(k)|\ge M+v-1\ge4$ by the occupied width bound. We have $z+2\le t-1$ by $n_A(t)\ge M+B_t-b\ge4$. Here $M=\eta_s+G+(b+d-c)=4$ in this remaining case. The second-decrease proof for the stationary middle height applies here even if $b$ exceeds its minimum. We include the details to specify the needed hypotheses.

Let $y$ be the $Y$ coordinate of the sole restart site of $A$ at $s-2$. The unique site at $s$ has $Y=y-1$, and every later site in this uninterrupted run has $Y\le y-1$. Thus the width at $k$ requires a first drop to $y-2$ on a split from adjusted parity one at a turn $r\ge s$. Let $w=y-1$, $m=(A'_r+1)/2$. We have $m\ge2$ because the restart height was odd and at least one, with at least two further advances. At $r$ take a site with $X=m,Y=w$ whose child by $-e_Y$ burns. From it take $-e_Y,+e_Z$ and then alternate $-e_Y,+e_X$ until first reaching either $B'=b'+1$ or $A'=A'_{z-1}+1$. This occurs by $z+2$. From the second step onward, at $X=m+h$ the path has $Y=w-h-1$ at odd parity and $Y=w-h-2$ at even parity. These values are one below any possible first threat at that $A'$ height, since $A$ steps lower $Y$ at most once per split. More explicitly, at path step $j\ge2$ the height is $A'_r+j-2$. Only time $r+j-2$ could give an earlier exposure, since the next time has the wrong parity. A threat then from the first row at $r$ would satisfy $Y\ge w-\lfloor(j-1)/2\rfloor$ while the path is one lower. At $j=2$ use the preceding nonsplitting step into the first row, which also preserves $Y\ge w$. Thus no earlier exposure is possible, by height and parity, including at the first stalled level of $A$.

The first guard or the advancing endpoint at $z+2$ must cost slack. Indeed $B$ is stationary, $C'=B'-2X\le b'+1-2m<C'_s=b'+d'-1$, $D'<0$, and $E',F'$ do not exceed their initial values on the path after the first pair. The $A$ heights lag the advancing maximum by two until $A$ stalls at $z,z+1$. Hence the site is outside all preceding forward outputs, contrary to $R(t-1)=0$. This eliminates the singleton and proves the claimed uninterrupted run of $A$.
