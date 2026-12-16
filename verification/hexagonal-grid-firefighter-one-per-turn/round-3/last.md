# The last restart of D and E cannot belong to D

Use adjusted coordinates throughout, dropping the primes of [the case argument](cases.md). Thus $A,B,C$ have been lowered by $\epsilon$ and $D,E,F$ raised by $\epsilon$ from their original heights, where $\epsilon$ is zero or one. New sites on turn $j$ have parity $p_j=(j+\epsilon)\bmod2$. Write $a,b,c,d,e,f$ for the adjusted heights at $s$.

Suppose the terminal equalities of case I or case III hold. We use $b$ odd, $c=b+d-1$, $R(s+1)=0$, the common $D,E$ corner at $i=z_A$, and uninterrupted advances of $D,E$ after $s$ through $i$. In case I $p_s=0$. In case III $p_s=1$ and we assume $B$ stalled at $s$.

Suppose at least one of $D,E$ has a stall through $s$, and let $q$ be the latest such turn. Then **$D$ did not stall at $q$**, even in a tie.

Indeed $B$ stalled at $s$ in both cases, in case I by parity. Also $F$ stalled at $s$. Only $A$ could join those stalls, since all triple stalls through $s$ are consecutive. Hence $q<s$. In case III $B$ also stalled at $s-1$ by parity. So did $F$ since it stalled at $s$ before advancing at $s+1$. Thus $q\le s-2$ in case III.

For $q\le j\le s$ we have
$$
 D_j=d-(s-j),\qquad C_j\ge c-(s-j)=b+D_j-1 .
$$
At a site with parity $p$, the identity $C=B+D-p$ holds. Odd $b$ and $D_j$ of parity $p_j$ give
$$
 C\le b-(1-p)+D_j-|p-p_j|-p=b+D_j-1-|p-p_j| .
$$
Consequently $C_j=b+D_j-1$ and a maximizer simultaneously attains $D_j$. In particular $C$ advances on every turn from $q+1$ through $s$, and the $C,D$ corner occurs on every such turn. The $D,E$ corner occurs there too by tracing parents back from $i$ along simultaneous advances.

Assume $D$ stalled at $q$. Since $R(q+1)=0$ the restarted $D$ row consists only of corners with advancing neighboring directions, as in the zero-slack restart observation. Thus at $q+1$ its only sites are the $C,D$ and $D,E$ corners. Let $v$ be the first adjusted even turn at or after $q+1$. The bounds on $q$ show $v\le s$. If $v=q+2$, the step to $v$ is nonsplitting for $D$, so the same two corners are the only possible sites at $v$ as well.

The full $D$ interval at $v$ has
$$
 1+(C_v+E_v-D_v)/2=(1+b+E_v)/2
$$
sites. By opposite widths $b+E_v\ge B_v+E_v\ge v$. Moreover $b+E_v$ is odd. Hence if $v\ge4$ this interval has at least three sites. Since $D$ splits at $v$, its disconnected endpoints would force $R(v+1)\ge1$.

For the small case, $q\ge2$ since a first-turn stall cannot be followed immediately by an advance by parity. Thus $v<4$ requires $v=3$, $q=2$, $\epsilon=1$. In the original heights $D$ is a positive direction, stalled at turns one and two before advancing on three. So the different original positive direction $B$ advanced at turn one and has height at least two at $s$ since its adjusted height is odd. In particular $b\ge1$. The original negative direction $E$ advanced on turns one and three, hence also on turn two by parity. Thus $E_v=4$ after adjustment. This again gives $b+E_v\ge5$, the same contradiction to $R(v+1)=0$.


## The case with no earlier stall of D or E

If $q=0$ in the case argument, $D$ advances from the start. So does $A$ by that argument. Thus $a=s-\epsilon$ and $d=s+\epsilon$. At the stall $k$ of $C$ preceding $i$, the new $A$ row lies in $p_k-B_k\le 2Y\le f-a$ since $F$ and $A$ advance together from $s+1$ through $k$. Each $Y$ specifies one vertex of this row. Thus
$$
 2|U_A(k)|\le 2+f-a+B_k-p_k
 \le 2+f+d+B_t-2s\le 2 .
$$
The last inequality uses the strengthened terminal bound, which in adjusted heights says $2s\ge B_t+d+f+1+2R(t-1)$. This contradicts $2|U_A(k)|\ge M+v-1\ge3$, using $v=z_B-s$ here.

## The last stall of E

It remains that $q>0$, $E$ stalled at $q$ and $D$ advanced. Put $h=s-q$, $r=p_s$, and $X_0=a+d-s$. Since $A,D$ both rise on all $h$ subsequent turns through $s$, the opposite width at $q$ gives $X_0\ge h$.

Stop $E$ at $q$ and all other directions at $s$. At $s$ the active rows are $A,C,D,E$ and $B,F$ are stalled. In the doubled projection the stationary terms are $b-1$, $f-r$, $e-h+p_q$. The active terms used are
$$
 2a-b-f-2+(1-r),\qquad
 2c-b-d-2+(1-r),\qquad 2d-c-e-4.
$$
Add the initial six and two for the $C,D$ corner. Using $c=b+d-1$ gives
$$
 2s\ge2a+c+d-b-h+1-3r+p_q
      =2s+2X_0-h-3r+p_q .
$$
Thus $h\le 3r-p_q$. This forces Case III, $r=1$. We already have $h\ge2$ since $B,F$ stalled on $s-1,s$. If $h=2$ or $3$ the bound forces $X_0=h$. Hence $A$ stalled at $q$, since otherwise the rise of both $A,D$ at $q$ would give $A_q+D_q\ge q+1$.

* For $h=2$, $A$ would restart at $s-1$ when both its neighbors $B,F$ stall. This is impossible with $R(s)=0$.
* For $h=3$, $p_q=0$ and $D_q$ is even. Since $D$ rose at $q$, $D_{q-1}=D_q-1$ is odd. We have $C_{q-1}\ge C_q-1=b+D_{q-1}-1$. The same odd-$b$ calculation as above forces $B_{q-1}=b$. Thus $B$ stalled at $q$, leaving the three nonconsecutive stalls $A,B,E$. This is impossible by the [first-return argument](return.md).

This exhausts the cases. No positive first return to $H(t)\le4t$ can occur.
