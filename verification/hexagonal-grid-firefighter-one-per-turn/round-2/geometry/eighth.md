# The equality case of the spacing bound

We strengthen [the two delays](spacing.md) to $t-s\ge9$. This argument uses [the exclusion of the minimum](minimum.md), the [chronology argument](chronology.md), and the first [width bound](widths.md).

Assume $t-s=8$. Write $L_*$ for the correction in (1) of the chronology argument with $i=z_A,j=z_B,k=z_C$, and $L_t$ for that correction when $i=j=k=t$. We have
$$
8\ge u+n_A(t)-1\ge w+v+2M-3+L_*+(B_t-b)+L_t\ge8.
$$
The last step uses $M\ge4$ and $(B_t-b)+L_t\ge1$. Thus $M=4$, $v=w=1$, $L_*=0$, $u=4$ and $n_A(t)=5$. In particular $A$ never advances after $s+3$. Put $\epsilon=\mathbf1_{\sigma=-1}$. The condition $L_*=0$ forces $P(A^*)=P(C^*)=\epsilon$ and $P(B^*)=r=1-\epsilon$. Since $P(t)=r$, the correction $L_t$ cannot vanish. Thus $B_t=b$, so $B$ stays fixed. Also $|z_A-k|\ge M+v-2=3$ for each stall $k$ of $C$ after $s$, so $C$ restarts at $s+2$. It advances through $t-1$ because both $A,B$ stall from $z_A$ onward.

Here $P(c)=1-r$, so $c\le s-1$. From $M=4$ we get $c=s-1$, $f=s-2$ and $H_s=4s+1$. Thus $F$ stalls at $s-1,s$, $C$ stalls at $s$, and all of $A,B,D,E$ advance at $s$. In particular $s\ge2$. Put $\kappa=b+d-s$. The site realizing $C=s-1$ at $s-1$ satisfies
$$
s-1\le b-1+d-1-\sigma(1-r),
$$
so $\kappa\ge1+\sigma(1-r)=r$. The final correction $K$ of the chronology argument equals $1+\epsilon$ because $P(A_t)=P(C_t)=\epsilon$ and $P(B_t)=P(t)=r$. The final bound with slack gives $\kappa+K+2R(t)\le2$. Therefore $\kappa=r$, $R(t)=0$, and all inequalities just used are equalities.

We record the corner consequences.

* At $s-1$ the site realizing $C=s-1$ has $D=d-1$, by equality in the preceding site bound.
* Both the $D,E$ and $E,F$ corners must be present at $t$. A missing corner would decrease the union of the three full capacity intervals by another site, contradicting equality. Tracing parents through the continuous advances gives a common $D,E$ maximizing site at $s-1$ and a common $E,F$ maximizing site at $s$.
* On any restart, every new site attains a maximum in at least one advancing neighboring direction. Indeed zero slack forces it to come from a preceding forward output. If the source is two positions away, the common-step identity in [the preceding proof](minimum.md) forces the intervening direction to advance and the site attains its maximum. When only one neighbor advances, its common corner is therefore the entire restarting set.

Put $Y=b+e-s$. Then $1\le Y\le3$, since $A,D$ and $B,E$ all advance at $s$ and $a+d+b+e=2s+4$. We have $e-d=Y-r$ and $P(Y)=r$. As $b,d$ are positive with parity $r$, $b+d=s+r$ excludes $s=2$.

The other stall alongside $F$ at $s-1$ must be one of $A,B,D,E$. We consider each in turn.

**Direction A.** At $s$ the only possible restart site is the common $A,B$ corner. At most one of the two forward steps for $A$ can burn at $s+1$, since one raises $B$. This contradicts the width bound $2|U_A(s+1)|\ge M+v-1=4$.

**Direction E.** The only possible restart site at $s$ is the $D,E$ corner. Since the $E,F$ corner must also occur there, $e=d+f-\sigma r$, giving $f=Y$ and $s=Y+2$. But $e\le s-2$ since $E$ stalled at $s-1$ and restarted at $s$. Hence $b=s+Y-e\ge s$, giving $d\le r$. This is impossible since $D$ advanced at $s-1,s$.

**Direction D.** Its only restart site at $s$ is the $D,E$ corner, where $C=d-e-\sigma r=-Y$ since $D=C+E+\sigma r$. At $s+2$ direction $C$ can restart only at the $C,D$ corner since $B$ is stationary. The parent must maximize $D$ at $s+1$ and attain $C=s-1$ there. Every such $D$ site descends from the sole restart site at $s$, so $s-1\le1-Y\le0$, impossible.

**Direction B.** Its restart at $s$ forces it also to have stalled at $s-2$ by parity. Here $s\ge4$, since if $s=3$ we have $r=1$ and $B$ has negative sign, so cannot stall on turn one. At $s-2$ both $C,F$ advance. One of $A,D,E$ stalls then, restarting at $s-1$.

* A restart of $A$ is impossible since $B,F$ both stall at $s-1$.
* For a restart of $D$, both the $C,D$ and $D,E$ corners would have to occur at $s-1$, by the recorded corner consequences. These would be the only sites. The full interval of $D$ there has
$$
\tfrac12\big(2+(s-1)+(e-1)-(d-1)+\sigma(1-r)\big)=\tfrac12(s+Y)\ge3
$$
sites since $s\ge4$ and $s+Y$ is even. The two endpoints would be disconnected on a splitting step, contradicting zero slack.
* A restart of $E$ could only be at the $D,E$ corner, where $F=e-d+\sigma(1-r)=Y-1$. Since $E,F$ must have a common maximizing site at $s$, we get $s-2=f\le Y$. But $b,e\le s-2$ give $Y\le s-4$.

All cases contradict the proposed equality. Thus $t-s\ge9$.
