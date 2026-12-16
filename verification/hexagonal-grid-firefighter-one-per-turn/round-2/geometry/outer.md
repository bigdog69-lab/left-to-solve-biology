# Where the outer direction must restart

Use the notation of [the chronology argument](chronology.md) and the slack $R$ of the projection argument. Thus $F$ stalls at $s$ and $D,E,F$ then advance continuously through $t$. Also $A$ advances at $s+1$ and $t\ge s+3$ by the bounds in that argument.

Every advancing vertex of $F$ at time $t$ descends along successive forward steps from a vertex of $U_F(s+1)$. Indeed every parent must attain the preceding maximum since the height increases on every step. Call the set of ancestors at $s+1$ so obtained $I$ and put
$$
g=a+1-\min_{x\in I} A(x).
$$
This is an even nonnegative number. We prove
$$
\boxed{g\ge M+2R(t)-2\ge1.}
$$
In particular a start at the simultaneous $A,F$ corner alone is impossible. If $R(s+1)=R(s)$, the simultaneous $E,F$ corner at $s+1$ must burn and have descendants at $t$. If $R(s+3)=R(s)$, **all** of $U_F(s+2)$ and its later advancing sets through $t$ descend from that $E,F$ corner.

## The width bound

Let $Q$ be the common endpoint of the full capacity intervals of $E,F$ at $t$. Put $N=|U_F(t)\setminus\{Q\}|$. Write $p=P(t)$, $p_J=P(J_t)$ and $m(J)=|p_J-p|$. Use the exact slack identity at $t$, enlarging $D,E$ to their capacity intervals with the common corner counted once. The interval of $E$ already includes $Q$. Using the exact active height term $2b_F(F_t-1)=F_t-1-\sigma(1-p)$ gives
$$
2N\ge A_t-a+M+(B_t-b)+1+\sigma(p_A-p_B+p_C-1+p)+m(C)+2R(t).
$$
Here the linear part before subtracting $2t$ is $A_t+B_t+D_t+E_t$, and $D_t=d+t-s$, $E_t=e+t-s$.

On a forward $F$ path the height $A$ never decreases over any two successive steps. Indeed every pair consists of a step in one of the other two coordinates and a step in the coordinate of $F$ at the appropriate parity. The signed coordinate defining $A$ therefore changes by zero or increases over each pair. A remaining single step can lower $A$ by one. Thus
$$
a+1-g-|p-(1-r)|\le A(x)\le A_t-m(A)\qquad(x\in U_F(t)).
$$
Each possible value of $A(x)$ determines at most one vertex, with values spaced by two. Hence
$$
2N\le A_t-a+1+g+|p-(1-r)|-m(A).
$$
Combining these inequalities gives
$$
g\ge M+2R(t)-1+(B_t-b)+\sigma(p_A-p_B+p_C-1+p)+m(A)+m(C).
$$
The signed and mismatch terms together are at least $\sigma(3p-p_B-1)\ge-2$. To attain $-2$ one must have $p_A=p_C=p=\mathbf1_{\sigma=-1}$ and $p_B=1-p$. Both $A,C$ then stalled already at $t-1$, so $B$ advanced at $t-1$ and $B_t-b\ge1$. This proves the boxed bound.

## The zero-increment case

When $R(s+1)=R(s)$ every advancing vertex at $s+1$ lies in a forward set from $s$, by the one-step slack bound with advancing vertices. For a vertex of $U_F(s+1)$ this forces a simultaneous $A,F$ or $E,F$ maximum. To see this, its generating parent has $F=f$ and maximizes another active direction. That direction cannot be $F$ (stalled) or $C$ (opposite). If it is $A$ or $E$, its forward step reaches the corresponding maximum. If the step raises both $B,F$, it raises $A$ too. The identity $A=B+F-\sigma P$ at vertices shows this output maximizes $A$, since it already attains both updated maxima of $B,F$ and all newly burned vertices have the same parity. Likewise a step raising $D,F$ must also raise $E$ and attains its maximum by $E=D+F-\sigma P$. The boxed bound therefore forces the $E,F$ corner to belong to $I$.

The difference in $A$ between the two possible corners is
$$
a+1-(f-e-\sigma(1-r))=M+(2s-b-d-f)+1+\sigma(1-r).
$$
It is at least four. In fact $2s-b-d-f\ge B_t-b+K\ge\mathbf1_{\sigma=-1}$ by the final bound of the chronology argument, since $K$ can attain its minimum only if $B$ advances at $t-1$. Hence the two corners, if both present, are separated by at least one missing vertex of the row.

Now suppose $R(s+3)=R(s)$. If $F$ splits at $s+1$, the two corners cannot both burn by the slack charge for disconnected splitting sets. Otherwise the nonsplitting forward image consists of at most two sites at $s+2$, with the same separation. Since $F$ splits at $s+2$, both cannot burn then. The descendant of the $E,F$ corner must survive because that corner belongs to $I$. This proves the final assertion.
