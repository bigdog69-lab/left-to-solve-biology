# Two lower bounds on advancing sets

Use the notation and hypotheses of [the chronology argument](chronology.md). In particular $F$ stalled at $s$, $D,E,F$ always advance after $s$ through the first drop at $t$, and $u>\max(v,w)$.

For every stall $k$ of $C$ in $[z_B,z_A)$, of which there is at least one, we have

$$
2|U_A(k)|\ge M+v-1.
$$

At $z_A$, direction $C$ advances. Let $Q$ be the common endpoint of the full capacity intervals of $C,D$ at that turn, whether burned or not. Then

$$
2|U_C(z_A)\setminus\{Q\}|\ge M+v-3.
$$

These bounds concern actual occupied sites. The two lower bounds grow with $M=H_s-4s+2s-c-f$, and in particular with the sum of the earlier delays $s-c$ and $s-f$.

**Proof.** For an active direction $J$ of sign $\sigma$ at turn $l$, the exact doubled height contribution before subtracting advancing sites is
$$
2b_J(h_J(l-1))=h_J(l)-1+\sigma(1-P(l)).
$$

For the first claim stop $F$ at $s$, $B$ at $z_B$, and $A,C,D,E$ at $k$. Enlarge the advancing sets for $D,E$ to their full intervals, counting the corner once, and retain the actual set for $A$. The doubled projection gives
$$
2k\ge A_k+B^*+d+e+(k-s)-2|U_A(k)|+
1+\sigma\big(1-P(k)-\beta+P(C_k)-r\big)+|P(C_k)-P(k)|.
$$
The last three terms combined are nonnegative since $\sigma(P(C_k)-P(k))+|P(C_k)-P(k)|\ge0$ and $|1-\beta-r|\le1$. Substituting $A_k=a+k-s$, $B^*=b+v-1$ gives the claim.

For the second claim use the same stops except that $k$ is replaced by $z_A$. Enlarge $D,E$ as before. Since $Q$ is already counted in the full interval of $D$, the remaining cost for $C$ is at most $|U_C(z_A)\setminus\{Q\}|$. Also $P(z_A)=1-\alpha$ since $u>1$. The bound becomes
$$
2z_A\ge A^*+B^*+d+e+u-2|U_C(z_A)\setminus\{Q\}|+
1+\sigma(2\alpha-\beta-r).
$$
Substitute $A^*=a+u-1$, $B^*=b+v-1$ and use $\sigma(2\alpha-\beta-r)\ge-2$. This proves the second claim.
