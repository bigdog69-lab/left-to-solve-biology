# The last restart must be on the outside

Use the notation and projection theorem of the independent stopping times note. At the first turn $t$ with fewer than four directions advancing, suppose $A,B,C$ stall and $D,E,F$ advance. Write $\sigma$ for the sign of $A,C,E$. Some direction in $D,E,F$ has stalled previously. Let $s$ be the last such turn, so all three advance from $s+1$ to $t$. **Then $E$ did not stall at $s$, including in a tie.**

Suppose it did. Write $a,b,c,d,e,f$ for the six heights at $s$, $r=s\bmod 2$, and $p=t\bmod 2$. Since $E$ rises at $s+1$, $e$ has parity $r$ and hence $e\le s-2$. The earlier bounds give $H_s\ge4s+1$ and $c+f\ge s$.

For $J=A,B,C$, let $z_J$ be its first stall strictly after $s$, and let $J^*$ be its height then. Thus $J^*=J_s+z_J-s-1$. Write $x\le y$ for the two earliest times in this list, counting ties.

Choose one of the two cases below, using reflection to exchange $A,C$ and $D,F$ when needed.

**Case 1. The first two stalls are $A,C$.** Apply the projection to these two directions at their first stalls and $E$ at $s$. All have the same sign, so the initial union has size three. Thus $2y\ge A^*+C^*+e+3$. The final consecutive bound gives $2s\ge B_t+d+f-1$ because $D,F$ grew at every intervening turn. Also $B_t\ge b+y-s-1$. Adding gives

$$
2y+2s\ge H_s+(x-s)+2(y-s)-1\ge 2y+2s+(x-s),
$$

which is impossible.

**Case 2. The first two stalls are $A,B$.** At the final turn stop all directions except $E$, which is stopped at $s$. The only active terms at $t$ are $D,F$ in this choice. The bound simplifies to

$$
2s\ge B_t+2d+2f-e+K,\qquad
K\ge -2\sigma+\sigma(r+2p-p_B),
$$

where $p_B=B_t\bmod2$. Indeed, the two mismatches at $A,C$ each raise the signed parity of that neighbor to at least $\sigma p$.

For a second bound stop $A,B$ at $z_A,z_B$, $E$ at $s$, and $C$ at $y$. Put $w=y-s$. We claim

$$
2y\ge A^*+B^*+e+2(c+w)-B_y-(d+w)+L,
\qquad
L=3+\sigma+\sigma(p_{A^*}-p_{B^*}+r),
$$

with $p_{J^*}=J^*\bmod2$. When $C$ advances at $y$ this follows directly from its active term, dropping the nonnegative mismatch. When it stalls then, $C_y=c+w-1$ and its stalled term exceeds or equals the active expression used here, since the difference is

$$
B_y+d-c+2-\sigma+\sigma(C_y\bmod2)
\ge -\mathbf1_{\sigma=-1}+2-\sigma+\sigma(C_y\bmod2)\ge0 .
$$

Here $c\le b+d+\mathbf1_{\sigma=-1}$ by the height identity.

Now $K+L\ge-1$. Indeed $K+L\ge3-\sigma+\sigma(2r+2p-p_B+p_{A^*}-p_{B^*})$, which is at least zero for positive $\sigma$ and at least $-1$ for negative $\sigma$. Add the two bounds and use $B_t\ge B_y$. This gives

$$
\begin{aligned}
2s+2y
&\ge H_s+(c+f-e)+(x-s)+2w-2+K+L\\
&\ge 4s+1+2+1+2w-2-1=2s+2y+1,
\end{aligned}
$$

again impossible. This excludes $E$ as a latest stall. It leaves open the case of a latest stall at $D$ or $F$.

## Order of the next three stalls

By reflection suppose $F$ stalls at $s$. We now show that

$$
z_A>\max(z_B,z_C).
$$

Thus the direction beside the restarted outer direction is the last to stall among the three. In particular $D,F$ cannot tie as the latest stalls, since applying the same conclusion with $D$ in place of $F$ would require $z_C>z_A$.

Keep the notation above, and put $u=z_A-s$, $v=z_B-s$, $w=z_C-s$. The final consecutive bound is

$$
2s\ge B_t+d+f+K,\qquad
K=1-\sigma+\sigma(p_A-p_B+p_C)+|p_A-p|+|p_C-p|.
$$

Here unstarred height parities refer to the final turn. Let $\epsilon=\mathbf1_{\sigma=-1}$. Then $K\ge \epsilon-1$ and $K\ne\epsilon$. To see the latter assertion, for $\sigma=1$ the only way to have $K=0$ would be $p=p_A=p_B=p_C=0$. For $\sigma=-1$ the only way to have $K=1$ would be $p=p_A=p_B=p_C=1$. In either event all three directions already stalled at $t-1$. In the minimum case $K=\epsilon-1$, one has $p_A=p_C=p=\epsilon$ and $p_B=1-\epsilon$, so $A,C$ stalled and $B$ advanced at $t-1$.

We will use a bound for arbitrary stalls, as well as for the first ones. Define
$$
M=a+b+d+e-2s=H_s-4s+2s-c-f\ge3 .
$$
Indeed $H_s\ge4s+1$, $c\le s$ and $f\le s-2$ since $F$ stalled at $s$ and advances at $s+1$.

Choose any stalls of $A,B,C$ at turns $i,j,k$ in $(s,t]$, allowing ties, and put $T=\max(i,j,k)$. Stop $A,B,C$ at those turns, $F$ at $s$, and both $D,E$ at $k$. The latter two are active and give a corner saving. Writing $P(X)=X\bmod 2$, this gives
$$
2T\ge A_i+B_j+d+e+(k-s)+L,\qquad
L=2+\sigma\big(P(A_i)-P(B_j)+P(C_k)-r\big)+|P(C_k)-P(k)|\ge0 .
$$
Indeed the initial six cancels the two active constants, the corner adds two, and the only possible mismatch of the active terms is at $C$. The linear terms from $D,E$ sum to $D_k+E_k-C_k-F_k$, where $D_k=d+k-s$, $E_k=e+k-s$, $F_k=f+k-s$. Adding back $C_k$ and $f$ gives $d+e+k-s$.

Let $n_A(i)$ count the stalls of $A$ in $(s,i]$. Substituting $A_i=a+i-s-n_A(i)$ yields
$$
n_A(i)+(T-i)+(T-k)\ge M+(B_j-b)+L . \tag{1}
$$
Taking $i=j=k=t$ gives $t-s\ge n_A(t)\ge 3+(B_t-b)\ge v+2$. In particular $z_B<t$.

Write $\alpha,\beta,\gamma$ for the parities of $A^*,B^*,C^*$. Take $i=z_A$, $j=z_B$, $k=z_C$ in the projection bound above. Add the final bound, use $b+d-c\ge-\epsilon$ and $H_s\ge4s+1$, and substitute the formulas for $A^*,B^*$. This gives
$$
2\max(u,v,w)\ge u+2v+w-2-\epsilon+K+L+(B_t-B^*) . \tag{2}
$$

**If $v$ is largest, including a tie**, then $K+(B_t-B^*)\ge\epsilon$. Indeed if $K=\epsilon-1$, then $B$ advances at $t-1$, so $z_B<t-1$ and $B_t>B^*$. Thus (2) implies $0\ge u+w-2+L$. Equality requires $u=w=1$ and $L=0$. The latter requires $\alpha=\gamma\ne r$, so $A,C$ both stalled at $s$ along with $F$, impossible.

**If $w=u>v$**, then (1) at the same three first stalls gives $1\ge M$, impossible.

**In all remaining cases**, put $y=s+\max(u,v)$. We have $w\ne\max(u,v)$ by the two cases just excluded. Also $C$ is active at $y$. Indeed if $y=z_B\ge z_A$, then $w>v$ by the first exclusion, so $C$ has not stalled since $s$. If $y=z_A>z_B$, a stall of $C$ there contradicts (1) with $i=k=y$ and $j=z_B$.

Write $n_C(y)$ for the number of stalls of $C$ in $(s,y]$, so $C_y=c+y-s-n_C(y)$. We show $n_C(y)\ge\min(u,v)$. Stop $A,B$ at their first stalls, $F$ at $s$ and $C,D,E$ at $y$. All three advance at $y$, so both corners count. Their sum gives

$$
2y\ge A^*+B^*+c+e+(y-s)-n_C(y)-B_y+L',
\quad
L'=1+\sigma+\sigma(\alpha-\beta-r)+|(B_y\bmod2)-(y\bmod2)|.
$$

Adding the final bound gives

$$
n_C(y)\ge \min(u,v)-1+K+L'+(B_t-B_y).
$$

Suppose $n_C(y)\le\min(u,v)-1$. Since $L'\ge-\epsilon$, this requires $K=\epsilon-1$. Consequently $C$ stalled at $t-1$, forcing $y<t-1$, and $B$ advanced at $t-1$, forcing $B_t-B_y\ge1$. The only remaining possibility is equality throughout, so $L'=-\epsilon$ and $B_t-B_y=1$. The minimum for $L'$ requires $\beta=r=1-\epsilon$, $\alpha=\epsilon$, and $B_y\equiv y\pmod2$. If $y=z_B$ and $v>1$, then $B$ advanced at $y-1$ and stalled at $y$, giving the wrong parity for $B_y$. If $y=z_B$ and $v=1$, then $B_y$ has parity $\beta=r$, again the wrong parity. Thus $u>v$, so $u>1$. Since $\alpha\ne r$ and $\alpha\equiv s+u-1\pmod2$, $u$ is even. Now $y=s+u$ has parity $r$, as do $B_y$ and $B_t$. This contradicts their difference of one.

Thus $n_C(y)\ge\min(u,v)\ge1$, excluding $w>\max(u,v)$. This leaves only $u>\max(v,w)$, with the stronger conclusion
$$
n_C(z_A)\ge v .
$$
In particular $C$ has a stall in $[z_B,z_A)$ since only $v-1$ earlier turns were available after $s$. These conditions do not establish existence or impossibility of such a play.
