# When the two advancing directions are adjacent

This is the argument for `adjacent_delay`. Write $H(t)=\sum_x h_x(t)$ for the sum of the six directional heights. Suppose $u\le a$, $t>u$ and $H(r)\ge3r+a$ for $u\le r<t$. If exactly two directions advance at turn $t$ and they are adjacent, then **$t\ge2a+3$**.

## The corner estimate

Write the directions in cyclic order $k,i,j,l,p,q$, with $i,j$ advancing. In this section all heights are taken at $t$. Let $J=\{k,l,p,q\}$ and $Q=\sum_{x\in J}b_x(h_x)$. Write $\epsilon_x=1$ if $h_x$ and $t$ have different parities, and zero otherwise. The doubled projection starts at six. The two active capacity charges together contribute at least

$$
h_i+h_j-h_k-h_l-6+\epsilon_k+\epsilon_l.
$$

The shared corner adds two. Combining this with the stationary charge $2Q$ gives

$$
2t\ge h_i+h_j-h_k-h_l+2+2Q+\epsilon_k+\epsilon_l.
$$

The pair $p,q$ has opposite signs, so doubling its two rounded costs loses at most one unit. The pair $k,l$ also has opposite signs. It can lose a unit only if the negative height is odd and the positive height even. In that case $\epsilon_k+\epsilon_l\ge1$. We obtain

$$
2t\ge H(t)-h_k(t)-h_l(t)+1.
$$

## The last stall

Let $m$ be the earliest index in $[u,t-1]$ such that both $i,j$ advance on every turn from $m+1$ through $t$. Each gains $t-m$. The heights of $p,q$ never decrease, and $h_k(m),h_l(m)\le m$. Thus

$$
2t\ge H(m)-2m+2(t-m)+1\ge 2t+a-m+1.
$$

Hence $m\ge a+1>u$. One of the two advancing directions, say $i$, stalled at $m$.

Now apply independent stopping times to five directions. Stop $i$ at $m$, stop the four members of $J$ at $t$, and omit $j$. The five heights at these stalls sum to $H(t)-h_j(t)-(t-m)$. The three starts and at most three rounding losses give

$$
2t\ge H(t)-h_j(t)-(t-m)+3.
$$

Exactly two directions advanced at $t$, so $H(t)\ge3(t-1)+a+2$. With $h_j(t)\le t$ this gives $2t\ge t+a+m+2$, hence $t\ge2a+3$.
