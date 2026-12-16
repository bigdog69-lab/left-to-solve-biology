# Two separate delays after the last outer stall

Use the notation of [the chronology argument](chronology.md). At a first turn $t$ with fewer than four active directions, suppose $A,B,C$ stall and $D,E,F$ rise. By reflection let $F$ stall at the last turn $s<t$ at which any of $D,E,F$ stalls. Write $a,b,c,d,e,f$ for the heights at $s$, $r=s\bmod 2$, and $\sigma$ for the sign of $A,C,E$. All of $D,E,F$ rise on every turn from $s+1$ through $t$.

Recall that $z_A,z_B,z_C$ are the respective first stalls strictly after $s$, that $A^*,B^*,C^*$ are the heights at those stalls, and that $u=z_A-s$, $v=z_B-s$, $w=z_C-s$. We use $u>\max(v,w)$, allowing $v=w$, and the bound for three chosen stalls from the chronology argument. In particular $M=H_s-4s+2s-c-f\ge3$.

## A run through the first stall of A

Take $i=z_A$, $j=z_B$, and any stall $k$ of $C$ in $(s,t]$. Here $T=\max(z_A,k)$, $n_A(i)=1$ and $B_j=b+v-1$, so
$$
|z_A-k|\ge M+v-2+L\ge v+1.
$$
This excludes a tie at $z_A$ even for a later stall of $C$. Since $z_C<z_A$ and $C$ stalls at $t$, there are nearest stalls $k_-<z_A<k_+$ on both sides. Throughout the interval strictly between these stalls, $C$ advances. The right stall $k_+$ follows an advance, so $P(C_{k_+})\ne P(k_+)$ and $L\ge1$. Consequently the run includes at least
$$
k_+-k_--1\ge 2M+2v-4\ge4
$$
consecutive advances. At the first stall $k=z_C$, the formula $C^*=c+w-1$ gives a mismatch if $w>1$ or if $C$ advanced at $s$. We retain the universal bound $u\ge w+M+v-2$.

## Through the final turn

Take $i=j=k=t$. Then
$$
n_A(t)\ge M+(B_t-b)\ge3+(B_t-b).
$$
Of these stalls at most $B_t-b$ coincide with an advance of $B$. At least $M-1$ turns strictly before $t$ therefore have $A,B$ both stalled and $C$ advancing, since three stalls are impossible before $t$. These turns all lie in $[z_A,t)$.

Counting from the first stall of $A$ inclusive gives $t-z_A+1\ge n_A(t)$. Combining both delays yields
$$
t-s\ge w+v+2M-3+(B_t-b)\ge w+v+3+(B_t-b)\ge5.
$$
The last inequality uses $v,w\ge1$ and $B_t\ge b$.

## Parity improves the uniform minima

In fact the consecutive run of $C$ has length at least **six** and $t-s\ge8$.

First, in (1) of the chronology argument with $i=j=k=t$, the correction $L_t$ satisfies
$$
(B_t-b)+L_t\ge1.
$$
If $L_t=0$, the signed sum of bits must equal $-2$ and the mismatch must vanish. Thus $P(A_t)=P(C_t)=P(t)=\mathbf1_{\sigma=-1}$ and $P(B_t)=1-P(t)$. Both $A,C$ already stalled at $t-1$ since their heights then had parity $P(t)$. Hence $B$ advanced at $t-1$, giving $B_t>b$ since $t\ge s+5$.

If $M\ge4$, the run bound above gives at least six advances, while $n_A(t)\ge M+1$ gives $t-s\ge w+v+2M-2\ge8$.

Suppose $M=3$. Then $H_s=4s+1$, $c=s$ and $f=s-2$. Direction $C$ advanced at $s$. Also $A$ advances at $s+1$ since $u>1$, and $D,E,F$ advance there as well. Thus all heights at $s$ except possibly $b$ have parity $r$. The odd sum $H_s$ forces $P(b)=1-r$, so $B$ cannot rise at $s+1$ and $v=1$. For $i=z_A$, $j=z_B$, one now has $P(B_j)+r=1$. This gives
$$
L\ge 1+|P(C_k)-P(k)|
$$
at every stall $k$ of $C$. In particular $L\ge2$ at $k_+$ and at $z_C$, since each follows a $C$ advance. The run therefore has at least $2(M+v-2)+1+2-1=6$ advances. Also $u\ge w+M+v\ge5$ and $n_A(t)\ge M+1=4$, giving $t-s\ge8$.

These delays are necessary conditions. They do not rule out a long interval after $s$.
