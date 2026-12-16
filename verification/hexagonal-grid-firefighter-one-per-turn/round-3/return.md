# The first return to four times the clock

Use the [projection theorem](../geometry/projection.md) and [slack estimate](../geometry/front-slack.md). The argument permits earlier turns with three advances. Tracking the sum of all six heights gives the time needed for the delayed paths in the [layer argument](layers.md).

Use the notation of the projection and [chronology](../round-2/geometry/chronology.md) notes. Let $t$ be the first **positive** turn with $H(t)\le4t$, where $H$ is the sum of the six heights. Such a turn exists in every finite containment. Then $H(t)=4t$, and the advances at $t$ are a consecutive triple $D,E,F$. Reflect so that $F$ has the latest preceding stall, at $s$. Write $a,b,c,d,e,f$ for the heights at $s$ and set
$$
\lambda=H(s)-4s,\qquad M=\lambda+2s-c-f,\qquad G=2s-b-d-f .
$$
Use $u,v,w$ for the first stall delays of $A,B,C$ after $s$, and $\epsilon=\mathbf1_{\sigma=-1}$ for the sign of $A,C,E$. Let $n_J(x)$ count the stalls of $J$ in $(s,x]$. We will show
$$
\begin{aligned}
G&\ge 1+\epsilon+(B_t-b)+2R(t-1),\\
M&\ge3,\qquad u>\max(v,w),\\
n_C(t)&=\lambda+(A_t-a)+(B_t-b) .
\end{aligned}
$$

## The direction pattern through the return

Every newly burned vertex at turn $j>0$ has a neighbor that first burned at $j-1$. An older burning neighbor would have exposed it sooner, and protection is permanent. Tracing these parents shows that a fresh burn has the parity of its turn. A guard also has the parity of its first exposure time. Turn one has at least five advances since at least two distinct first neighbors burn. At each later turn through $t$, the preceding height sum is at least four times the preceding clock plus one. Thus with $k$ advances the new sum is at least four times the new clock plus $k-3$. The table of the projection note excludes $k\le2$ and the alternating triple. At $t$ this also forces exactly three advances and $H(t)=4t$.

Inductively, at every turn through $t$ all opposite widths are at least the clock and every triple of advances is consecutive. Indeed, the mixed-triple argument of the projection note uses only the current sum bound $H\ge4$ times the clock, earlier sums strictly above four times the clock, and the opposite width bound at earlier times. Hence it applies at the current turn. A consecutive triple increases every opposite width by one. With at least four advances a first width failure would require exactly four advances, so the current sum is at least four times the clock plus one and the opposite-width argument of that note applies.

At least one of $D,E,F$ stalled previously. Otherwise $D_t=F_t=t$ and the final consecutive estimate of the projection note forces $B$ to have stayed at its first-turn minimum. Go back to the first simultaneous stall of $A,B,C$ after the start. Applying the same estimate there forces $A,C$ already to have stalled one turn earlier, contradicting this first choice or the five advances on turn one. Hence $s$ exists.

## A stronger terminal charge

Put $p=t\bmod2$, $p_J=J_t\bmod2$ for $J=A,B,C$. Then $p_A+p_B+p_C\equiv p\pmod2$ because $H(t)=4t$ and $D_t,E_t,F_t$ have parity $p$. The consecutive estimate with slack gives
$$
2s\ge B_t+d+f+K+2R(t),\qquad
K=1-\sigma+\sigma(p_A-p_B+p_C)+|p_A-p|+|p_C-p|.
$$
The value $K=\epsilon-1$ would require $p_A=p_C=p=\epsilon$ and $p_B=1-p$, contradicting the parity sum. The value $K=\epsilon$ would require $p_A=p_B=p_C=p=\epsilon$. In this case all three stalled at $t-1$ too, since they stalled at $t$ and a fresh burn at $t-1$ has the other parity. Hence $D,E,F$ all advanced at $t-1$ and $s<t-1$. The consecutive estimate at $t-1$ has identical $A,B,C$ heights, $D,F$ each one lower and the new correction $K+2$ because of both mismatches. This proves the claimed bound on $G$ in all cases.

The quantity $R$ is nonnegative and nondecreasing by the slack estimate. In particular the displayed bound on $G$ permits the same use of a constant $1+\epsilon$ even if we discard slack entirely.

The chronology argument now goes through with a stronger final consecutive inequality. Its exclusion of a latest stall of $E$ uses only the earlier width and height sum bounds and the current projection. After reflection take $F$ as latest. In the proof of the stall order, use $1+\epsilon$ in place of $K$ in the final bound. If $v$ were largest, inequality (2) there would imply $0\ge u+w-1+L$, impossible. The tie $u=w>v$ is excluded by (1) there. The remaining calculation with $y=s+\max(u,v)$ gives
$$
n_C(y)\ge \min(u,v)-1+(1+\epsilon)+L'+B_t-B_y\ge\min(u,v)
$$
because $L'\ge-\epsilon$. Hence $u>\max(v,w)$. The three chosen stalls in inequality (1) of that note need no assumption on additional triple stalls.


## The time available after a restart

Write $i=z_A$. As in the [chronology calculation](../round-2/geometry/chronology.md), $M\ge3$ follows from $H(s)\ge4s+1$, $c\le s$, and $f\le s-2$. The last inequality holds because $F$ stalled at $s$ and its height has the parity of $s$ by the advance at $s+1$. Choose $k$ to be the last stall of $C$ strictly before $i$. The order and stall count just proved give $z_B\le k<i$. Applying (1) of the chronology calculation at the three stalls $i,z_B,k$ gives
$$
 i-k\ge M+v-2\ge2.
$$
Applying it with all three stops at $t$ gives $n_A(t)\ge M+B_t-b$, so $t\ge i+2$. The [occupied width argument](../round-2/geometry/widths.md) uses exactly these stopping choices and the active rows just obtained. Both of its inequalities therefore hold here.

Finally $D,E,F$ account for $3(t-s)$ of the height increase after $s$. Since $H(t)=4t$, we have the exact identity
$$
 t-s=\lambda+(A_t-a)+(B_t-b)+(C_t-c).
$$
Consequently
$$
 n_C(t)-n_C(k)\ge \lambda+i-k-1+(B_t-b),
$$
using $A_t-a\ge i-s-1$ and $n_C(k)\le k-s$. This is the benefit of waiting for the first return.
