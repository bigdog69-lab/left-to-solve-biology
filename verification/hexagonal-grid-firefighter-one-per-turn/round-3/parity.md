# Reduction to terminal parity cases using the bound on C

Let $t$ be the first positive turn with $H(t)\le4t$. By the [first-return argument](return.md) $H(t)=4t$ and the advancing triple at $t$ is consecutive. Use the adjusted coordinates in the [C-row bound](layers.md) and its notation with $i=z_A$ and $k$ the last stall of $C$ before $i$. The chronology and spacing give $k\ge z_B>s$ and $i-k\ge2$ using $M\ge3$.

Write $P(x)=x\bmod2$ for adjusted height parity. Write $\lambda=H(s)-4s\ge1$, $\rho=b+d-c\ge0$, $r=p_s$, $\alpha=P(A_i)=1-p_i$, $\beta=P(B^*)$, and $\delta=B_t-b$. Here $\chi=p_{k+1}$ is the allowance for omitting the restart split. The signs in the adjusted orientation are positive for $A,C,E$ and negative for $B,D,F$. All-six projection formulas remain valid in these heights. In the reversed orientation the adjusted half-height terms for $B,E$ differ from their original versions by opposite units and all other terms are unchanged.

From $C=B+D-p$ at vertices, $\rho=0$ forces $D=d$ at a site of parity zero, hence $r=0$. Since $a,d,e,f$ have parity $r$ by their advances on $s+1$,

$$
 \lambda+\rho=a+2b+2d+e+f-4s\equiv r\pmod2,\qquad
 \lambda+\rho\ge r+2.
$$

At a terminal horizon $T=t$ or $T=t-1$ with $A,B,C$ stalled and $D,E,F$ advancing the final capacity bound including both corners gives

$$
 2s\ge B_t+d+f+2R(T)+K_T,
 \quad
 K_T=P(A_T)-P(B_T)+P(C_T)+|P(A_T)-p_T|+|P(C_T)-p_T|.
$$

The quantity $K_T+P(B_t)$ is an even nonnegative integer, since $P(H)+|P(H)-p_T|$ is $p_T$ or $2-p_T$ for each of $H=A_T,C_T$. The occurrence of $B_t$ is legitimate since $B$ stalls at $t$. Also, using the independent stops $F$ at $s$, $B$ at $z_B$, and $A,C,D,E$ at $i$, with the $D,E$ full intervals and actual $C$ away from their union, gives

$$
 2V_i\ge M+B^*-b+2\alpha-\beta-r,\qquad
 M=a+b+d+e-2s=\lambda+\rho+2s-b-d-f .
$$

Combine both inequalities with the layer bound for $T$. After canceling $2R(T)$,

$$
 0\ge \lambda+\rho-r+2(B^*-b)+2\alpha-2\beta+2R(k)+K_T+P(B_t)-2\chi. \tag{4}
$$

The first-return identity gives

$$
 n_C(t)=\lambda+(A_t-a)+\delta,
 \qquad
 n_C(t)-n_C(k)\ge \lambda+i-k-1+\delta.
$$

By omitting a possible splitting step at $l=k+1$ the count satisfies $2N\le i-k-1$. Consequently choose $T=t$ in (4). If $K_t+P(B_t)=0$, all of $A_t,B_t,C_t$ have parity zero (use $H(t)=4t$), hence they already stalled at $t-1$. One can then instead take $T=t-1$ whenever $n_C(t-1)-n_C(k)\ge2N+1$. With $\chi=1$ this always holds, since $2N\le i-k-2$ when $p_l=1$.

When $\chi=0$, (4) requires $K_t+P(B_t)=0$ and $B^*=b$ odd. Thus $\delta\ge1$ and the stronger penultimate horizon is available, contradicting (4).


When $\chi=1$, we may always choose a horizon with $K_T+P(B_t)\ge2$. All inequalities used to obtain (4) must be tight. In particular
$$
 \lambda+\rho=r+2,\quad R(k)=0,\quad
 B^*=b\text{ odd},\quad \alpha=0,\quad K_T+P(B_t)=2.
$$
The lower bound on $V_i$ was obtained by enlarging $D,E$ to their full intervals, counting their common endpoint once, then adding at most $V_i$ sites of $C$. If the common $D,E$ endpoint were absent from the burn at $i$, this union would lose another site. Indeed that point belongs to the union of the two full intervals. An absent point there cannot be supplied by any of the actual rows. This would strengthen the lower bound by two. **Thus the simultaneous $D,E$ maximum burns at $i$.** Also $R(s+1)=0$ since $k\ge s+1$.

## Three possibilities

Let $b_0=P(b)=1$ and $c_0=P(c)$. At a vertex realizing $c$ the identity $C=B+D-p$ and parity give
$$
 \rho\ge c_0+|b_0-c_0|+|r-c_0|.
$$
Also $\lambda\equiv b_0+c_0\pmod 2$. With $\lambda\ge1$ and $\lambda+\rho=r+2$, substitution of the four pairs $(c_0,r)$ gives exactly the following possibilities.

| Case | $\lambda$ | $\rho$ | $b_0$ | $c_0$ | $r$ |
| --- | --- | --- | --- | --- | --- |
| I | 1 | 1 | 1 | 0 | 0 |
| II | 1 | 2 | 1 | 0 | 1 |
| III | 2 | 1 | 1 | 1 | 1 |

The [Lean arithmetic proof](Parity.lean) formalizes this classification with the geometric estimates as inputs. Its symbols $\eta,g,e$ here denote $\lambda,K_T+P(B_t),\chi$ respectively. The [case argument](cases.md) uses primes to distinguish adjusted heights from the original ones.
