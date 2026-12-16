# From a height surplus to a lower bound on guards

Write $h_i(t)$ for the six directional heights after turn $t$, $H(t)=\sum_i h_i(t)$, and $K=|\partial C|$ for the guard count of a minimal finite containment. For any integer $a\ge1$, the implication proved here is

$$
H(u)\ge3u+a\quad\Longrightarrow\quad
K\ge4a+13+\left\lfloor\frac{a-1}{2}\right\rfloor.
$$

For example, a surplus of $11$ forces at least $62$ guards. The observation time $u$ can be arbitrary.

## A turn with two advances

This is `Speed.two_slow`. Use the cyclic order $E_1,D_2,E_3,D_1,E_2,D_3$. Write $w_i=0$ on $E$ and $w_i=1$ on $D$. The projection costs $b_i(h)$ round $h/2$ up on $E$ and down on $D$, so $h\le2b_i(h)+w_i$.

Suppose only $i,j$ advance at turn $t$. Let $J$ be the four stationary directions, $Q=\sum_{k\in J} b_k(h_k(t))$, and omit the argument $t$. The stationary directions cover all three starts. Doubled projection gives $6+2Q\le2t$, hence

$$
H(t)\le h_i+h_j+2t-3-w_i-w_j.
$$

Each advancing height is at most $t$ and has its parity. Its lag from $t$ is therefore even. We show $H(t)\le4t-6$.

The capacity bound permits adding an advancing direction $i$ to the stationary projection with charge at least $2h_i-h_k-h_l-2-2w_i$, where $k,l$ are its cyclic neighbors. For two adjacent advances, the shared corner adds $2$ to their combined charge (`Packet.pair`).

* **Nonadjacent advances.** If $h_i=t$, both neighbors are stationary and $h_k+h_l\le2Q+2(1-w_i)$. Adding $i$ gives at least $6+2Q+2t-2Q-4=2t+2$, impossible. The same applies to $j$, so both lags are at least two.
* **Adjacent advances.** The signs differ. If both heights equal $t$, their two outside neighbors $k,l$ have opposite signs and $h_k+h_l\le2Q+1$. The joint charge including the corner is at least $2t-h_k-h_l-4$. Adding this to $6+2Q$ gives at least $2t+1$, impossible. At least one lag is two or more, and $w_i+w_j=1$.

## Carrying the surplus forward

In `drive`, assume $H(t-1)\ge3(t-1)+a$ and let $d$ directions advance. For $d=0,1$, stationary projection gives $H(t)+3\le(2+d)t$, contradicting the assumed lower bound plus $d$. For $d=2$, the preceding argument gives $3t+a-1\le4t-6$, requiring $t\ge a+5$. Thus at $v=\max(u,a+4)$ we still have $H(v)\ge3v+a$.

## The final two stalls

In `two_latest`, choose each direction's first stall strictly after $v$. These exist by finiteness. Let $r\ge s$ be the two latest stall turns, including ties. Write $T$ for the sum of all six heights at their respective stalls and $X$ for the height at the stall chosen last. The last two directions advance every turn until their stalls, so

$$
T\ge H(v)+(r-1-v)+(s-1-v)\ge v+a+r+s-2.
$$

Independent stopping times on all six directions and then the first five give $T+3\le2r$ and $T-X+3\le2s$. The first forces $r-s\ge v+a+1$. The second gives

$$
X\ge v+a+1+r-s\ge2v+2a+2\ge4a+10.
$$

Finally, `height_surplus` bounds the guard count from this single height. At a common time after both observations, the costs of that direction and its two neighbors sum to at least $X$. The complementary three heights already sum to at least $a$ at turn $u$, since every height is at most $u$ then. At most two complementary costs round down, giving at least $\lceil(a-2)/2\rceil=\lfloor(a-1)/2\rfloor$ more. Including the three starts gives the claimed bound.
