# An early growth observation gives a longer cutoff

Let $h_i(t)$ be the six heights of the [projection argument](../geometry/projection.md), $H(t)$ their sum and $K$ the number of distinct guards in a minimum feasible enclosure. Suppose that for some $u\le a$ we have $H(u)\ge3u+a$, where $a$ is a positive integer. Then [Bridge.lean](Bridge.lean) proves

$$
K\ge6a+7+\left\lfloor\frac{a-1}{2}\right\rfloor.
$$

The time restriction matters. The [earlier estimate](amplify.md) handles observations at arbitrary times. The improved proof rules out a drop below the line $H(t)=3t+a$ through turn $2a+1$.

## Why the growth persists

Suppose $t$ is the first turn after $u$ with $H(t)<3t+a$. We have $H(t-1)\ge3(t-1)+a$, so at most two directions advance. For zero or one advance the stationary projection gives $H(t)+3\le(2+d)t$, where $d=H(t)-H(t-1)$. This contradicts $H(t)\ge3t+a-3+d$. Hence exactly two directions advance and $H(t)\ge3t+a-1$.

For **two adjacent directions**, the [last-stall argument](adjacent.md) gives $t\ge2a+3$. For **two nonadjacent directions**, the following estimates prove $2H(t)+4\le7t$.

Write $x$ for the sum of the two advancing heights, $y$ for the sum of the four stationary heights, and $Q$ for the sum of the four stationary costs $b_i$. Let $w$ count the negative signs among the two advances. The stationary projection gives $Q\le t-3$, and $y\le2Q+3-w$. Each advancing direction has two stationary neighbors. Their four heights, counted with multiplicity, sum to at most $y+t-1$ because at least three neighbors are distinct and a stationary height is at most $t-1$. In the projection on all six directions drop the nonnegative mismatch terms to get
$$
2t\ge6+2Q+2x-(y+t-1)-4-2w.
$$
Using $y\le2Q+3-w$ gives $2x\le3t+w$. With $y\le2t-3-w$ this implies the stated estimate. In particular $2(3t+a-1)+4\le7t$ forces $t\ge2a+2$. These cases give the result called `sustain`.

## The long stall and its cost

At $v=2a+1$ we now know $H(v)\ge3v+a$. Applying [the final two stalls calculation](amplify.md) at this $v$ gives a single height of at least $2v+2a+2=6a+4$. The three associated signed coordinate costs together cover this full height. The complementary triple already had height sum at least $a$ at turn $u$, and contributes at least $\lfloor(a-1)/2\rfloor$. Adding the three initial starts proves the formula.

With $a=11$ this forces $78$ guards. With $a=30$ it forces $201$. Larger tests at $a=72$ and $a=80$ give $474$ and $526$ guards. Only the $a=11$ observation is itself proved in Lean in this release. For the other observations see the [finite computations](computation/README.md).
