# Four reactions attaining three isolated positive cycles

The network in `Chemical.Four.witnessNetwork` has four distinct sources and positive rational rates. The construction uses **unrestricted product sizes**. The largest product has a 671-digit total molecular count. This is an existence proof for the original order-two model, where the size bound applies to each source. It does not settle the count for products of size at most three.

The proof uses Alex Gerko's [quadratic limit-cycle formalization](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71), in particular the [polynomial barrier checker][check] and [isolated cycles in disjoint annuli][nest]. The [Shi-type barrier certificate][song] illustrates this method. The field, perturbation and certificate below are specific to the four-reaction problem.

## Start with four monomials

Choose $X,2X,X+Y,2Y$ as sources. Ask that the two components of the $xy$ coefficient be negative, and both components at every other source be positive. A diagonal change of coordinates will allow a single $X+Y\to 0$ reaction. The remaining three rational directions can be scaled to integer reaction vectors.

Impose an equilibrium at $(1,1)$ and the linearization

$$
\begin{pmatrix}1+T&-13/10\\4/5&-1+T\end{pmatrix}.
$$

With the $y^2$ coefficients $C,F$ still free, the resulting field is

$$
\begin{aligned}
\dot x&=(1+T+C)x^2-(13/10+2C)xy+Cy^2+(3/10-T)x,\\
\dot y&=(4/5+F)x^2-(1-T+2F)xy+Fy^2+(1/5-T)x.
\end{aligned}
$$

For $C,F>0$ and $|T|<1/10$ the desired signs hold. The eigenvalues are $T\pm i/5$. In $u=y-1$ and $w=4(x-1)-5(y-1)$ the equations become

$$
\begin{aligned}
\dot u &= Tu+w/5+a u^2+buw+cw^2,\\
\dot w &=-u/5+Tw+d u^2+euw+fw^2,\\
(a,b,c)&=(F/16+5T/4,\ F/8+T/4+1/4,\ F/16+1/20),\\
(d,e,f)&=(C/4-5F/16-1/4,\ C/2-5F/8+5T/4-1/20,\ C/4-5F/16+T/4).
\end{aligned}
$$

`FourTransport.lean` verifies this affine conjugacy without changing time. In particular the two nests have the same cardinality.

## Selecting a weak focus

The following algebra explains the search. The final proof checks the chosen field directly, so no bifurcation theorem is required.

Start with $P_2=u^2+w^2$. Recursively choose homogeneous $P_j$ of degree $j$ so the derivative of $P=\sum_{j=2}^8 P_j$ has only radial terms through degree eight. In this recursion use the rotation $R=(w,-u)/5$ and the quadratic part $Q$. Reserve the contribution of $(Tu,Tw)$ for a separate exact residual check. For $3\le j\le8$ solve

$$
\nabla P_j\cdot R+\nabla P_{j-1}\cdot Q=
\begin{cases}
\gamma_j (u^2+w^2)^{j/2} & j\text{ even},\\
0 & j\text{ odd}.
\end{cases}
$$

Writing $p_i$ for the coefficient of $u^{j-i}w^i$ in $P_j$, the rotation term at index $i$ is $((j-i+1)p_{i-1}-(i+1)p_{i+1})/5$. Set $p_{-1}=0$. For even $j$ fix $p_0=0$ and solve for $\gamma_j$. For odd $j$ solve for $p_0$. In either case the extra coefficient $p_{j+1}$ must vanish, giving a single linear equation. This is the `forms` routine in `four_barrier.py`.

At $T=0$ the quartic coefficient is

$$
\gamma_4=-\frac54\big((a+c)(b+2f)-(d+f)(2a+e)\big).
$$

To set it to zero, put $(2a+e,b+2f)=k(a+c,d+f)$. Substituting $e=(k-2)a+kc$ and $b=kd+(k-2)f$ in the degree-six recurrence gives a factor $k(k-5)$ in $\gamma_6$. Choosing $k=5$ gives two linear equations for $C,F$. Their solution is $C=24/25$, $F=4/25$. Here

$$
(a,b,c,d,e,f)=\tfrac1{100}(1,27,6,-6,33,19),
\qquad
(\gamma_4,\gamma_6,\gamma_8)=(0,0,243/640000).
$$

One way to choose the initial linearization is to replace $4/5$ by $m$, $13/10$ by $(1+s)/m$ and $1/5$ in the linear $y$ equation's coefficient of $x$ by $1-m$. The frequency becomes $\sqrt{s}$. In coordinates $u=y-1$, $w=(m(x-1)-u)/\sqrt{s}$ the same $k=5$ test gives

$$
C=\frac{4ms(1-m+s)}{5((1-m)^2+s)^2},
\qquad
F=\frac{-2ms(5m^2-8m+3+3s)}{5((1-m)^2+s)^2}.
$$

Taking $m=4/5$, $s=1/25$ gives positive $C,F$ and rational canonical coordinates.

## Opening three annuli

Write $p=C-24/25$, $q=F-4/25$. For $T=0$,

$$
160\gamma_4=41p-66q+50p^2-125pq+75q^2.
$$

The direction $(-66,-41)$ cancels the linear term and gives $5625$ in the quadratic term. Since $41(-39)-66(61)=-5625$, the following choice postpones the first nonzero quartic term until order $h^3$,

$$
h=10^{-56},\quad C=24/25-66h-39h^2,\quad
F=4/25-41h+61h^2,\quad T=-16h^6.
$$

The radial coefficients, including $\gamma_2=2T$, now have respective leading terms

$$
-32h^6,\quad (37125/32)h^3,\quad -(27/128)h,\quad 243/640000.
$$

In $\sum_j\gamma_j r^j$ the adjacent terms exchange dominance at scales $r\asymp h^{3/2},h,h^{1/2}$. Choose four levels $P=t^2$ with $t=10^{-98},10^{-70},10^{-42},10^{-14}$, respectively. The signed derivative directions alternate from inward to outward to inward to outward.

Here is how the proof checks these signs without relying on the asymptotic calculation.

1. The exact transformed field has denominator $10^{336}$. The generator rounds the coefficients of $P$ and the radial terms to denominator $S=10^{360}$.
2. `witness.Good` in [Gerko's checker][check] verifies integer bounds on the weights of the forms and the coefficient residual of the full derivative, including the $jT P_j$ contribution. After multiplying by $S$, the degree-two residual is zero, each degree from three through eight has coefficient norm at most $10^{32}$, and degree nine has norm at most $10^6 S$. The norm here is the sum of the absolute values of the monomial coefficients.
3. Within the small disk used by the checker, each level lies in $0.99t\le r\le1.01t$, with $r^2=u^2+w^2$. `oval1` through `oval4` bound every signed radial term and every residual on its full interval. All four lower margins are strictly positive.
4. [`Data.lower_bound`][nest] gives a distinct isolated periodic orbit in each intervening annulus, all enclosing zero. This proves `Chemical.Four.lower3` in `FourBarrier.lean`. The Python calculation contributes no axioms to Lean.

## Realizing the network

Use physical coordinates $(x,\lambda y)$ with $\lambda=(13/10+2C)/(1-T+2F)$. For each positive coefficient pair $(A,B)$ write $A/B=n/d$ in lowest terms. Add $(n,d)$ to the source to obtain the product and use rate $B/d$. The three pairs are

| Source | $A$ | $B$ |
|---|---|---|
| $X$ | $3/10-T$ | $\lambda(1/5-T)$ |
| $2X$ | $1+T+C$ | $\lambda(4/5+F)$ |
| $2Y$ | $C/\lambda^2$ | $F/\lambda$ |

The fourth reaction is $X+Y\to 0$ at rate $1-T+2F$. `FourKinetic.lean` proves the flow identity and transfers the three cycles to the positive quadrant using the inward boundary condition. `FourSharp.lean` combines this lower bound with the universal upper bound and the three-reaction uniqueness theorem. Four reactions are necessary and sufficient to attain at least two, or at least three, isolated positive cycles. The same conclusion holds for rational rates.

## Reproducing the witness

With `four_barrier.py` alongside `FourBarrier.lean`, run the following commands. They require only the Python standard library.

```sh
python3 four_barrier.py
python3 four_barrier.py --lean > regenerated.lean
python3 four_barrier.py --network > network.json
```

The first command compares the generated Lean source with the checked file. The second emits that source. The third emits all four sources, products and rates, with each rate represented as an exact rational string. For the formal result, check `FourSharp.lean` with the accompanying Lean build instructions.

[check]: https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Barriers.lean
[nest]: https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/StarCycles.lean
[song]: https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/BarrierSong.lean
