# Four reactions with three positive limit cycles

[FourSharp.lean](../lean/FourSharp.lean) defines the network as `Chemical.Four.witnessNetwork` and proves it has exactly three positive limit cycles. The channels have sources of size at most two and positive rational rates. Products are unrestricted in this model. The largest product here has a **671-digit molecule count**.

## Exact family

Set $h=10^{-56}$ and

$$
C=24/25-66h-39h^2,\qquad F=4/25-41h+61h^2,\qquad T=-16h^6.
$$

Write $B=13/10+2C$ and $D=1-T+2F$. The field in [FourFamily.lean](../lean/FourFamily.lean) is

$$
\begin{aligned}
x'&=(1+T+C)x^2-Bxy+Cy^2+(3/10-T)x,\\
y'&=(4/5+F)x^2-Dxy+Fy^2+(1/5-T)x.
\end{aligned}
$$

[The barrier construction](Barriers.md) explains the choice of parameters. [FourBarrier.lean](../lean/FourBarrier.lean) verifies four polynomial ovals with alternating signs at scales $10^{-98},10^{-70},10^{-42},10^{-14}$ in coordinates $u=y-1$, $w=4(x-1)-5(y-1)$. Gerko's barrier theorem gives three distinct isolated periodic images in the nest at the origin. [FourTransport.lean](../lean/FourTransport.lean) takes that nest to $(1,1)$, and [WeakPersistence.lean](../lean/WeakPersistence.lean) gives positivity of every cycle in it.

## Extract the network

Use physical concentrations $X=x$, $Y=\lambda y$ with $\lambda=B/D$. The mixed term becomes $(-D,-D)XY$, so take $X+Y\to\varnothing$ at rate $D$. For each other source $S$, use the row below to reduce $a/b=m/n$ to lowest terms with $m,n>0$. Take **one** reaction $S\to S+mX+nY$ at rate $b/n$. Its coefficient pair is exactly $(a,b)$.

| Source $S$ | $a$ | $b$ | Decimal digits of product size |
|---|---|---|---:|
| $X$ | $3/10-T$ | $\lambda(1/5-T)$ | 670 |
| $2X$ | $1+T+C$ | $\lambda(4/5+F)$ | 671 |
| $2Y$ | $C/\lambda^2$ | $F/\lambda$ | 447 |

[FourKinetic.lean](../lean/FourKinetic.lean) defines this list as `Chemical.Four.reactions`. The theorem `reaction_eq` verifies the change of variables, `rational` checks the rates and `realize` transfers the cycle count. [FourDigits.lean](../lean/FourDigits.lean) verifies the decimal sizes of the products in the Lean kernel.

The large counts are forced **for this field up to positive diagonal concentration scaling and constant time scaling**. Each of the four nonzero monomials needs its own source. At $X+Y$ a single reaction decreasing both species must consume exactly one of each, so the two negative coefficients must agree. This fixes the ratio of concentration scales at $B/D$. Common scaling of concentrations or time leaves each row's coefficient ratio unchanged. Every pair of positive integer increments with ratio $m/n$ is a positive integer multiple of $(m,n)$. The table uses the smallest such pair. Other four-reaction fields can have different ratios.

The following Python snippet reproduces the counts with exact arithmetic. It prints each source, product, rate and number of digits in the total product size.

```python
from fractions import Fraction as Q

h = Q(1, 10**56)
C = Q(24, 25) - 66*h - 39*h*h
F = Q(4, 25) - 41*h + 61*h*h
T = -16*h**6
D = 1 - T + 2*F
L = (Q(13, 10) + 2*C) / D
print((1, 1), (0, 0), D, 1)
for i, j, a, b in [
    (1, 0, Q(3, 10) - T, L*(Q(1, 5) - T)),
    (2, 0, 1 + T + C, L*(Q(4, 5) + F)),
    (0, 2, C / L**2, F / L),
]:
    m, n = (a / b).as_integer_ratio()
    assert (m*(b/n), n*(b/n)) == (a, b)
    print((i, j), (i + m, j + n), b/n, len(str(i + j + m + n)))
```
