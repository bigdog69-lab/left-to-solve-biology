# Five reactions when product size is unrestricted

Goel’s Question 7.2 imposes a three-molecule product bound. The two witnesses here apply to a separate variant allowing larger products. Both retain two species, sources of size at most two, and positive rational rate constants.

## Example with simple coefficients

Set $\rho=1-10^{-42}$. The following list is `Chemical.Nests.Five.exampleList` in `FiveNests.lean`.

| Reaction | Rate |
| --- | --- |
| $2X\to80X+77Y$ | $\rho/162$ |
| $2Y\to46X+49Y$ | $1/(90\rho)$ |
| $X+Y\to\varnothing$ | $1$ |
| $Y\to X$ | $1/135$ |
| $\varnothing\to Y$ | $4\rho/405$ |

The resulting equations are

$$
\begin{aligned}
\dot x &= \tfrac{13\rho}{27} x^2 - xy + \tfrac{23}{45\rho} y^2 + y/135,\\
\dot y &= \tfrac{77\rho}{162} x^2 - xy + \tfrac{47}{90\rho} y^2 - y/135 +4\rho/405.
\end{aligned}
$$

The two equilibria are $(1,\rho)$ and $(5,13\rho/3)$. The largest product has 157 molecules.

## Example with at most seven molecules per product

`TinyFive.lean` gives a second list, `Chemical.Nests.TinyFive.exampleList`. For an exact specification of the rates let

$$
s=\frac{392123372007461733086148881}{6627930633837991818165032},\qquad t=12.
$$

Compute the following numbers in rational arithmetic.

$$
\begin{aligned}
a&=\frac{t}{s+t}, & c&=\frac{s}{s+t}, & g&=\frac23 a, & i&=3c,\\
k&=\frac{g(s^2-1)+i(t^2-1)-st+1}{t-1}, &
l&=1+k-g-i, & r&=\frac{1-2a}{2i-1-k}-10^{-42}.
\end{aligned}
$$

| Reaction | Rate |
| --- | --- |
| $2X\to5X+2Y$ | $a/(3r)$ |
| $2Y\to X+5Y$ | $cr$ |
| $X+Y\to\varnothing$ | $1$ |
| $Y\to\varnothing$ | $k$ |
| $\varnothing\to Y$ | $l/r$ |

The equilibria are $(1,1/r)$ and $(s,t/r)$. These five channels suffice for every product bound of at least seven.


## Verification

Both examples use the trapping argument in `Upper.md`. The barrier levels are $P=t_{\rm in}^2$ and $P=(10^{-14})^2$. The sign in the last column specifies the direction of time in which the annulus is trapping.

| Witness | Equilibrium | $t_{\rm in}$ | Time sign |
| --- | --- | --- | --- |
| `Five` | Left | $10^{-21}$ | $+1$ |
| `Five` | Right | $10^{-20}$ | $-1$ |
| `TinyFive` | Left | $10^{-22}$ | $-1$ |
| `TinyFive` | Right | $10^{-21}$ | $+1$ |

In both namespaces `exact` proves the existence of two positive isolated cycles with disjoint interiors surrounding distinct equilibria. `size`, `products`, and `rational` verify the channel count, maximum product bound and rationality. Check the generated Lean texts with Python 3.9 or newer.

```sh
python3 make-five.py --check lean/FiveNests.lean
python3 make-tiny-five.py --check lean/TinyFive.lean
```
