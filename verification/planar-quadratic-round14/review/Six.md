# Six reactions with a five-molecule product bound

The product bound in Goel’s Question 7.2 is three. This example shows how the reaction count can fall when larger products are allowed.

## Exact parameters

Define the rates using the rational parameters

$$
t=\frac{3}{53}+10^{-42},\quad
C=\frac{106}{333},\quad
e=\frac{205004}{187701},\quad
l=\frac{1895148030}{3914629489}.
$$

For the equilibria use

$$
X_0=\frac{3869}{1691},\quad U=\frac{6168}{1691},\quad
b=\frac{5313}{1691},\quad a=\frac{53b}{111}.
$$

| Reaction | Rate |
| --- | --- |
| $2X\to3X$ | $1$ |
| $X+Y\to\varnothing$ | $t$ |
| $2Y\to X+4Y$ | $Ct^2$ |
| $X\to Y$ | $1$ |
| $\varnothing\to X$ | $l$ |
| $Y\to\varnothing$ | $et$ |

The mass-action field is

$$
\dot x=x^2-txy+Ct^2y^2-x+l,
\qquad
\dot y=-txy+2Ct^2y^2+x-ety.
$$

It has positive equilibria $p_\pm=(X_0\pm a,(U\pm b)/t)$.

## Verification

`Chemical.Nests.Six.exact` in `SixNests.lean` certifies two positive isolated cycles with disjoint interiors. Each lies in an open box of coordinate radius $1/100$ about the corresponding equilibrium. Both polynomial annuli use the levels $P=(10^{-21})^2$ and $P=(10^{-14})^2$ described in `Upper.md`. The left annulus traps in reversed time and the right annulus in forward time.

The theorems `size`, `products` and `rational` verify the six reactions, the size bound and rationality. Python 3.9 or newer can check the generated file with `python3 make-six.py --check lean/SixNests.lean`.
