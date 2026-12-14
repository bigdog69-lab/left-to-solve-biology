# Three positive limit cycles with seven bounded-product reactions

This is an exact example for the single-nest reduction. It uses a different slope and a further scaling in the chart of [Goel, Section 4](https://hexagonmath.org/pdf/2612.01344v1). The count comes from [Galias and Tucker, Theorem 1](https://www.zet.agh.edu.pl/~galias/ps/amc2022.pdf), *Applied Mathematics and Computation* 415 (2022), 126691, [DOI](https://doi.org/10.1016/j.amc.2021.126691).

Take
$$
\delta=-10^{-13},\quad \varepsilon=-10^{-52},\quad
\lambda=-10^{-200},\quad A=10,\quad c=5+\delta,\quad
M=25-8\varepsilon+9\delta .
$$
The Songling field
$$
P=\lambda x-y-Ax^2+cxy+y^2,\qquad Q=x(1+x-My)
$$
has exactly four limit cycles, three surrounding $(0,0)$ and one surrounding $(0,1)$.

Define the positive rationals
$$
k=1/M,\qquad D=M^2+2AM-c,\qquad s=M/D .
$$
Use coordinates $Y=k-y$, $X=s(x+MY)$, and reverse time. The slope $M$ makes $1+x-My=X/s$, so $\dot Y=Q=(X/s)^2-DXY$. The factor $s$ matches the two mixed coefficients, giving just one reaction for $XY$. Expansion of $\dot X=s(-P+MQ)$ yields
$$
\dot X=s k(1-k)-(\lambda+ck)X+s[-1+2k+M(\lambda+ck)]Y
+\frac{A+M}{s} X^2 -DXY+s(AM^2-cM-1)Y^2 .
$$

| Reactant | Product | Rate |
|---|---|---|
| $\varnothing$ | $X$ | $s k(1-k)$ |
| $X$ | $\varnothing$ | $\lambda+ck$ |
| $Y$ | $X+Y$ | $s[-1+2k+M(\lambda+ck)]$ |
| $X+Y$ | $\varnothing$ | $D$ |
| $2Y$ | $X+2Y$ | $s(AM^2-cM-1)$ |
| $2X$ | $3X$ | $(A+M)/s$ |
| $2X$ | $2X+Y$ | $1/s^2$ |

Each rate is positive, as follows already from $24<M<26$, $4<c<5$ and the given $\lambda$. Every reactant has degree at most two and every product has degree at most three.

The original origin maps to $(s,k)$ in the open positive quadrant. Each surrounding cycle intersects a ray from this point to infinity within the quadrant. The kinetic face signs imply that no interior trajectory can exit in finite time, by the differential inequalities in Section 3 of the accompanying proof. Periodicity puts all three cycles inside. The other equilibrium maps to $(sM(k-1),k-1)$, outside the closed quadrant. A simple closed curve inside the open quadrant cannot enclose that point, so the network has **exactly three positive limit cycles**.

If products have no degree bound, write $(A+M)s=j/\ell$ in lowest positive integer terms. Replace the two reactions from $2X$ by
$$
2X\longrightarrow (2+j)X+\ell Y
\quad\text{at rate}\quad 1/(\ell s^2).
$$
This six-reaction system has the very same field. Its last product has very large molecularity.

## Reproduction

Run `python check_geometry.py` using Python 3 with assertions enabled. Add `--json` to print the lists as integer pairs and exact rational rates. The checker verifies both mass-action fields at six points determining all coefficients of a quadratic polynomial. It also checks positivity, molecularities, the transformed equilibrium and the six algebraic branches of the general reduction on rational samples. Those samples only exercise the algebra. The cycle count for the Songling field is the cited theorem. The checker does not independently integrate or count cycles.

This example realizes the known three-cycle lower bound. It does not supply the fourth positive cycle required by the project.
