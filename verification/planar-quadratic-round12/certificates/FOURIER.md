# Four quadratic reaction channels with three hyperbolic positive cycles

The largest product contains 15 molecules. The reactant order is at most
two, as required for S(2). This example certifies three cycles, the known
lower bound for the class. It makes no global upper-bound claim.

Run `python3.12 -S fourier15.py` with `verify.py` in the same directory.
Both programs use only Python's standard library. All sign tests are exact.

## Network and coordinates

Put $z=89965/109864$ and $s=53693/20292$.

| Reactant | Product | Rate |
|---|---|---|
| X | 3X+3Y | $11$ |
| 2X | 8X+7Y | $11z$ |
| X+Y | ∅ | $(31+75z)/s$ |
| 2Y | 9X | $(1+z)/s^2$ |

The independent checks in `rebuild` and `normalize` reconstruct the field,
verify its order and the positive equilibrium $(1,s)$, and put its linear
part into scaled rotation form. Write the original Jacobian as

$$
J=\begin{pmatrix}\mu+k&-m\\n&\mu-k\end{pmatrix}.
$$

Set $u=x-1$, $v=(m(y-s)-ku)/9$ and multiply the time variable by 9.
The new field is

$$
F=(-v,wu)+\lambda(u,v)+Q(u,v),\qquad
\lambda=\mu/9,\quad w=(mn-k^2)/81,
$$

where $Q$ is homogeneous quadratic. In polar coordinates use
$u=r c$, $v=r d$, where $c=\cos\theta$ and $d=\sin\theta$. Let
$A=cQ_1(c,d)+dQ_2(c,d)$ and $B=cQ_2(c,d)-dQ_1(c,d)$. Then

$$
\dot r=r(\lambda+(w-1)cd+rA),\qquad
\dot\theta=\omega=1+(w-1)c^2+rB.
$$

The disk $r\le 3/20$ lies in the open positive quadrant in the original
coordinates. On the punctured disk $\omega>0$, since $w\ge 1$ and the sum
of absolute coefficients in $Q$ times $3/20$ is less than one.

## Six barriers

The program constructs radial graphs $r=C(\theta)$ given by finite Fourier
series. In each row, the two mean radii are the central value minus and
plus $10^{-14}$. The graph radii vary with angle.

| Central mean | Maximum harmonic | Inner drift | Outer drift | Corrected divergence |
|---|---|---|---|---|
| 0.0374156856334582 | 38 | negative | positive | positive |
| 0.0723792551123691 | 48 | positive | negative | negative |
| 0.1253696267835355 | 62 | negative | positive | positive |

For each graph the transverse drift is

$$
E_C=C(\lambda+(w-1)cd+CA)-C'(1+(w-1)c^2+CB).
$$

This is the derivative of $r-C(\theta)$ on the graph. In each pair, the
same real trigonometric polynomial $W$ with zero mean is used for both
corrected-divergence checks. The expression is

$$
D(r,\theta)=\operatorname{div}F+W(\theta)\omega
=2\lambda+r(\operatorname{div}Q)(c,d)+W(\theta)(1+(w-1)c^2+rB).
$$

Here the divergence is in Cartesian coordinates $(u,v)$. The program tests
$D$ at both graphs and its dependence on $r$ is affine. Thus its sign
holds throughout the intervening annulus. The absolute margins verified
are greater than $10^{-25}$ for the drift and $10^{-11}$ for $D$. The six
graphs in order are positive, each strictly above its predecessor, and
each lies within the disk.

For reproducibility, `curve` and `correction` specify the candidate Fourier
coefficients by finite rounded integer iterations. They aim to cancel the
nonconstant harmonics of $E_C$ and $D$, respectively. Their convergence is
irrelevant to the proof. The program starts its checks with the resulting
rational polynomials and uses full Laurent convolutions. In particular, no
harmonic is discarded in a sign check. For a conjugate-symmetric polynomial
$P=\sum_j p_j e^{ij\theta}$ the lower bound used is

$$
P(\theta)\ge p_0-\sum_{j\ne0}
   (|\operatorname{Re}p_j|+|\operatorname{Im}p_j|).
$$

## Existence, isolation and stability

The first and third annuli trap in reverse time and the second traps in
forward time. On each compact annulus the angular speed is bounded away
from zero. The one-turn return map in the trapping time direction is a
continuous self-map of a closed radial interval taking its endpoints
strictly inside. Hence a periodic orbit exists. Since $W$ has zero mean,
it has a periodic primitive and the integral of $W\omega$ along any
periodic orbit vanishes. The transverse multiplier in forward time is
$\exp(\int\operatorname{div}F\,dt)=\exp(\int D\,dt)$. The strict signs
therefore give three hyperbolic cycles, repelling, attracting, repelling
from inside out.

In fact each annulus contains exactly one periodic orbit. The return map
is increasing by uniqueness, so every periodic point is fixed. In the
trapping time direction every fixed point has multiplier strictly below
one, so the displacement crosses zero downwards there. Two such crossings
would require another zero without this property. The argument is local
to the three annuli and does not count orbits elsewhere.
