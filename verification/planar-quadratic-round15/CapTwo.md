# Products of size at most two exclude every positive limit cycle

The theorem `PlanarOrderTwo.two_cap_empty` in `NoCycleTwo.lean` gives the empty set of positive limit cycles for every list of channels with both molecularity bounds at most two. It holds for arbitrary positive real rates and any number of reactions. A limit cycle is an isolated periodic orbit. This conclusion permits periodic orbits in a continuous family around a center.

## The multiplier

Write the vector field as

$$
F=(P,Q),\qquad
P=a x^2-bxy+c y^2+d x+e y+f,\qquad
Q=g x^2-jxy+i y^2+h x+k y+\ell .
$$

Kinetics gives $c,e,f,g,h,\ell\ge0$. A reaction with reactant $2X$ has at most two copies of $X$ in the product and therefore contributes a nonpositive increment to the coefficient $a$. Likewise $i\le0$ for the second equation. This is `two_cap_coeff` in `SearchTwo.lean`.

On $x,y>0$ the classical Dulac multiplier $1/(xy)$ satisfies

$$
\operatorname{div}\!\left(\frac F{xy}\right)
=\frac a y+\frac i x
-\frac{cy^2+ey+f}{x^2 y}
-\frac{gx^2+hx+\ell}{xy^2}\le0 .
$$

The proof below handles the possibility of equality everywhere. It also proves the stronger coefficient-level result `Chemical.Nests.no_cycle_squares`, which imposes no sign or magnitude restrictions on $b,d,j,k$.

## Why the return argument applies

The earlier `Chemical.Three.dulac` applies when $g=0$, or when $c=0$ after swapping the coordinates. Otherwise take $v=(1-s,s)$ for $0\le s\le1$. The function $\det(v,F_2(v))$, where $F_2$ is the homogeneous quadratic part, changes from $g>0$ to $-c<0$. Thus it vanishes for some $0<s<1$.

Set $\lambda=s/(1-s)$ and introduce sheared coordinates $u=x$, $v=y-\lambda x$. In these coordinates the horizontal direction is radial, meaning the coefficient of $u^2$ in the second equation vanishes. The open positive quadrant becomes

$$
\mathcal W=\{(u,v):u>0,\ v+\lambda u>0\}.
$$

This wedge contains the entire rightward horizontal ray from each of its points. In particular every horizontal chord joining two orbit points remains in the wedge.

Reverse time, writing $G$ for the resulting field in sheared coordinates. Both changes preserve the isolation of periodic orbits and the property of surrounding an equilibrium. The time reversal changes the sign of the modified divergence, so for $w(u,v)=u(v+\lambda u)$,

$$
\operatorname{div}G\ \ge\ \frac{d}{dt}\log w
$$

along each trajectory in the wedge.

Suppose an isolated periodic orbit surrounds the mark $m$. Gerko's quadratic orbit theory supplies this mark, which lies in the wedge by positivity in the original coordinates. In the radial direction, Gerko's punctured-disk return theorem supplies a first return from $m+(\rho,0)$ to $m+(T(\rho),0)$ for $0<\rho\le\rho_*$, where $T(\rho_*)=\rho_*$ at the orbit. The arcs lie in the union of horizontal chords, so the logarithmic inequality is valid on them.

Normal velocity on the section is a nonzero constant times $\rho$. The derivative formula for the return map therefore gives

$$
T'(\rho)T(\rho)
=\rho \exp\!\left(\int_{\rm arc}\operatorname{div}G\,dt\right)
\ge \rho\frac{w(m+(T(\rho),0))}{w(m+(\rho,0))}.
$$

Define $W(\rho)=\int_0^\rho s/w(m+(s,0))\,ds$ on $\rho\ge0$. Then $W$ is strictly increasing and $W(T(\rho))-W(\rho)$ is nondecreasing. This difference is zero at the outer endpoint. It is bounded below by $W(0)-W(\rho)$, which tends to zero at the inner endpoint. Consequently it vanishes everywhere. All radii on the section are fixed. The resulting distinct periodic orbits meet every neighborhood of the original orbit, contradicting isolation.

The formal proof in `WedgeFlux.lean` uses only rightward closure of the region, continuity and positivity of the weight, and the integrated inequality. `NoCycleTwo.lean` supplies these hypotheses and transfers the conclusion to the raw reaction list.
