# A polynomial obstruction to clockwise motion

Let $P=A(x)-B(x)y+cy^2$ and $Q=G(x)+(k-bx)y+iy^2$, where $A(x)=ax^2+dx+f$, $B(x)=bx-e$ and $G$ is a polynomial of degree at most two. Assume

$$
a,b,c>0,\quad d,e,f\ge0,\quad i\le0,\quad k\le e.
$$

Suppose a positive periodic orbit of $(P,Q)$ surrounds an equilibrium $p=(p_1,p_2)$, with strictly clockwise angular velocity about $p$. For the quadratic fields in the application, this angular sign follows from Gerko's chord rotation inequality when $Q_x(p)<0$. We derive a contradiction using a polynomial that decreases strictly on the orbit.

Set

$$
r=\frac{i-b/2}{c}<0,\qquad D(x)=2ax+d-bx+k+rB(x).
$$

The affine function $D$ is negative on the entire horizontal projection of the orbit. To see this, at either extreme abscissa we have $P=0$, giving $B>0$ and $4cA\le B^2$. Hence

$$
2ax+d\le\frac{2A}{x}\le\frac{B^2}{2cx}
\le\frac{bB}{2c}\le-rB.
$$

Since $k-bx\le-B<0$, the claimed negativity holds at both ends and extends by affinity throughout the interval. In particular $D(p_1)<0$.

Write $u=x-p_1$, $v=y-p_2$, and $D(x)=D(p_1)+m u$. Define

$$
S=A(x)y-\tfrac12 B(x)y^2+\tfrac c3 y^3,
\qquad
H=S-\int_0^x[G(s)-rA(s)+p_2D(s)]\,ds
-\left(\tfrac12 D(p_1)u+\tfrac13 m u^2\right)v.
$$

The identity $S_y=P$ gives $\dot S=(S_x+Q)P$. Substituting $cy^2=P-A+By$ yields $S_x+Q=rP+G-rA+D(x)y$. Differentiating the two correction terms therefore gives

$$
\dot H=rP^2-\frac{D(p_1)+2D(x)}6\,(uQ-vP).
$$

Strict clockwise rotation means $uQ-vP<0$. The coefficient $D(p_1)+2D(x)$ is negative on the orbit, so $\dot H<0$ everywhere there. This contradicts periodicity.
