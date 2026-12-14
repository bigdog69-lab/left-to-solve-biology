#!/usr/bin/env python3
"""Five channels, reactants <= 2 and products <= 3.

Use the companion verify.py from the same directory or from ../base/.
The two independently checked claims are three hyperbolic cycles at
rational rates and an order-three weak focus at algebraic rates.
"""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here if (here / 'verify.py').is_file() else here.parent / 'base'))
from verify import Q, check, certify, expand


def rates(h, A, mu):
    u = (A/h + 2*A + h + 2*mu)/h
    D = 1 - A/h - u*h
    return u, D


def bounded_network():
    h = Q(5129, 13434)
    A = h * Q(100237415, 678881579)
    mu = -Q(1, 4748006160350919214080)
    u, D = rates(h, A, mu)
    network = [
        ((0, 0), (1, 1), A),
        ((1, 0), (2, 0), D),
        ((1, 1), (0, 2), Q(1)),
        ((2, 0), (3, 0), u),
        ((0, 2), (0, 1), A+h),
    ]
    check(all(sum(dst) <= 3 for src, dst, rate in network), "product degrees")
    return network, (h, Q(1))


# The algebraic focus is determined by a root of J in (381/1000,382/1000).
# Use the quotient by J, with no need to presume irreducibility. Each
# denominator is verified to be a unit by multiplication in that quotient.
J = (9, -6, -40, -5, -42, 36)


def quintic(x):
    return sum(c*x**i for i, c in enumerate(J))


class K:
    """Rational polynomials modulo J, represented in increasing powers."""

    def __init__(self, x):
        if isinstance(x, K):
            self.c = x.c
        elif isinstance(x, tuple):
            check(len(x) == 5, "residue length")
            self.c = tuple(map(Q, x))
        else:
            self.c = (Q(x),) + (Q(0),)*4

    def __eq__(self, x):
        return self.c == K(x).c

    def __neg__(self):
        return K(tuple(-a for a in self.c))

    def __add__(self, x):
        return K(tuple(a+b for a, b in zip(self.c, K(x).c)))

    __radd__ = __add__

    def __mul__(self, x):
        c = [Q(0)]*9
        for i, a in enumerate(self.c):
            for j, b in enumerate(K(x).c):
                c[i+j] += a*b
        for i in range(8, 4, -1):
            q = c[i]/J[5]
            for j in range(6):
                c[i-5+j] -= q*J[j]
        check(all(v == 0 for v in c[5:]), "polynomial reduction")
        return K(tuple(c[:5]))

    __rmul__ = __mul__

    def inverse(self):
        basis = [K(tuple(int(i == j) for i in range(5))) for j in range(5)]
        columns = [(self*e).c for e in basis] + [K(1).c]
        rows = [list(row) for row in zip(*columns)]
        for j in range(5):
            p = next(i for i in range(j, 5) if rows[i][j])
            rows[p], rows[j] = rows[j], rows[p]
            rows[j] = [v/rows[j][j] for v in rows[j]]
            for i in range(5):
                if i != j:
                    z = rows[i][j]
                    rows[i] = [a-z*b for a, b in zip(rows[i], rows[j])]
        result = K(tuple(row[-1] for row in rows))
        check(self*result == 1, "unit in the quotient")
        return result


class Jet:
    """Value and the two independent partial derivatives in h and A."""

    def __init__(self, v, dh=0, da=0):
        if isinstance(v, Jet):
            self.v, self.dh, self.da = v.v, v.dh, v.da
        else:
            self.v, self.dh, self.da = K(v), K(dh), K(da)

    def __eq__(self, x):
        y = Jet(x)
        return self.v == y.v and self.dh == y.dh and self.da == y.da

    def __neg__(self):
        return Jet(-self.v, -self.dh, -self.da)

    def __add__(self, x):
        y = Jet(x)
        return Jet(self.v+y.v, self.dh+y.dh, self.da+y.da)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-Jet(x))

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        y = Jet(x)
        return Jet(self.v*y.v, self.v*y.dh+self.dh*y.v,
                   self.v*y.da+self.da*y.v)

    __rmul__ = __mul__

    def __truediv__(self, x):
        y = Jet(x)
        inv = y.v.inverse()
        return self * Jet(inv, -y.dh*inv*inv, -y.da*inv*inv)

    def __rtruediv__(self, x):
        return Jet(x)/self

    def __pow__(self, n):
        check(type(n) is int and n >= 0, "jet exponent")
        result = Jet(1)
        for _ in range(n):
            result *= self
        return result


def order_three():
    lo, hi = Q(381, 1000), Q(382, 1000)
    check(quintic(lo) > 0 > quintic(hi), "real root")
    # For h in [lo,hi] bound the positive numerator and denominator separately.
    Alo = lo**2*(1-hi)*(3*lo+2)/(9*hi**3+4*hi+3)
    Ahi = hi**2*(1-lo)*(3*hi+2)/(9*lo**3+4*lo+3)
    check(0 < Alo < Ahi, "inflow")
    check(1-2*Ahi/lo-2*Ahi-hi > 0, "linear rate")
    check(lo-(2*Ahi+hi)**2 > 0, "elliptic linearization")
    h = Jet(K((0, 1, 0, 0, 0)), 1, 0)
    check(quintic(h).v == 0, "root identity")
    Av = (h**2*(1-h)*(3*h+2)/(9*h**3+4*h+3)).v
    # A is varied independently. The formula above only fixes its base value.
    A = Jet(Av, 0, 1)
    u, D = rates(h, A, 0)
    k = 2*A+h
    w = h-k*k
    check(u*h-A/h == k and D-1+2*u*h == k, "trace zero")
    # Coordinates xi = x-h, eta = h*(y-1)-k*xi, with no time rescaling.
    # The quadratic terms in the original components, expressed in xi,eta.
    b = -(A+h)
    first = [u-k/h, -1/h, Jet(0)]
    second = [k/h+b*(k/h)**2, 1/h+2*b*k/h**2, b/h**2]
    q = first, [h*g-k*f for f, g in zip(first, second)]
    _, (v4, v6, v8) = expand(q, w, 8, False)
    check(v4.v == 0 and v6.v == 0, "lower focal quantities")
    v8.v.inverse()
    det = v4.dh*v6.da + (-(v4.da*v6.dh))
    det.inverse()
    print("PASS: order-three weak focus with independent trace and focal parameters")


if __name__ == "__main__":
    certify(*bounded_network(), Q(1, 3), Q(1, 10**7), Q(11, 10000), strict=False)
    order_three()
