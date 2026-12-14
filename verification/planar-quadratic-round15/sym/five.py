"""Verify the polynomial coefficient bounds in Five.md. Python 3, no dependencies."""
from fractions import Fraction as R
from collections import defaultdict


class Poly(dict):
    """Polynomial in u, z, mu with rational coefficients."""
    def __add__(self, b):
        out = defaultdict(R, self)
        for key, coeff in poly(b).items():
            out[key] += coeff
        return Poly((k, c) for k, c in out.items() if c)

    __radd__ = __add__

    def __mul__(self, b):
        out = defaultdict(R)
        for k, c in self.items():
            for l, d in poly(b).items():
                out[tuple(i+j for i, j in zip(k, l))] += c*d
        return Poly((k, c) for k, c in out.items() if c)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __pow__(self, n):
        return poly(1) if n == 0 else self * self**(n-1)

    def diff(self, axis):
        return Poly((tuple(n-(i == axis) for i, n in enumerate(k)), k[axis]*c)
                    for k, c in self.items() if k[axis])


def poly(b):
    return b if isinstance(b, Poly) else Poly({(0, 0, 0): R(b)})


def check(name, h, degree, weight, tolerance=R(1,20)):
    eps = R(1,10**5)
    size = R(0)
    for (i,j,m), c in h.items():
        n, w = i+j, i+j+2*m
        if n < degree or w < weight:
            raise ValueError((name, n, w, c))
        size += abs(c)*2**(n-degree)*eps**(w-weight)
    if size >= tolerance:
        raise ValueError((name, size))
    print(f"{name}: bound < {tolerance} (exact rational test)")


def equal(a, b):
    if a-b:
        raise ValueError(a-b)


u, z, mu = (Poly({k: R(1)}) for k in [(1,0,0), (0,1,0), (0,0,1)])
w, d = R(1,1000)*mu, 1+mu
h, v = 1-w**2, 1+w*d
X, Y = u, z
x, y = 2*(1+w*(X+Y)), 1+w*Y
P = R(1,4)*x**2-x*y+h*y**2
Q = R(1,4)*x**2-x*y+2*h*y**2-h*(1+v)*y+h*v


def field(X,Y):
    a = X**2-(1+w*Y)**2
    V = a+h*Y*(Y-d)
    return R(1,2)*a-V, V


U,V = field(X,Y)
equal(P,2*w**2*(U+V))
equal(Q,w**2*V)
H = u**2+z**2
E = (H+mu*(u*z-u**2)-R(5,3)*u**3+3*u**2*z+R(8,3)*z**3
     -R(5,4)*u**4-R(41,8)*u**3*z-3*u**2*z**2-R(7,8)*u*z**3)
phi = 2*u-3*z-2*u**2-R(1,4)*u*z


def verify(X,Y):
    U,V = field(X,Y)
    W = -U-V

    def lie(h):
        return U*h.diff(0)+W*h.diff(1)

    check("energy", E-H, 2, 2, R(1,1000))
    check("radial", u*E.diff(0)+z*E.diff(1)-2*H, 2, 2, R(1,1000))
    check("angular", u*W-z*U-H, 2, 2, R(1,1000))
    check("energy rate", lie(E)+mu*H-R(7,8)*H**2, 2, 4)
    check("divergence", U.diff(0)+W.diff(1)-lie(phi)+mu-R(7,4)*H, 0, 2)


print("First equilibrium, forward time")
verify(-1+u,-u-z)
print("Second equilibrium, reversed time")
verify(v-u,d+u+z)
