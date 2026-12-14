"""Recheck the eight boxes in the three-reaction proof from scratch.

An integer polynomial in c,y,v is a dict from a triple of exponents.
For each leaf we substitute z=(a+b*t)/(d*(1+t)) for each variable,
clear positive denominators and test all monomial coefficients.
The substitutions cover the interiors. Continuity covers the faces.
"""
from itertools import product
from math import comb
from collections import defaultdict
from functools import lru_cache


class Poly(dict):
    def __add__(self, other):
        R = Poly(self)
        for k, b in as_poly(other).items():
            R[k] = R.get(k, 0) + b
        return R

    def __mul__(self, other):
        R = Poly()
        for (i, j, k), a in self.items():
            for (l, m, n), b in as_poly(other).items():
                e = (i+l, j+m, k+n)
                R[e] = R.get(e, 0) + a*b
        return R

    def __pow__(self, n):
        R = as_poly(1)
        for _ in range(n):
            R = R*self
        return R

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other

    __rmul__ = __mul__
    __radd__ = __add__


def as_poly(x):
    return x if isinstance(x, Poly) else Poly({(0, 0, 0): x})


c, y, v = [Poly({k: 1}) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
N = (1-c)*(1-y+c*v) + 2*c**2
D = 1-c-2*y*v
H = y*D-N
P = (1-c)*y**3*(1-v)**3*(1+c*v)**2*N**2 - (5+3*c)*v*(c+y)**3*(1-y)**2*D*H


@lru_cache(None)
def line(a, b, d, n, i):
    """Coefficients of (a+b*t)^i * (d+d*t)^(n-i)."""
    out = [0]*(n+1)
    for j, k in product(range(i+1), range(n-i+1)):
        out[j+k] += comb(i, j)*a**(i-j)*b**j*comb(n-i, k)*d**(n-i)
    return out


def verify(poly, box, degrees):
    if any(any(k > e for k, e in zip(ix, degrees)) for ix in poly):
        raise ValueError("degree mismatch")
    for axis in range(3):
        result = defaultdict(int)
        for m, coeff in poly.items():
            row = line(*box[axis], degrees[axis], m[axis])
            for j, r in enumerate(row):
                result[m[:axis]+(j,)+m[axis+1:]] += coeff*r
        poly = result
    if min(poly.values()) < 0:
        raise ArithmeticError((box, min(poly.values())))
    return len(poly)


USE_P = {'0', '100', '110', '111000', '11101'}
USE_H = {'101', '111001', '1111'}


def cover(box=((0, 1, 2), (1, 2, 2), (0, 1, 2)), path=''):
    if path in USE_P:
        print(path, 'P >= 0', verify(P, box, (7, 8, 7)))
        return 1
    if path in USE_H:
        print(path, 'H <= 0', verify((-1)*H, box, (2, 2, 1)))
        return 1
    if len(path) >= 6:
        raise ValueError('uncovered box')
    i = len(path) % 3
    a, b, d = box[i]
    intervals = [(2*a, a+b, 2*d), (a+b, 2*b, 2*d)]
    return sum(cover(box[:i]+(J,)+box[i+1:], path+str(k))
               for k, J in enumerate(intervals))


if __name__ == '__main__':
    if cover() != 8:
        raise ArithmeticError("wrong number of leaves")
    print("All eight boxes verified.")
