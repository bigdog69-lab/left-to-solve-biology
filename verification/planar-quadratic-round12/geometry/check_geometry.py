#!/usr/bin/env python3
"""Exact, standard-library checks for the sparse quadratic charts.

By default verify both rational Songling lists and six chart branches.
With --json, emit all reaction lists, with rates given as rational strings.
The existence and location of Songling cycles is an input theorem of
Galias and Tucker (2022). No cycle counting or integration is performed here.
"""
from fractions import Fraction as F
import json
import sys

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")

ZERO = (0, 0)
X = (1, 0)
Y = (0, 1)
XX = (2, 0)
XY = (1, 1)
YY = (0, 2)
# This set is unisolvent for total degree at most two. Restricting to the
# axes gives both univariate quadratics and (1,1) fixes the XY coefficient.
GRID = (ZERO, X, Y, XX, XY, YY)


def evaluate(reactions, x, y):
    x, y = F(x), F(y)
    dx = dy = F(0)
    for (i, j), (k, ell), rate in reactions:
        flow = rate * x**i * y**j
        dx += (k-i)*flow
        dy += (ell-j)*flow
    return dx, dy


def verify(reactions, field, focus, limit=7, product_bound=3):
    assert len(reactions) <= limit
    for source, target, rate in reactions:
        assert all(type(n) is int and n >= 0 for n in source+target)
        assert sum(source) <= 2
        assert product_bound is None or sum(target) <= product_bound
        assert source != target and isinstance(rate, F) and rate > 0
    for x, y in GRID:
        assert evaluate(reactions, x, y) == field(F(x), F(y))
    assert min(focus) > 0 and evaluate(reactions, *focus) == ZERO
    return [{"reactant": source, "product": target, "rate": str(rate)}
            for source, target, rate in reactions]


def songling():
    # Galias and Tucker, Applied Mathematics and Computation 415 (2022),
    # 126691, Eq. (1) and Theorem 1. Notation as in Goel, Section 4.
    delta = F(-1, 10**13)
    eps = F(-1, 10**52)
    lam = F(-1, 10**200)
    a = F(10)
    c = 5+delta
    m = 25-8*eps+9*delta
    k = 1/m
    mixed = m*m+2*a*m-c
    s = m/mixed

    def transformed(x1, y1):
        x = x1/s-m*y1
        y = k-y1
        p = lam*x-y-a*x*x+c*x*y+y*y
        q = x*(1+x-m*y)
        return s*(-p+m*q), q

    common = [
        (ZERO, X, s*k*(1-k)),
        (X, ZERO, lam+c*k),
        (Y, XY, s*(-1+2*k+m*(lam+c*k))),
        (XY, ZERO, mixed),
        (YY, (1, 2), s*(a*m*m-c*m-1)),
    ]
    rate_x = (a+m)/s
    rate_y = 1/(s*s)
    seven = common+[(XX, (3, 0), rate_x), (XX, (2, 1), rate_y)]
    ratio = rate_x/rate_y
    j, ell = ratio.numerator, ratio.denominator
    six = common+[(XX, (2+j, ell), rate_y/ell)]
    # The original origin becomes (s,k), while (0,1) maps outside.
    assert k-1 < 0 and s*m*(k-1) < 0
    assert len(seven) == 7 and len(six) == 6
    return {
        "songling_seven": verify(seven, transformed, (s, k)),
        "songling_six": verify(six, transformed, (s, k), 6, None),
    }


def chart(branch, data):
    # Test cases in the notation of single-nest.md, equations (1)-(5).
    # These are algebra fixtures. We make no assertion that they have cycles.
    a, b, d, e, p, q, m, t, u = map(F, data)
    h = 2*a-b
    r = -q-e
    assert m > 0 and a > b and a*b*h != 0
    assert (p+d+m)**2+4*b*(q+2*e) < 0
    A = a*u*u+p*u+r+t*m
    B = 2*a*u+p
    D = b*u-m
    U = d-h*t
    W = (a-b)*t*t-d*t+e
    Z = -b*t
    assert U*u+q-t*(p+m) == 0
    assert A >= 0 and W >= 0 and u < t
    if b > 0:
        assert branch == "positive_b" and d*d < 4*(a-b)*e
        assert b*t*t+d*t == 2*e and U < 0
        s = b/(-U)
    else:
        assert t >= 0
        s = -b/abs(U) if U else (m/A if A else F(1))
        if branch == "ratio":
            assert U and A*s == m
        else:
            assert {"A": A, "W": W, "Z": Z, "U": U}[branch] == 0

    def transformed(x1, y1):
        x = u+x1/s-t*y1
        y = y1
        dx = a*x*x+d*x*y+e*y*y+p*x+q*y+r
        dy = m-m*y+b*x*y
        return s*(dx+t*dy), dy

    reactions = []

    def unit(source, axis, rate):
        if rate:
            target = list(source)
            target[axis] += 1 if rate > 0 else -1
            reactions.append((source, tuple(target), abs(rate)))

    unit(X, 0, B)
    unit(Y, 1, D)
    unit(XX, 0, a/s)
    if s*A == m:
        reactions.append((ZERO, XY, m))
    else:
        unit(ZERO, 0, s*A)
        unit(ZERO, 1, m)
    if b > 0:
        assert -U == b/s and 2*s*W == -Z
        reactions.append((XY, YY, -U))
        reactions.append((YY, X, s*W))
    else:
        assert not U or abs(U) == -b/s
        reactions.append((XY, (2 if U > 0 else (0 if U < 0 else 1), 0), -b/s))
        unit(YY, 0, s*W)
        unit(YY, 1, Z)
    return verify(reactions, transformed, (s*(t-u), F(1)))


def main():
    examples = songling()
    cases = {
        #                a   b   d   e   p          q  m         t   u
        "positive_b": ( 2,  1,  1,  1, -2,        -3, 1,        1, -1),
        "A":          (-2, -3,  1,  1, F(-5, 2),   1, F(3, 2),  1, -1),
        "W":          (-2, -3,  0, -1, -6,         3, 6,        1, -3),
        "Z":          (-2, -3,  1,  1, -6,         1, 5,        0, -1),
        "U":          (-2, -3, -1,  1, -2,         0, 2,        1,  0),
        "ratio":      ( 1, -1,  3,  4, F(-45,14), -6, F(3,14),  3, F(1,2)),
    }
    for name, data in cases.items():
        examples["fixture_"+name] = chart(name, data)
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(examples, indent=2))
    elif sys.argv[1:]:
        raise SystemExit("Usage: python check_geometry.py [--json]")
    else:
        print("PASS: exact seven- and six-reaction Songling realizations")
        print("PASS: six rational chart samples (positive b, A, W, Z, U, ratio)")
        print("Cycle count relies on Galias and Tucker (2022).")


if __name__ == "__main__":
    main()
