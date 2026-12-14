"""Exact certificate for the eight boxes in three-reactions.md.

Python 3.9+, SymPy and NumPy. Arrays use object dtype for arbitrary-precision
integers. No sampling, floating point, solvers or downloaded inputs are used.
"""
from math import comb, lcm
import numpy as np
import sympy as s

c, y, v = s.symbols("c y v")
N = (1-c)*(1-y+c*v) + 2*c**2
D = 1-c-2*y*v
H = y*D-N
P = ((1-c)*y**3*(1-v)**3*(1+c*v)**2*N**2
     - (5+3*c)*v*(c+y)**3*(1-y)**2*D*H)


def apply_axis(table, matrix, axis):
    """Apply an integer change of basis along one tensor axis."""
    return np.moveaxis(np.tensordot(matrix, table, axes=(1, axis)), 0, axis)


def bernstein(polynomial):
    """Return tensor Bernstein coefficients up to a positive common scale."""
    unit = s.Poly(polynomial.subs({c:c/2, y:(1+y)/2, v:v/2}), c, y, v)
    degrees = unit.degree_list()
    denominator, integral = unit.clear_denoms()
    assert denominator > 0
    table = np.zeros(tuple(n+1 for n in degrees), dtype=object)
    for powers, coefficient in integral.terms():
        assert coefficient.is_integer
        table[powers] = int(coefficient)
    for axis, n in enumerate(degrees):
        scale = lcm(*(comb(n, k) for k in range(n+1)))
        matrix = np.array([[comb(j,k)*scale//comb(n,k) for k in range(n+1)]
                           for j in range(n+1)], dtype=object)
        table = apply_axis(table, matrix, axis)
    return table


def half(table, axis, bit):
    """de Casteljau subdivision at the midpoint, scaled by 2**n."""
    n = table.shape[axis]-1
    matrix = np.array([[comb(j,k)*2**(n-j) for k in range(n+1)]
                       for j in range(n+1)], dtype=object)
    if bit == "1":
        matrix = matrix[::-1, ::-1]
    return apply_axis(table, matrix, axis)


def check(path, bound, excluded):
    if bound.min() >= 0:
        print(path, "P >= 0")
        return 1
    if excluded.max() <= 0:
        print(path, "yD-N <= 0")
        return 1
    if len(path) >= 6:
        raise ArithmeticError("Certificate failed for box " + path)
    axis = len(path) % 3
    return sum(check(path+bit, half(bound, axis, bit), half(excluded, axis, bit))
               for bit in ("0", "1"))


if __name__ == "__main__":
    leaves = check("", bernstein(P), bernstein(H))
    if leaves != 8:
        raise ArithmeticError("Unexpected leaf count")
    print("Verified 8 boxes.")
