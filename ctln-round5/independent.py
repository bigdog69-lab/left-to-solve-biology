"""Independent exact audit of jaykobdetar's nine-neuron CTLN example.

Source: https://github.com/lefttosolve-bio/left-to-solve-biology/pull/54
Run with python3 -I independent.py in an environment with SymPy 1.14.0.
The Lean proofs do not depend on this script.
"""
from itertools import combinations

from sympy import Matrix, Poly, Rational as Q, Symbol, eye, factor, gcd_list, ones


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Input sets indexed from zero. Entry j in row i denotes a missing arc j -> i.
missing = [{5, 7}, {3, 4}, {1, 5, 8}, {7}, {6, 8}, {1, 7}, {1, 3}, {4, 8}, {1, 3}]
n = len(missing)
vertices = range(n)
assert all(i not in missing[i] for i in vertices)
assert sum(map(len, missing)) == 18
masks = [sum(1 << j for j in row) for row in missing]
assert masks == [160, 24, 290, 128, 320, 130, 10, 272, 10]

eps, delta = Q(1, 4), Q(1, 2)
assert delta > 0 and 0 < eps < delta / (1 + delta)
W = Matrix(n, n, lambda i, j: 0 if i == j else -1 - delta if j in missing[i] else -1 + eps)
J = W - eye(n)
A = -4 * J
drive = ones(n, 1)
x = (-J).inv() * drive
assert all(xi > 0 for xi in x) and x == W * x + drive
assert list(1729 * x) == [232, 88, 400, 280, 124, 16, 196, 340, 196]
print("N missing arcs", sum(map(len, missing)))
print("N active", n, "x * 1729", list(1729 * x), "min", min(x))
print("A=4(I-W)")
print(A)
print("detA", A.det(method="berkowitz"), "det(I-W)", (-J).det(method="berkowitz"))

z = Symbol("z")
p = Poly((z * eye(n) - 4 * J).det(method="berkowitz"), z)
print("det(zI+A)", p.as_expr(), "factorization", factor(p.as_expr()))
assert p.all_coeffs() == [1, 36, 90, 678, 1314, 2988, 4593, 4113, 3546, 1729]


def coeff(k):
    """Coefficient k in descending order with zero padding."""
    return p.nth(n - k) if 0 <= k <= n else 0


# All leading Hurwitz minors via the division-free Berkowitz algorithm.
H = Matrix(n, n, lambda i, j: coeff(1 + 2 * j - i))
minors = [H[:k, :k].det(method="berkowitz") for k in range(1, n + 1)]
assert min(minors) > 0
print("Leading Hurwitz minors", minors)

# Schur recursion after the substitution z -> (z-1)/(z+1).
# Each root in the open left half-plane maps inside the unit disk.
q = Poly(sum(a * (z - 1)**(n - i) * (z + 1)**i for i, a in enumerate(p.all_coeffs())), z)
assert q.degree() == n and p.eval(1) > 0
while q.degree():
    c = q.all_coeffs()
    assert abs(c[0]) > abs(c[-1])
    u = [c[0] * a - c[-1] * b for a, b in zip(c, c[::-1])]
    assert u[-1] == 0
    common = gcd_list(u[:-1])
    q = Poly.from_list([a // common for a in u[:-1]], z)
print("Schur checks passed")

# Scale the drive column by four just as for the other columns.
principal = replacements = 0
for k in range(1, n + 1):
    for subset in combinations(vertices, k):
        M = A.extract(subset, subset)
        assert M.det(method="domain-ge") % 3 == 1
        principal += 1
        for j in range(k):
            C = M.copy()
            C[:, j] = 4 * ones(k, 1)
            assert C.det(method="domain-ge") % 3 == 1
            replacements += 1
assert (principal, replacements) == (511, 2304)
print("Verified", principal, "principal determinants and", replacements,
      "Cramer determinants, each 1 mod 3")
