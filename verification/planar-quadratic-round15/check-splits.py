#!/usr/bin/env python3
"""Independent rational checks for BarrierFive.lean and LowerSplit.lean.

Run from the package directory with Python 3.9 or newer. No generator is
imported. The checks cover the arithmetic of the witnesses. The
dynamical argument remains in the Lean proof.
"""
import re
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run this checker without -O so assertions are enabled.")

here = Path(__file__).resolve().parent / "lean"
five = (here / "BarrierFive.lean").read_text(encoding="utf8")
split = (here / "LowerSplit.lean").read_text(encoding="utf8")
w = Q(1, 10**45)
d = 1 + Q(1, 10**42)
h = 1 - w*w
v = 1 + w*d
columns = [(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)]
field = [[Q(1, 4), -1, h, 0, 0, 0],
         [Q(1, 4), -1, 2*h, 0, -h*(1+v), h*v]]


def numbers(s):
    return list(map(Q, re.findall(r"-?\d+(?:/\d+)?", s)))


def evaluate(x, y):
    return tuple(sum(k*x**i*y**j for k, (i, j) in zip(row, columns))
                 for row in field)


def network(source, count, cap):
    # Read the explicit rate syntax only. Never execute extracted text.
    rates = {"h": h, "2*h": 2*h, "h*(1+v)": h*(1+v), "h*v": h*v}
    data = source.split("def exampleList : List Reaction :=\n")[1].split("\n\n")[0]
    entries = re.findall(r"⟨\.(\w+),\((\d+),(\d+)\),([^,]+),by norm_num", data)
    assert len({row[0] for row in entries}) == 5
    assert len(entries) == count and len({row[:3] for row in entries}) == count
    assert max(int(x)+int(y) for _, x, y, _ in entries) == cap
    result = [[0]*6 for _ in range(2)]
    for tag, x, y, text in entries:
        start = (tag.count("x"), tag.count("y")) if tag != "empty" else (0, 0)
        end = (int(x), int(y))
        rate = rates[text] if text in rates else Q(text.strip("()"))
        assert rate > 0 and start != end and tag in ("empty", "x", "y", "xx", "xy", "yy")
        for j in (0, 1):
            result[j][columns.index(start)] += rate*(end[j]-start[j])
    assert result == field
    print(f"Checked {count} distinct reactions, maximum product size {cap}.")


def chart(block, center, sign, trace, det):
    x, y = center
    assert numbers(block.splitlines()[0]) == [x, y] and evaluate(x, y) == (0, 0)
    dx, dy = x/2-y, -x+2*h*y
    gy = -x+4*h*y-h*(1+v)
    assert dx+gy == w*trace and dx*(gy-dy) == w*w*det
    assert trace*sign > 0 and trace*trace < 4*det
    a, b, c, f = numbers(block.split("def basis : Mat := ")[1].splitlines()[0])
    assert a*f != b*c
    assert min(x, y) > w/100 > max(abs(a)+abs(b), abs(c)+abs(f))*Q(2, 10**14)
    args = block.split("apply trapped data system center basis ")[1].split(" valid")[0]
    clock, size, power, direction, low, inner, high, outer = numbers(args)
    assert clock == Q(1, 2**149) and (size, power, direction, low, inner, high, outer) == (Q(1, 10), 47, sign, Q(1, 10), 22, Q(1, 10), 14)

    def read(key):
        return int(re.search(r"^  "+key+r" := (-?\d+)", block, re.M)[1])
    S, J, D = read("S"), read("J"), read("D")
    assert S == 10**90 and S <= J <= 4*S and D > 0
    nu, k, B, i, j, l, m, n, o = [Q(read(key), D) for key in
                                   ("nu", "k", "B", "U₀", "U₁", "U₂", "V₀", "V₁", "V₂")]
    assert min(k, B) >= Q(1, 10) and sum(map(abs, (i, j, l, m, n, o))) <= 1000
    g = [{(1, 0): nu, (0, 1): k, (2, 0): i, (1, 1): j, (0, 2): l},
         {(1, 0): -B, (0, 1): nu, (2, 0): m, (1, 1): n, (0, 2): o}]
    # These six samples determine every polynomial of degree at most two.
    for u, z in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1)]:
        U, V = (sum(t*u**r*z**s for (r, s), t in row.items()) for row in g)
        assert evaluate(x+a*u+b*z, y+c*u+f*z) == (clock*(a*U+b*V), clock*(c*U+f*V))

    # Compute the Lie derivative of the displayed polynomial by sparse convolution.
    rho = Q(J, S)
    polynomial = {(2, 0): Q(1), (0, 2): rho}
    for degree in (3, 4):
        vals = numbers(re.search(r"\| "+str(degree)+r", j => \[([^\]]+)\]", block)[1])
        assert len(vals) == degree+1 and sum(map(abs, vals)) <= 10**(6*(degree-2))*S
        polynomial.update({(degree-r, r): t/S for r, t in enumerate(vals)})
    residual = defaultdict(Q)
    for (r, s), t in polynomial.items():
        for var, degree in enumerate((r, s)):
            if degree:
                for (p, q), val in g[var].items():
                    residual[r+p-1+var, s+q-var] += degree*t*val

    def rows(text):
        return {int(j): Q(int(k), S) for j, k in re.findall(r"\| (\d+) => (-?\d+)", text)}
    C, E = map(rows, block.split("  c := fun")[1].split("theorem valid")[0].split("  E := fun"))
    assert set(C) == {1, 2} and set(E) == {2, 3, 4, 5}
    assert Q(710, 10**45) < sign*C[1] < Q(716, 10**45)
    assert Q(122, 100) < -sign*C[2] < Q(123, 100)
    assert E[2] <= Q(2, 10**90) and E[3] <= Q(2, 10**41)
    assert E[4] <= Q(5, 10**41) and E[5] <= 317
    for key, value in {(2, 0): C[1], (0, 2): C[1]*rho,
                       (4, 0): C[2], (2, 2): 2*C[2]*rho, (0, 4): C[2]*rho*rho}.items():
        residual[key] -= value
    for degree in E:
        assert sum(abs(t) for (r, s), t in residual.items() if r+s == degree) <= E[degree]
    for power, s in ((22, sign), (14, -sign)):
        lo, hi = Q(99, 100*10**power), Q(101, 100*10**power)
        main = sum(min(s*t*lo**(2*r), s*t*hi**(2*r)) for r, t in C.items())
        assert main > sum(t*hi**r for r, t in E.items())
    print(f"Checked chart with time sign {sign:+d}, including both annular inequalities.")


assert [numbers(t) for t in five.split("def system : FourCycles.Field :=\n")[1].splitlines()[:2]] == field
assert all(row in split for row in ("def w : ℝ := 1/10^45", "def h : ℝ := 1 - w^2",
                                    "def v : ℝ := 1 + w * (1 + 1/10^42)"))
network(five, 5, 5)
network(split.split("namespace Chemical.Nests.CapFour")[1], 6, 4)
network(split.split("namespace Chemical.Nests.CapThree")[1], 7, 3)
left, right = five.split("def center : Plane := ")[1:]
p, q = (2*(1-w), Q(1)), (2*v*(1+w), v)
assert p[0]+w/100 < q[0]-w/100
chart(left, p, -1, 1-2*w-h*d, h*d)
chart(right, q, 1, h*d-(1+2*w)*v, h*d*v)
