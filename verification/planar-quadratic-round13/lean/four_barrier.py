#!/usr/bin/env python3
"""Regenerate FourBarrier.lean using only the Python standard library.

By default compare the generated text with the Lean source alongside this
file. Option --lean emits the source to stdout. Option --network emits all
four reactions in the conventions of FourKinetic.lean as JSON.

The Lean checker verifies the resulting certificate independently.
"""
import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

H = Q(1, 10**56)
C = Q(24, 25) - 66 * H - 39 * H**2
F = Q(4, 25) - 41 * H + 61 * H**2
T = -16 * H**6
SCALE = 10**360
DENOMINATOR = 10**336
OVALS = [(98, -1), (70, 1), (42, -1), (14, 1)]


def directions(c, f, t):
    """Quadratic coefficients of FourCanonical.canonical in order u², uw, w²."""
    return (
        [f / 16 + 5 * t / 4, f / 8 + t / 4 + Q(1, 4), f / 16 + Q(1, 20)],
        [c / 4 - 5 * f / 16 - Q(1, 4),
         c / 2 - 5 * f / 8 + 5 * t / 4 - Q(1, 20),
         c / 4 - 5 * f / 16 + t / 4],
    )


def nonlinear(velocity, row, n):
    """Degree n in the derivative of a degree n−1 form along the quadratic part."""
    first, second = velocity
    result = [0] * (n + 1)
    for j in range(n):
        for i in range(3):
            if j < n - 1:
                result[j + i] += (n - 1 - j) * row[j] * first[i]
            if j > 0:
                result[j - 1 + i] += j * row[j] * second[i]
    return result


def forms(velocity):
    """Cancel all nonradial terms through degree eight.

    Use the linear rotation (w,−u)/5. The residual check below incorporates
    the full linear part (Tu + w/5, Tw − u/5), including the small trace.
    A row's entry j multiplies u^(n−j) w^j.
    """
    rows = {2: [Q(1), Q(0), Q(1)]}
    radial = {}
    for n in range(3, 9):
        source = nonlinear(velocity, rows[n - 1], n)

        def sweep(unknown):
            # Odd degree leaves a free u^n coefficient. At even degree fix
            # that coefficient at zero and solve for the radial term.
            row = [unknown if n % 2 else 0]
            coefficient = 0 if n % 2 else unknown
            for j in range(n + 1):
                left = (n - j + 1) * row[j - 1] if j else 0
                target = comb(n // 2, j // 2) * coefficient if j % 2 == 0 else 0
                row.append((left + 5 * (source[j] - target)) / (j + 1))
            return row

        # The extra coefficient row[n+1] must vanish. It is affine in
        # the unknown, so two exact evaluations are enough.
        y0, y1 = sweep(Q(0))[-1], sweep(Q(1))[-1]
        root = y0 / (y0 - y1)
        row = sweep(root)
        assert row[-1] == 0
        if n % 2 == 0:
            radial[n] = root
        rows[n] = row[:-1]
    return rows, radial


def error_bound(n):
    if n == 9:
        return 10**6 * SCALE
    return 0 if n == 2 else 10**32


def certificate():
    # The unperturbed system has its first nonzero radial term at degree 8.
    _, base = forms(directions(Q(24, 25), Q(4, 25), Q(0)))
    assert base == {4: 0, 6: 0, 8: Q(243, 640000)}

    velocity = directions(C, F, T)
    rows, radial = forms(velocity)
    radial[2] = 2 * T
    p = {n: [round(x * SCALE) for x in row] for n, row in rows.items()}
    c = {n: round(x * SCALE) for n, x in radial.items()}

    for n in range(2, 10):
        row = p.get(n, [0] * (n + 1))
        err = nonlinear(velocity, p[n - 1], n) if n > 2 else [0] * 3
        for i in range(n + 1):
            err[i] += T * n * row[i]
            if i > 0:
                err[i] += Q(n + 1 - i, 5) * row[i - 1]
            if i < n:
                err[i] -= Q(i + 1, 5) * row[i + 1]
            if i % 2 == 0:
                err[i] -= comb(n // 2, i // 2) * c.get(n, 0)
        assert sum(map(abs, err)) <= error_bound(n)
    for exponent, sign in OVALS:
        lo, hi = (Q(k, 100 * 10**exponent) for k in (99, 101))
        margin = sum(
            min(sign * c.get(n, 0) * lo**n, sign * c.get(n, 0) * hi**n)
            - error_bound(n) * hi**n
            for n in range(2, 10)
        )
        assert margin > 0
    return velocity, p, c


def reactions():
    """Use the primitive integer direction at each source as in FourKinetic."""
    ratio = (Q(13, 10) + 2 * C) / (1 - T + 2 * F)

    def pair(src, a, b):
        q = a / b
        dst = [src[0] + q.numerator, src[1] + q.denominator]
        return dict(src=src, dst=dst, rate=str(b / q.denominator))

    return [
        pair([1, 0], Q(3, 10) - T, ratio * (Q(1, 5) - T)),
        pair([2, 0], 1 + T + C, ratio * (Q(4, 5) + F)),
        dict(src=[1, 1], dst=[0, 0], rate=str(1 - T + 2 * F)),
        pair([0, 2], C / ratio**2, F / ratio),
    ]


def lean():
    velocity, rows, radial = certificate()
    out = '''import FourCanonical

/-!
# Four inputs realizing the maximum positive nest

For h = 10⁻⁵⁶ the two shape coefficients are displaced from the rational
weak focus (24/25, 4/25) by terms of orders h and h². The first-order
direction (−66,−41) cancels the linear quartic Lyapunov term. The
second-order direction (−39,61) cancels its order-h² part. The trace is
−32h⁶. The four signed oval tests below are finite rational inequalities.

The coefficients of the barrier are rounded to denominator 10³⁶⁰. Gerko's
Data.Good checks the full residual through degree nine in the kernel.
-/
namespace Chemical.Four
open FourCycles.Barriers

def step : ℚ := 1/10^56
def CC : ℚ := 24/25 - 66*step - 39*step^2
def FF : ℚ := 4/25 - 41*step + 61*step^2
def TT : ℚ := -16*step^6

theorem params3 : 0 < (CC:ℝ) ∧ 0 < (FF:ℝ) ∧ |(TT:ℝ)| < 1/10 := by
  norm_num [CC, FF, TT, step, abs_lt]

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

def witness : Data where
  D := (10^28)^12
  nu := -16
  k := 2*(10^5)^67
  B := 2*(10^5)^67
'''
    for base, values in zip('UV', velocity):
        for index, value in zip('₀₁₂', values):
            integer = value * DENOMINATOR
            assert integer.denominator == 1
            out += f'  {base}{index} := {int(integer)}\n'
    out += '''  J := (10^36)^10
  S := (10^36)^10
  terms := fun
'''
    for i in range(3, 9):
        entries = ',\n        '.join(map(str, rows[i]))
        out += f'    | {i}, j => [\n        {entries}].getD j 0\n'
    out += '    | _, _ => 0\n  c := fun\n'
    for j in range(1, 5):
        out += f'    | {j} => {radial[2*j]}\n'
    out += '''    | _ => 0
  E := fun j => if j = 9 then 1000000 * (10^36)^10 else if j = 2 then 0 else 10^32

theorem exact : witness.field 1 = canonical CC FF TT := by
  norm_num [witness, Data.field, canonical, CC, FF, TT, step]

theorem good : witness.Good := by
  decide +kernel

'''
    for i, (r, direction) in enumerate(OVALS, 1):
        sign = '(-1)' if direction == -1 else '1'
        out += f'''theorem oval{i} : witness.Outward {sign} (1/10^{r}) := by
  apply witness.outward good (by norm_num) (by positivity)
  norm_num [Data.margin, Data.lower, Data.coeff, witness, min_def]

'''
    out += '''theorem lower3 : 3 ≤ ((canonical CC FF TT).nest 0).encard := by
  rw [← exact]
  apply Data.lower_bound (h := 3) (s := -1) good (by norm_num)
  intro j hj
  interval_cases j
  · simpa [level] using oval1
  · simpa [level] using oval2
  · simpa [level] using oval3
  · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using oval4

#print axioms Chemical.Four.lower3
end Chemical.Four
'''
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true")
    mode.add_argument("--network", action="store_true")
    args = parser.parse_args()
    if args.network:
        print(json.dumps(reactions(), indent=2))
    elif args.lean:
        print(lean(), end="")
    else:
        source = Path(__file__).with_name("FourBarrier.lean")
        if source.read_text(encoding="utf-8") != lean():
            raise SystemExit(f"Mismatch in {source.name}")
        print(f"Reproduced {source.name} exactly")
