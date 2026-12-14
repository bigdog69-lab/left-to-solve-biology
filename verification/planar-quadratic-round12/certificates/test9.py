"""Perturbations of the primary certificate. Run with python3 -B -S test9.py."""
import verify9 as v
from fractions import Fraction as Q


def expect_failure(f, text):
    try:
        f()
    except ArithmeticError as e:
        if text != str(e):
            raise
        print("Expected rejection at", text)
        return
    raise RuntimeError("test unexpectedly passed")


if __name__ == '__main__':
    src, dst, rate = v.NETWORK[0]
    v.NETWORK[0] = (src, dst, -rate)
    expect_failure(v.normalize, "reaction")
    v.NETWORK[0] = (src, dst, rate + Q(1,10**70))
    expect_failure(v.normalize, "equilibrium")
    v.NETWORK[0] = ((3, 0), dst, rate)
    expect_failure(v.normalize, "reaction")
    v.NETWORK[0] = (src, dst, rate)
    v.S, v.N, v.H = 2**248, 54, 40
    v.ERR = v.ceildiv(v.S*3**(v.N+1),v.H**v.N*(v.H-3))
    v.TAIL = (-v.ERR,v.ERR)
    v.certify()
