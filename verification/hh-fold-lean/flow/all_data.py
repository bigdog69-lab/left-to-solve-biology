"""Replay #269 and send the two exact Taylor tables of each integration step.

Only the local-fold computation from d61b77f is loaded. Its input text must
have the pinned digest below. No installed Python packages are required.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

PIN = "d0e0b5199a6638626799c7fdf316fa3b79fe7e08b3fa9673f723615ce6988278"


def visit(src, on_step):
    """Call on_step(P, k, n, rows) on the mixed tables then center tables.

    P=128 first, P=192 second. In each run the arc number k ranges from
    0 through 47, and n counts microsteps from zero within that arc.
    Each row in rows=[initial, tube] is a dict with fields
      N (degree), hn, hq (the step size is hn / 2**hq),
      S[degree][coordinate][column] (an integer center/radius pair),
      x=S[0], J[column], g[rate][order] (through order N+1).
    Coordinates are u,m,n,h. For P=128, the four columns used to test
    direction j=0..4 are [0,2+j,1,7+j]. For P=192, columns 0 and 1
    represent the state and tangent. The extra center rate at order
    N+1 supports a common verifier for both jet algebras.

    Callback data is borrowed from the replay. Do not mutate it.
    Returns the pair (345, 690) of step counts.
    """
    raw = Path(src).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("need #269 d61b77f run.py at the pinned SHA256")
    source = raw.decode()
    code = source[source.index("def verify_local_fold():"):source.index("def verify_saddles():")]

    def patch(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError(f"expected one occurrence of {old!r}")
        code = code.replace(old, new)

    # Retain the original rate function. Only request one more entry
    # when the center algebra would otherwise stop at order N.
    calc = "g = rate_coeffs(lo_(x[0][0]), hi_(x[0][0]), N - 1 + nil)"
    patch(calc, calc.replace("N - 1 + nil", "N + 1"))
    ending = "            return out\n\n        class Step:"
    patch(ending, "            _record(g,x,J,hn,hq,N,out)\n" + ending)
    for call in ("st = K.Step(x, Jj, hn, A.hq, A.p_box, K.ALG_B)",
                 "S = K.Step(x, Jj, hn, A.hq + 1, A.p, K.ALG_C)"):
        patch(call, call + "\n                _emit(K.P,i," + call.split()[0] + ")")
    stop = "        res,T0=fold_center(A)"
    patch(stop, stop + "\n        return")

    pending = []
    counts = {128: [0] * 48, 192: [0] * 48}
    previous = (0, 0)

    def record(g, x, J, hn, hq, N, S):
        if hq not in (14, 15):
            return
        if len(S) != N + 1 or len(g) != 6 or any(len(row) != N + 2 for row in g):
            raise ValueError("invalid recorded row shape")
        pending.append(dict(g=g, x=x, J=J, hn=hn, hq=hq, N=N, S=S))

    def emit(P, k, step):
        nonlocal previous
        if previous > (P, k):
            raise ValueError("unexpected arc order")
        previous = (P, k)
        if len(pending) != 2 or pending[0]["S"] is not step.S or pending[1]["S"][-1] is not step.rem:
            raise ValueError("missing or out-of-order Taylor table")
        if pending[0]["N"] != (24 if P == 128 else 35):
            raise ValueError("unexpected Taylor degree")
        n = counts[P][k]
        on_step(P, k, n, pending.copy())
        counts[P][k] += 1
        pending.clear()

    env = {"_record": record, "_emit": emit}
    exec(compile(code, "<pinned #269 local fold>", "exec"), env)
    env["verify_local_fold"]()
    total = sum(counts[128]), sum(counts[192])
    if pending or total != (345, 690) or any(a < 1 or 2*a != b
                                             for a, b in zip(counts[128], counts[192])):
        raise ValueError("unexpected integration schedule")
    return total


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="pinned run.py")
    args = parser.parse_args()
    print(visit(args.src, lambda *_: None))
