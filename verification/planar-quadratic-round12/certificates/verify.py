"""Exact local certification of three cycles in an order-two reaction network.
Python 3.12, standard library, no floating point arithmetic.  See README.md.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from collections import defaultdict


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def sparse_network():
    """Four reaction channels. Only reactant degrees are restricted in S(2)."""
    p = Q(35, 31)
    r = Q(17886999, 866337491)
    mu = Q("0.00000000000032688")
    s = p*(1+r+2*mu)/(1+r-30*p*r)
    A = 1+r+2*mu+30*r*s
    l = 2*A-s-1-r-2*mu
    return [
        ((1, 0), (0, 0), l),
        ((0, 1), (30, 0), r),
        ((1, 1), (0, 0), Q(1)),
        ((2, 0), (33, 35), A/31)
    ], (Q(1), s)


def strict_network():
    """Six strictly positive cross coefficients, one channel per reactant."""
    A = Q("1.392707422083652358665")
    C = Q("0.017833764703472064406")
    mu = Q("0.000000000000000011894")
    s = Q(3, 2)
    r = (2*A + 2*s*C - s - 1 - 2*mu + s*s*C/4)/(1+s)
    l = s*r - s*s*C/4
    w = s - A - 3*s*s*C/4
    return [
        ((0, 0), (1, 1), w),
        ((1, 0), (0, 1), l),
        ((0, 1), (1, 0), r),
        ((1, 1), (0, 0), Q(1)),
        ((2, 0), (3, 1), A),
        ((0, 2), (1, 4), C/2)
    ]


def rebuild(network, strict=True):
    """Two exact coefficient dictionaries, including zero coefficients."""
    f, g = defaultdict(Q), defaultdict(Q)
    for src, dst, rate in network:
        check(len(src) == len(dst) == 2, "dimension")
        check(all(type(i) is int and i >= 0 for i in src + dst), "complex")
        check(type(rate) is Q and rate > 0, "rate")
        check(sum(src) <= 2 and src != dst, "order")
        for i, P in enumerate((f, g)):
            P[src] += rate * (dst[i] - src[i])
    for j in range(3):
        for c in [f[0, j], g[j, 0]]:
            check(c > 0 if strict else c >= 0, "cross coefficient")
    return f, g


def normalize(field, x, y, t):
    """Coordinates u=x_actual-x, v=(m*(y_actual-y)-k*u)/t; new time t*time."""
    def jac(P):
        check(sum(c*x**i*y**j for (i, j), c in P.items()) == 0, "equilibrium")
        return (P[1, 0]+2*x*P[2, 0]+y*P[1, 1],
                P[0, 1]+x*P[1, 1]+2*y*P[0, 2])

    (a, b), (n, d) = map(jac, field)
    m, k, lam = -b, (a-d)/2, (a+d)/(2*t)
    check(m > 0 and t > 0, "orientation")
    omega = (m*n-k*k)/(t*t)

    def quadratic(P):
        A, B, C = P[2, 0], P[1, 1], P[0, 2]
        return [A+B*k/m+C*(k/m)**2, B*t/m+2*C*k*t/m**2, C*(t/m)**2]
    X, Y = map(quadratic, field)
    q = ([h/t for h in X], [(m*j-k*h)/t**2 for h, j in zip(X, Y)])
    # v' = omega*u + lam*v + q[1], u' = -v + lam*u + q[0].
    return m, k, lam, omega, q


def directional(H, q):
    """Gradient of homogeneous H dotted with the quadratic terms q.
    Index j means coefficient of u**(degree-j) * v**j.
    """
    n = len(H)-1
    A = [Q(0)]*(n+2)
    for j, h in enumerate(H):
        for i in range(3):
            if j < n:
                A[j+i] += (n-j)*h*q[0][i]
            if j:
                A[j+i-1] += j*h*q[1][i]
    return A


def solve(A, w):
    """Solve (-v*d_u + w*u*d_v) H + A = L*(w*u²+v²)^(n/2).
    At odd degree L=0. At even degree H[0]=0. Check every coefficient.
    """
    n = len(A)-1
    B = [comb(n//2, j//2)*w**((n-j)//2) if n%2 == j%2 == 0 else Q(0)
         for j in range(n+1)]

    def homogeneous(z):
        L = Q(0) if n%2 else z
        H = [z-L]
        for j in range(n+1):
            prev = (n-j+1)*H[j-1] if j else Q(0)
            H.append((prev - A[j] + L*B[j])/(w*(j+1)))
        return H[-1], H[:-1], L

    a = homogeneous(Q(0))[0]
    b = homogeneous(Q(1))[0]
    _, H, L = homogeneous(a/(a-b))
    for j in range(n+1):
        lhs = A[j]
        if j < n:
            lhs += w*(j+1)*H[j+1]
        if j:
            lhs -= (n-j+1)*H[j-1]
        check(lhs == L*B[j], "coefficient identity")
    return H, L


def expand(q, w, degree, divergence):
    """H for the radial barrier, or W for the divergence correction."""
    if divergence:
        div1 = [2*q[0][0]+q[1][1], q[0][1]+2*q[1][2]]
        terms = {1: solve(div1, w)[0]}
    else:
        terms = {2: [w, Q(0), Q(1)]}
    radial = []
    for n in range(max(terms)+1, degree+1):
        terms[n], L = solve(directional(terms[n-1], q), w)
        if not n%2:
            radial.append(L)
    return terms, radial


def norm(H):
    return sum(map(abs, H))


def weighted(H, w):
    """Cauchy-Schwarz bound on |H| for w*u²+v²=1, rounded upwards."""
    n = len(H)-1
    C = sum(x*x/(w**(n-j)*comb(n, j)) for j, x in enumerate(H))
    unit = 10**60
    return Q(isqrt(C.numerator*unit**2//C.denominator)+1, unit)


def positive(P, lo, hi):
    """A strict Bernstein-coefficient test for P>0 throughout [lo,hi]."""
    n = len(P)-1
    check(0 <= lo < hi, "test interval")
    # P(lo + (hi-lo)*x) in the power basis.
    A = [(hi-lo)**j * sum(P[i]*comb(i, j)*lo**(i-j) for i in range(j, n+1))
         for j in range(n+1)]
    for j in range(n+1):
        c = sum(A[i]*comb(j, i)/comb(n, i) for i in range(j+1))
        check(c > 0, f"Bernstein sign on [{lo}, {hi}] at index {j}")


def certify(network, center, t, h, R, degree=14, strict=True, wide=False):
    field = rebuild(network, strict)
    x, y = center
    m, k, lam, w, q = normalize(field, x, y, t)
    check(w >= 1 and lam != 0, "metric and nonzero focus trace")
    # r² = w*u²+v², so |u|,|v| <= r.
    check(x > R and y > (abs(k)+t)*R/m, "positive quadrant")
    check(R*sum(map(norm, q)) < 1, "angular velocity")
    eps = Q(97, 1000) if wide else Q(1, 25)
    delta = lam/18
    log = []
    for div in (False, True):
        H, radial = expand(q, w, degree, div)
        offset = 0 if div else 2
        sizes = {n: weighted(G, w)*R**(n-offset) for n, G in H.items() if div or n > 2}
        derivative = sum(n*v for n, v in sizes.items())
        if not div:
            check(sum(sizes.values()) <= eps, "radial levels")
            check(derivative < 2, "radial monotonicity")
        tail = weighted(directional(H[degree], q), w)*R**(degree+1-offset)
        err = 18*derivative + tail/abs(delta)
        # Scaled drift is in P(z)+[-err,err], z=r²/h.
        P = [Q(36)] + [L*h**j/delta for j, L in enumerate(radial, 1)]
        check(err < (3 if div else 6), "uniform error")
        log.append((P, err))

    Z = R**2/h
    if wide:
        edges = [Q(7, 10), Q(29, 20), Q(63, 20), Q(99, 20), Q(208, 25), Q(21, 2)]
    else:
        edges = [Q(3, 4), Q(5, 4), Q(7, 2), Q(9, 2), Q(8), Q(10)]
    check(Z*(1-eps) > edges[-1], "all level curves inside chart")
    bands = [Q(0)] + edges + [Z*(1+eps)]
    for i, (lo, hi) in enumerate(zip(bands, bands[1:])):
        P, err = log[i%2]
        sign = (1, -1, -1, 1, 1, -1, -1)[i]
        test = [sign*p for p in P]
        test[0] -= err
        positive(test, lo/(1+eps), min(Z, hi/(1-eps)))
    print(f"{len(network)} reactions, order <= 2, strict={strict}")
    for src, dst, rate in network:
        print(f"  {src} -> {dst}   {rate}")
    print("hyperbolic cycles enclosed:", 3)
    print("inner to outer:", "stable, unstable, stable" if lam > 0
          else "unstable, stable, unstable")


if __name__ == "__main__":
    certify(*sparse_network(), Q(61, 100), Q(513, 10**7), Q(49, 2000),
            degree=20, strict=False, wide=True)
    certify(strict_network(), (Q(1), Q(3, 2)), Q(6, 25), Q(1, 100000), Q(11, 1000))
