"""Exact rational Fourier barriers for three hyperbolic positive cycles.
Use Python 3.12 with verify.py alongside this file. See FOURIER.md.
"""
from verify import Q, check, norm, normalize, rebuild


def example():
    z, y = Q(89965, 109864), Q(53693, 20292)
    return [
        ((1, 0), (3, 3), Q(11)),
        ((2, 0), (8, 7), 11*z),
        ((1, 1), (0, 0), (31+75*z)/y),
        ((0, 2), (9, 0), (1+z)/(y*y))
    ], (Q(1), y)


class Fourier:
    """Finite Laurent polynomials evaluated at exp(i theta).
    Index j holds the real and imaginary parts of the jth coefficient.
    """
    def __init__(self, coeff):
        self.p = coeff

    def __add__(self, other):
        if not isinstance(other, Fourier):
            other = scalar(other)
        out = self.p.copy()
        for j, (x, y) in other.p.items():
            a, b = out.get(j, (0, 0))
            out[j] = (a+x, b+y)
        return Fourier(out)

    __radd__ = __add__

    def __neg__(self):
        return Fourier({j: (-a, -b) for j, (a, b) in self.p.items()})

    def __sub__(self, other):
        return self+(-other)

    def __mul__(self, other):
        if not isinstance(other, Fourier):
            other = scalar(other)
        out = {}
        for i, (a, b) in self.p.items():
            for j, (x, y) in other.p.items():
                c, d = out.get(i+j, (0, 0))
                out[i+j] = (c+a*x-b*y, d+a*y+b*x)
        return Fourier(out)

    __rmul__ = __mul__

    def derivative(self):
        return Fourier({j: (-j*b, j*a) for j, (a, b) in self.p.items()})

    def bound(self):
        return sum(abs(a)+abs(b) for a, b in self.p.values())

    def mean(self):
        return self.p.get(0, (0, 0))[0]

    def real(self):
        return all(self.p.get(-j, (0, 0)) == (a, -b)
                   for j, (a, b) in self.p.items())

    def above(self, margin):
        return self.real() and 2*self.mean()-self.bound() > margin


def scalar(a):
    return Fourier({0: (a, 0)})


c = Fourier({1: (Q(1, 2), 0), -1: (Q(1, 2), 0)})
s = Fourier({1: (0, Q(-1, 2)), -1: (0, Q(1, 2))})


def polar(q):
    X, Y = [a*c*c+b*c*s+d*s*s for a, b, d in q]
    return c*X+s*Y, c*Y-s*X


# Candidate construction only. These rounded integer iterations merely
# specify rational coefficients compactly. No convergence claim is needed.
UNIT = 10**42


def grid(P):
    return Fourier({i: (round(UNIT*a), round(UNIT*b)) for i, (a, b) in P.p.items()})


def rational(P):
    return Fourier({i: (Q(a, UNIT), Q(b, UNIT)) for i, (a, b) in P.p.items()})


def product(P, B, degree):
    C = P*B
    return Fourier({i: (a//UNIT, b//UNIT) for i, (a, b) in C.p.items()
                    if abs(i) <= degree})


def curve(A, B, w, lam, radius, degree):
    """Match nonconstant harmonics of the normal drift."""
    a, b = grid(A), grid(B)
    h = grid((w-1)*c*c)
    l = grid(lam+(w-1)*c*s)
    mean = round(UNIT*radius)
    Z = scalar(mean)
    for _ in range(55):
        F = product(Z, l+product(Z, a, degree+3), degree)
        G = product(Z.derivative(), h+product(Z, b, degree+3), degree)
        # Divide the nonconstant modes of F-G by i*j.
        Y = {j: (v//j, -u//j) for j, (u, v) in (F-G).p.items() if j > 0}
        Y.update({-j: (u, -v) for j, (u, v) in Y.items()})
        Y[0] = (mean, 0)
        V = Fourier(Y)
        if (Z-V).bound() < 1000:
            break
        Z = V
    return rational(Z)


def correction(divlin, B, w, lam, C, degree=38):
    """Match nonconstant harmonics of the corrected divergence."""
    X = grid(2*lam+C*divlin)
    H = grid((w-1)*c*c+C*B)
    W = scalar(0)
    for _ in range(48):
        W = -X-product(W, H, degree)
        W.p[0] = (0, 0)
    for j, (a, b) in list(W.p.items()):
        if j > 0:
            W.p[-j] = (a, -b)
    return rational(W)


# Exact verification. Every product in the proof uses all Fourier modes.
def certify():
    net, center = example()
    t = Q(9)
    m, k, lam, w, q = normalize(rebuild(net, strict=False), *center, t)
    A, B = polar(q)
    divlin = (2*q[0][0]+q[1][1])*c+(q[0][1]+2*q[1][2])*s
    R = Q(3, 20)
    check(center[0] > R and center[1] > (abs(k)+t)*R/m, "positive quadrant")
    check(w >= 1 and R*sum(map(norm, q)) < 1, "angular speed")
    top = scalar(0)
    for v, degree, sigma in [
        ("0.0374156856334582", 38, 1),
        ("0.0723792551123691", 48, -1),
        ("0.1253696267835355", 62, 1)
    ]:
        for i in (-1, 1):
            r = Q(v) + Q(i, 10**14)
            C = curve(A, B, w, lam, r, degree)
            check(C.real() and C.mean() == r, "curve")
            check((C-top).above(Q(1, 10**14)), "positive and strictly ordered")
            check(C.bound() < R, "inside chart")
            if i < 0:
                W = correction(divlin, B, w, lam, C)
                check(W.real() and W.mean() == 0, "periodic primitive")
            omega = 1+(w-1)*c*c+C*B
            drift = C*(lam+(w-1)*c*s+C*A)-C.derivative()*omega
            div = 2*lam+C*divlin+W*omega
            check((sigma*i*drift).above(Q(1, 10**25)), "transverse drift")
            check((sigma*div).above(Q(1, 10**11)), "corrected divergence")
            top = C
        status = "repelling" if sigma > 0 else "attracting"
        print(f"Mean barrier radii {v} +/- 10^(-14), one {status} cycle")
    print("Four reactions of order <= 2, three hyperbolic positive cycles")
    for src, dst, rate in net:
        print(f"  {src} -> {dst}   {rate}")


if __name__ == "__main__":
    certify()
