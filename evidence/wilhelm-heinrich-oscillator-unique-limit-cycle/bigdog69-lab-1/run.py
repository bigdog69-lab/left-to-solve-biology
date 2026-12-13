"""Wilhelm–Heinrich, partial uniqueness only. See README.md for the domains.

Exact scalar certificates and polynomial identities for Parts A, B and C.
The analytic reduction, including Smith's theorem, needs human review.
"""
import json
from fractions import Fraction as F
from math import factorial, isqrt


def check_identity():
    # Integer coefficients suffice after multiplication by 12*w**2.
    # A key lists the powers of u, y, z, w, delta, in that order.
    class Poly(dict):
        def __add__(self, other):
            out = Poly(self)
            for key, c in as_poly(other).items():
                out[key] = out.get(key, 0) + c
            return out

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-1)*other

        def __mul__(self, other):
            out = Poly()
            for left, a in self.items():
                for right, b in as_poly(other).items():
                    key = tuple(x+y for x, y in zip(left, right))
                    out[key] = out.get(key, 0) + a*b
            return out

        __rmul__ = __mul__

        def __pow__(self, n):
            out = as_poly(1)
            for _ in range(n):
                out = out * self
            return out

        def diff(self, i):
            out = Poly()
            for k, c in self.items():
                if k[i]:
                    out[k[:i] + (k[i]-1,) + k[i+1:]] = k[i]*c
            return out

    def as_poly(c):
        return Poly({(0,)*5: c}) if isinstance(c, int) else c

    u, y, z, w, d = [Poly({(0,)*i + (1,) + (0,)*(4-i): 1}) for i in range(5)]
    p, E = w*w, u*u + y*y
    H = 1 + 4*p
    g = (1+2*p)*u*u + 2*w*u*y + 2*p*y*y
    # B = 12*w*P.  D(B) is w times its angular-time derivative.
    B = (-12*w*g*z + 3*(1+2*p)*u**4 - 6*p*y**4
         + 3*w*(u**3*y-u*y**3) + 6*p*E**2 + 4*d*u*u*y - 8*w*d*u**3)

    def D(A):
        return (w*y*A.diff(0) + w*(z-u)*A.diff(1)
                + (u*y-z+w*u*z-d*u)*A.diff(2))

    DB = D(B)
    lhs = (12*H+4*d)*w*z*u*u
    rhs = (3*p*E**2 + (9+24*p)*p*E*u*z + 24*w*p*z*z*(u+2*w*y)
           - (8+24*p)*w*d*u*E + DB)
    if any((lhs-rhs).values()):
        raise ArithmeticError("angular polynomial identity failed")

    r, t = 3*u*y*y-u**3, 3*y*u*u-y**3
    lhs = 8*w*u*u*(y+w*z)**2
    rhs = w*(E**2+(r+4*w*t)*z+8*p*u*u*z*z) + D(u**3*y-u*y**3+w*E**2)
    if any((lhs-rhs).values()) or any((r*r+t*t-E**3).values()):
        raise ArithmeticError("triple-angle identity failed")

    # A3. Clear denominators for the symbol and its tangent at 1.
    lam = u
    den = 1 + 2*p*(1+lam) + p*p*(lam-1)**2
    num = lam + p*(lam-1)**2
    Z = 1+p*(lam-1)
    require(not any((den-Z*Z-4*p).values()))
    require(not any((num.diff(0)*den-num*den.diff(0)
                     - (1+(-5)*p*p+2*p*(1+2*p)*lam+p*p*lam**2)).values()))
    require(not any(((4+p)*den-4*(1+p*lam)**2-p*(p*lam-3-p)**2).values()))
    require(not any((num*H**2-den*(H+(1+2*p)*(lam-1))
                     +p*(lam-1)**2*((1+2*p)*Z-p*(5+12*p))).values()))

    # B5. In (q, q', q''+q) = (u,y,z), a total derivative has zero mean.
    lhs = u**3*z + 2*u*y*z
    rhs3 = ((2+(-1)*d)*u**4 + w*(u**4*z + 9*u*u*y*z
                            + 6*y*y*z + 6*u*(z-u)*z))
    primitive15 = (-30*w*u*y*z - 10*d*u**3 + 10*u**3*y
                   + u**5 - 5*w*u**3*z)
    require(not any((w*(15*lhs - 5*rhs3) - D(primitive15)).values()))
    residual = (1+d)*y*y*z + u*u*y*z - w*(u*y*y*z + 2*y*(z-u)*z)
    primitive12 = -12*w*y*y*z + 4*d*y**3 + 6*u*u*y*y + 3*u**4
    require(not any((12*w*residual - D(primitive12)).values()))


def require(ok):
    if not ok:
        raise ArithmeticError("a uniform bound failed")


_SCALE = 10**12


def up(x):
    return F(-((-x * _SCALE) // 1), _SCALE)


def root(x):
    require(x >= 0)
    return F(isqrt((x * _SCALE**2) // 1) + 1, _SCALE)


def strip(lo, w):
    # Entire closed omega slab, restricted to omega > 0.
    t, p = lo*lo, w*w
    H = 1 + 4*p
    eps = 1 / (5 + 32*t)
    m = 1 + p*eps
    denom = 2 - (p + m*(m+1))/(t+6)
    require(denom > 0)
    pM = m * (p + m*(m+1)) / denom
    K = 2 - 2*p
    B = 2*pM / (1 - 2*p)
    J2 = pM - t
    wf = root(J2)
    f = None
    ell = root((H + 2*J2) / K)
    L = up((ell + root(ell*ell + 4*B)) / 2)
    nu = F(0)
    R = None

    for _ in range(44):
        # Fourier estimate, with the previous lower bound on nu.
        require(0 <= nu <= 1 and K >= F(3, 2))
        ratio = (nu + t*(1-nu)**2) / (1 + 2*p*(1+nu) + p*p*(1-nu)**2)
        for n in (1, 2, 4, 8, 16, 32):
            mass = nu*(n+1)**2 - 1
            if mass > 0:
                rhs = root(1/K) + p*root(2*eps*n/(1+2*t))
                L = min(L, up(rhs * root(nu*n*(n+2) / (ratio*mass))))
        if nu > 0:
            # All frequencies
            C0 = (1+2*p)**2/(4*(5+12*t)*(1+4*t)**2)
            gap = 1/H-C0*f*f
            if gap > 0:
                rhs = root(1/K)+root((1+p/4)*F(22,7)*eps*w**3*root(1/nu))
                L = min(L, up(rhs*root(1/gap)))
        if 4*nu > 1:
            # First harmonic of r squared, with centered r bound from (A4)
            Dmin = 1 + 2*t*(1+nu)
            sup_r = R + p*p*eps
            alpha2 = 8*eps*p*p*(4 + 9*p/4)/(Dmin*K*K)
            tmp = root(1/K + alpha2) + sup_r*p*root(2*eps/Dmin)/K
            L = min(L, up(tmp*root(3*nu/(ratio*(4*nu-1)))))
        a = up(L*root(eps))
        speed = 1 - w*eps/2 - a*(root(1/(1+t))/2 + 3*w*wf/(4*(1+t)))
        if speed > 0:
            nu = max(nu, -up(-speed**2))
        if nu > F(1, 4) and f is not None:
            nu = max(nu, 1 - up(f*f / (4*nu-1)))
        require(0 < nu <= 1)
        share = min(1, (1-nu)/(4*nu-1)) if 4*nu > 1 else 1
        D = 1 + t*nu*(4 - 3*share)
        T = up(F(44, 7)*root(1/nu))
        C = up(T*root(F(1, 12)))
        x = up(a*root(1+wf*wf))
        rdot = w*x/(3*K-4)
        R = up(min(C*rdot, root(T*p*root(eps/K)*rdot)))
        K = max(K, 2-R)
        basic = up(C*a*root((1+wf*wf)/D))
        f = basic if f is None else min(f, basic)
        # Refine the energy estimate.
        Q = 2 + T*f
        if 4*nu > 1:
            Q = min(Q, up((root(2) + 8*root(nu/3)*f/(4*nu-1))**2))
        S = T*f/2
        H2 = min(4+S*S, 2*Q)
        W = (H2 + root(1+16*p)*f*root(Q*H2))/8 + p*Q*f*f
        G = root(W/D)
        f = min(f, up(a*G))
        wf = min(wf, up(w*f))
    k = F(3, 4) + 2*p
    D1 = min(S*S/4 + k*S*root(Q)*f,
             (1+root(1+4*nu*k*k))/(2*nu)*Q*f*f)
    rhs = (L**2*(1+D1+2*w*root(H*Q)*f*G)
           + (F(2, 3)+2*p)*w*root(eps)*S*L)
    return up(rhs/(1+4*t))


def check_strip():
    bins = 128
    bound = max(strip(F(i, 2*bins), F(i+1, 2*bins)) for i in range(bins))
    require(bound <= F("0.944406456211") < 1)
    return bound


def check_wedge():
    # Terminating decimals denote exact rationals.
    w, delta = F(1, 40), F(1, 10**4)
    p, m = w*w, 1 + delta
    K = 2 - 2*p
    require(K >= F(3, 2))
    require(m*(p+m*(m+1)) < F('2.01'))

    def bound_L(L, pM):
        # (1): B <= 4 pM and J^2 <= pM.
        require(L*L > 4*pM)
        require((L*L - 4*pM)**2 * K > (1 + 4*p + 2*pM)*L*L)

    bound_L(F(4), F('2.01'))

    # (2): log(40) < 4, log(2) < 1, log(3) < 6/5.
    for z, limit in [(4, 40), (1, 2), (F(6, 5), 3)]:
        require(sum(F(z)**k / factorial(k) for k in range(12)) > limit)
    require(w * (1 + 2*4 + 1) <= F(1, 4))
    require(F(44, 7) + 4*F(6, 5) + F(2, 4) < 12)

    def period(u):
        return 12*w + 8*u

    def improve(L, u, pM, newL):
        # (3), then (4), then (1).
        require(u**3 > 3*period(u)*(m+u)*(1+p)*delta*L*L)
        require(2*m*p+(1+p)*u*u+2*period(u)*delta*L*L < pM)
        bound_L(newL, pM)

    improve(4, F('0.24'), F('0.067'), F('1.1'))
    improve(F('1.1'), F('0.07'), F('0.0064'), F('0.75'))
    u, pM = F('0.05'), F('0.0039')
    L, wa = F('0.733'), F('0.00733')
    improve(F('0.75'), u, pM, L)
    require(wa*wa >= delta*L*L)
    require(3*12*(m+u)*(1+p) < F('6.3')**2)
    require(F('1.002')**2 >= max(1+pM, 1+p, m))
    require(36*F('1.002')*(F('1.002')+w) < F('6.3')**2)
    # At q extrema: |x| <= (m+1+u) u and U <= 2.4 u^2.
    require(m + 1 + u <= F('2.06'))
    require(F('2.06')**2 < 2*(1 - F('2.06')*u)*F('2.4'))
    require(F('2.4') + F('2.06') + F('0.5') <= 5)
    require(F('1.001')**2 >= m)

    def profile(R, N0, Y, xi, N, e, nextR):
        u = wa*R
        require((1+p)*R*R + 2*period(u) <= N0*N0)
        require((wa*N0)**2 + w*wa*(F('1.001')*N0+w*R) < Y)
        require(min(period(u), period(u)*(delta+3*u)+(2*u/3+2*Y)*R**2) < xi)
        require((1+p)*R*R + 2*xi <= N*N)
        t = wa*N
        require(N*(t/2+2*delta*(t+w*F('1.001'))
                   +2*u*(t+2*w*F('1.001'))) < e)
        require(F('1.733')**2 > 3)
        require((F('1.733')*(1+e)+e)**2+2*xi < nextR**2*(1-11*p))

    rows = [
        '6.3 6.41 0.0035 0.67 6.41 0.21 2.7',
        '2.7 2.87 0.001 0.14 2.76 0.036 2',
        '2 2.2 0.00068 0.064 2.04 0.020 1.85',
        '1.85 2.06 0.00062 0.052 1.88 0.017 1.82',
        '1.82 2.04 0.00062 0.05 1.85 0.016 1.82']
    for row in rows:
        R, N0, Y, xi, N, e, nextR = map(F, row.split())
        profile(R, N0, Y, xi, N, e, nextR)
    u = R*wa
    require(11*p*R*R + 2*xi + 4*e*R + 2*e*e < F('0.241'))
    g4 = (9*(1+e)**4 + 6*F('0.241')*(1+e)**2)/5
    g = F('1.222')
    kurt = F('2.35')
    require(g4 < g**4 and (g+e)**4 < kurt)

    t1, t2, t3, t4 = map(F, ('0.070', '0.045', '0.022', '0.091'))
    d = R/(1-u)
    require(wa*R*(kurt+4*R**2)/3 < t1)
    require((3-2/m)*wa*R**2*d < t2)
    require(2*(Y*R*d + 2*Y*d*d + 2*p*R*d) < t3)
    require(2*wa*R*d*d < t4)
    require(u < F('0.014'))
    upper = F(2, 3)*kurt + t1 + t2 + t3 + t4
    lower = (1-F('0.014'))/L**2
    require(upper < lower)
    return lower, upper


def check_gain():
    def exp_bounds(x):
        # Truncate at 48, bound terms from degree 49 by a geometric series.
        require(0 <= x < 50)
        term = total = F(1)
        for j in range(1, 49):
            term = term * x / j
            total += term
        return total, total + (term*x/49) / (1 - x/F(50))

    def neg_exp(x):
        lower, upper = exp_bounds(x)
        return 1/upper, 1/lower

    def log_upper(x):
        require(1 <= x < exp_bounds(20)[0])
        lo, hi = 0, 200000
        while hi-lo > 1:
            mid = (hi+lo)//2
            if exp_bounds(F(mid, 10000))[0] > x:
                hi = mid
            else:
                lo = mid
        return F(hi, 10000)

    L = F(100)
    theta = F(1, 20)
    c = 1-theta

    def mass_lower(a, b):
        # Lower bound on 1+m from (5) at the upper rate b.
        eb = neg_exp(b)[0]
        kernel = eb if b == 1 else (eb-neg_exp(1)[1])/(1-b)
        require(kernel > 0)
        val = eb + a*a*L*kernel/2
        return F(int(10**6 * val), 10**6)

    def g_lower(z, u):
        first = 1-neg_exp(z)[1]
        if u == 0:
            return first
        require(0 < u < 1)
        return first + u/(1-u)*(first-u*(1-neg_exp(z/u)[0]))

    def depth_lower(n, z, u, b, scale):
        # n is a lower bound on 1+m. For scale=16*L use the second radius.
        g = g_lower(z, u)
        require(n > 1 and g > 1/L)
        return n*g-z-b*log_upper(n*scale)/L

    def ascent_upper(a):
        d = 10**6
        v = F(isqrt(int((a/c)*d**2)) + 1, d)
        require(0 < v < 1 and v*v > a/c)
        return c*(2*log_upper(1/(1-v))-2*v-v*v)

    # Each row first uses (1), then (5) at the preceding slope.
    rows = ((35, [15, 16, 19, 25]), (55, [19, 25]), (70, [22, 25]),
            (80, [24, 25]), (90, [25]))
    for i, (zt, steps) in enumerate(rows):
        u, b, z = F(i, 5), F(i+1, 5), F(zt, 100)
        previous = F(0)
        for target in steps + [32, 40, 60, 80]:
            a = F(target, 100)
            n = (mass_lower(previous, b) if previous
                 else 1+(1-2/L-a)/2)
            require(depth_lower(n, z, u, b, 1/theta) > ascent_upper(a))
            previous = a
        require(previous == F(4, 5))

    # A deeper trough at r=mu/16, forcing high slope on the rise.
    n = mass_lower(F(4, 5), F(1))
    require(depth_lower(n, F(2), F(0), F(1), 16*L) > 8)
    P0 = F(99, 100)
    require((1-1/(16*L))*(1-9*neg_exp(8)[1]) > P0)

    # Bounds at the crest and the earlier q-crossing.
    q, h, h0 = F(3, 5), F(31, 100), F(49, 100)
    require((P0**2-q**2)/2 > h and P0**2/2 > h0 and h*L > 1)
    lmin, lmax = F(9, 2), F(47, 10)
    require(exp_bounds(lmin)[1] < L+1 < exp_bounds(lmax)[0])
    w, decay = F(27, 10), F(87, 100)
    require(1-w*lmax/L > decay)
    require(decay*(1-q+h*w*lmin) > 3)
    require(w*(1-decay*(1-q))-decay*h*w*w*lmin/2 < -2)
    duration = F(61, 10)
    require(2/q+w < duration and duration*lmax/L < h0*L)
    require(exp_bounds(L/4)[0] > 16*L and 3*(1-F(1, 4)) > 2)

    # Off-crest absorption, norm changes and final sign.
    beta = F(16, 5)
    require(beta/16 < F(1, 4))
    require(1/L + F(12, 10) + 9*beta < 31 and exp_bounds(9)[0] > 31*L)
    loss = F(3, 4)-F(1, 9)
    require(loss*h0*L > beta*(1+1/q)+3*duration*lmax/10+9)


def check_boxes():
    def width(p):
        return p/(5+32*p)

    require(width(F(1, 1600)) == F(1, 8032) > F(1, 10000))
    require(width(F(1, 4)) == F(1, 52))
    a, b = F('0.491'), F('0.493')
    require(0 < a <= b and 2*b < 1)
    require(1/(2*a)-1 <= width(a*a/(2*b)**2))
    a, b, c, d = map(F, ('0.00000025', '0.0000005', '0.999996', '0.999997'))
    require(0 < a <= b and 0 < c <= d and b+d < 1)
    require(b*d/(a+c)**2 <= F(1, 1600) and 1/(a+c)-1 <= F(1, 10000))
    a, b = F('0.005'), F('0.01')
    require(0 < a <= b and 1/b >= 100)


if __name__ == "__main__":
    check_identity()
    check_strip()
    check_wedge()
    check_gain()
    check_boxes()
    print(json.dumps({"interval": ["1", "1"]}))
