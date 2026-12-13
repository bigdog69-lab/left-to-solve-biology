"""Wilhelm–Heinrich, partial uniqueness only. See README.md for the domains.

Integer and rational checks for Parts A through E.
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


# Part C. A bound for every cycle at gain at least seven.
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


def _decay(t):
    # Degree 9 is a lower Taylor bound at t/32, then square 5 times.
    require(0 <= t <= 32)
    x = F(1)
    for k in range(9,0,-1):
        x = 1 - x*t/(32*k)
    require(x>0)
    for _ in range(5):
        x = F((x*x*10**10)//1,10**10)
    return x


def slope_bound(A,L,b):
    """If P >= A, gain >= L and mu <= b, lower bound 1+m."""
    A,L,b=map(F,(A,L,b))
    require(L>=6 and F(2,5)<=A<1 and 0<b<=1)
    require(A*L>=3 and 4*L*L*A*(1-A)>=b)
    r = (2+(1+b)/(A*L))/8
    R = (1-r)*A*A
    require((F(1,2)-r/3)*A**3 > (1-A/2)/(L*L))
    c = (F(1,2)-r/3)*A**3 + (1+b)*A*A/(2*L) + b*(1-A/2)/(L*L)
    require((1+L*R)**2*2*R > F(22,7)*(A*A+2*(1-A/2)/L)**2)
    z = (1+b)/2
    tau = (1-b)**2/24
    total = _decay(F(1)) + (1+L*R)*_decay(z)*(1+tau)
    for i in range(20):
        low, high = F(i,4), F(i+1,4)
        # Moments of s^k and (1-s/L)*s^k on [low, high].
        I = [(high**k-low**k)/k for k in range(1,6)]
        W = [I[k]-I[k+1]/L for k in range(4)]
        exponent = (z*(W[0]-W[1]/L) + R*W[2]/2 + c*W[3]/6)/W[0]
        total += L*c*W[0]*(1+tau*(1-high/L)**2)*_decay(exponent)
    return F((total*10**5)//1,10**5)


def force_slope(N, L, u, b, A, Z):
    # Given n >= N, lambda >= L, u <= mu <= b, force P > A.
    require(N > 1 and L >= 7 and 0 <= u < b <= 1 and 0 < A < 1)
    D = L*((F('0.75') - F('0.121')*b)*N-F('0.75')) - F('1.444')
    h = min(D, F(10))
    require(h >= 1)

    def decay_lower(z):
        return neg_exp(z)[0] if z < 32 else F(0)

    def g_lower(z):
        first = 1-neg_exp(z)[1]
        if u == 0:
            return first
        return first + u/(1-u)*(first-u*(1-decay_lower(z/u)))

    def H_upper(z):
        e = neg_exp(z)[1]
        return (1+z)*e if b == 1 else (e-b*decay_lower(z/b))/(1-b)

    require(Z >= 2 and N*(H_upper(Z) + neg_exp(h)[1]) < 1-A)
    require(L*(N*g_lower(Z)-Z)+u*(D-h) >= 0)


def check_slope(L):
    require(L == 7 and 1-2/L > F(70, 100))
    require(4*exp_bounds(F(1))[0]-5*exp_bounds(F(1, 2))[1]-2 > F('0.629'))
    require(exp_bounds(F('0.694'))[0] > 2)
    # Rows in increasing mu, columns for the four successive slopes.
    # Each integer is 100 times the time witness Z in (R).
    witnesses = [
        (334, 433, 526, 591),
        (350, 454, 551, 619),
        (363, 472, 573, 643),
        (377, 488, 592, 665),
        (392, 503, 610, 684),
        (406, 517, 627, 703),
        (421, 529, 643, 720),
        (435, 545, 658, 737),
        (451, 561, 672, 753),
        (467, 578, 686, 770),
    ]
    targets = [82, 91, 96, 98]
    require(len(witnesses) == 10)
    for i, row in enumerate(witnesses):
        u, b = F(i, 10), F(i+1, 10)
        A = F(70, 100)
        for target, z in zip(targets, row, strict=True):
            N = slope_bound(A, L, b)
            A = F(target, 100)
            force_slope(N, L, u, b, A, F(z, 100))
        require(A == F(98, 100))


def check_pulse():
    def exp_lower(x):
        require(x > 0)
        term = total = F(1)
        for k in range(1, 41):
            term = term*x/k
            total += term
        return total

    # Entry and tail constants
    require(F(1, 50) + F(1, 81) < F(1, 30))
    require(F(8, 7)*F(1, 7)*F(1, 50) < F(1, 100))
    require(exp_bounds(F(1))[1] < 3)
    require(exp_bounds(F(1, 2))[1] < F(7, 4))
    require(exp_lower(F(63, 10)) > 500 > 7**3)
    require(10*49*(F(1, 45000) + F(1, 10**5)) < F(1, 50))
    require(2 + F(5, 7) < 3 < F(63, 10))

    require(exp_lower(F(7, 10)) > 2)

    # Integer enclosures on a grid of spacing 1/D. Endpoints of
    # the 78 parameter rectangles and all initial vectors are exact.
    D, n = 588*10**14, 500
    require(D % (84*50) == 0 and D % 49 == 0)

    def up(x, y):
        require(y > 0)
        return -((-x)//y)

    def push(vec, z, a0):
        # Ignore diagonal losses first. The resolvent bounds
        # components throughout the step, then restore one loss.
        r, s, t = vec
        require(0 <= z < n**3*D)
        r = up((n*n*r+n*s+t)*n*D, n**3*D-z)
        t_top = t+up(z*r, n*D)
        s += up(t_top, n)
        t = up(t*n*D, n*D+a0)+up(z*r, n*D)
        return r, s, t

    # Upper bound for u at successive earlier mesh points
    rise = [D//100]
    for _ in range(7*n):
        rise.append(up(rise[-1]*10*n, 10*n+9))
    for i in range(12):
        a0, a = i*D//84, (i+1)*D//84
        start = [(D, 0, 0), (0, D//7, 0), (0, 0, D//49)]
        for z in rise[-2::-1]:
            start = [push(vec, z, a0) for vec in start]
        for j in range(i+1):
            b0, b = j*D//84, (j+1)*D//84
            # Lowercase and uppercase give lower and upper endpoints.
            u = U = D//100
            v = D*u//(D+a)
            w = D*v//(D+b)
            V = b//50 + up(U*D, 9*D//10+a0)
            W = D//50 + up(U*D**2, (9*D//10+a0)*(9*D//10+b0))
            vectors = start
            area = 0
            for _ in range(12*n):
                require(0 <= u <= U and 0 <= v <= V and 0 <= w <= W)
                # Bounds over the whole next step
                Umax = up(U*n, n-1)
                Vmax = V+up(Umax, n)
                Wmax = W+up(Vmax, n)
                umin = u-up(u*Wmax, n*D)
                vmin = v-up(a*v, n*D)
                wmin = w-up(b*w, n*D)
                require(umin >= 0 and Wmax < n*D)
                area += umin
                vectors = [push(vec, Umax, a0) for vec in vectors]
                # Endpoint enclosures by variation of constants
                u = u + u*(D-Wmax)//(n*D)
                U = up(U*n*D, n*D-D+wmin)
                v = (n*v+umin)*(n*D-a)//(n*n*D)
                V = up(V*n*D, n*D+a0)+up(Umax, n)
                w = (n*w+vmin)*(n*D-b)//(n*n*D)
                W = up(W*n*D, n*D+b0)+up(Vmax, n)
            require(area > D*n and 2*w > 7*D and U < D//10**5)
            B = F(10) if b >= a0 else F(10*a0, 10*a0-9*b)
            F0 = F(area, D*n)
            R0 = F(D, 7*a)
            budget = F(63, 10)*F0*R0-F(1, 50)-F(7, 10)
            exp_min = exp_lower(budget)
            for r, s, t in vectors:
                cost = F(r+B*(7*s+49*t), D)
                require(cost*R0**3 < exp_min)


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
    a, b = F(1, 10), F(1, 7)
    require(0 < a <= b and 1/b >= 7)
    # K = 2/(u3+u5), ratio min/max >= a/b on each square.
    for a, b, low, high in [
            (F(38, 100), F(40, 100), 2+F(1, 28), F(11, 4)),
            (F(24, 100), F(26, 100), F(11, 4), F(75, 8))]:
        require(0 < a < b and a/b >= F(1, 2) and low <= 1/b < 1/a <= high)
    # A nonsquare box including the formerly open 1:2 case, k/S = 2.
    a, b, c, d = F(1, 6), F(1, 5), F(3, 10), F(1, 3)
    require(0 < a < b < c < d and a/d == F(1, 2))
    require(F(11, 4) <= 2/(b+d) < 2/(a+c) <= F(75, 8))
    require(1/(a+d) == 2)


def check_harmonic():
    # Part D. Scale both frequency and logarithmic derivative by sqrt(c).
    D, r0, z0 = F(3, 4), F(47, 50), F(3, 5)
    require(r0**2 <= F(8, 9))
    require(F(8, 9)/(10+16*F(8, 9)) >= F(1, 28))
    scale = 10**12

    def fl(x):
        return (x*scale)//1

    def sqrt_down(x):
        require(x >= 0)
        return F(isqrt((scale**2*x)//1), scale)

    def root(x):
        return sqrt_down(x)+F(1, scale)

    def grid():
        # Cosine and sine of the first two harmonics, scaled by 10^12.
        c = F(0)
        for _ in range(5):
            c = sqrt_down((1+c)/2)
        s = sqrt_down(1-c*c)
        require(F('0.04') < s < F('0.1'))
        x, y = scale, 0
        for _ in range(128):
            yield x, y, (x*x-y*y)//scale, (2*x*y)//scale
            x, y = (c*x-s*y)//1, (s*x+c*y)//1

    def upper(A, B, C):
        # Upper bound on (Aq - Bq^2 - Cq^3)/scale for q >= -1.
        require(C > 0)
        end = -((B+A-C)//scale)
        disc = B*B+3*A*C
        if disc <= 0:
            return end
        h = isqrt(disc)+1
        if h-B < -3*C:
            return end
        return max(end, -((3*B*disc-B**3-2*h*disc)//(27*C*C*scale)))

    def phase():
        coeff = [(-19625, -10733), (-2448, 27576), (-1956, -12352),
                 (-2563, 1296), (4044, -771), (-1392, 961)]
        g, delta = F('.17446'), F('.0005')
        for i in range(-256, 257):
            t = F(i, 256)
            for sign in (1, -1):
                x, y = sign*(1-t*t)/(1+t*t), sign*2*t/(1+t*t)
                u, v, J = F(1), F(0), F(1)
                for a, b in coeff:
                    u, v = u*x-v*y, u*y+v*x
                    J += (a*u+b*v)/100000
                B = 4*g+J*F(3, 2)*(1+x)-delta
                for p in (r0, F(1)):
                    A = F('1.05586')-J*((1+x)/p+F(3, 2)*y)
                    for r in (r0, F(1)):
                        # A rounds up and B,C down. Allow 2 units for q < 0.
                        S = upper((1+fl(A))*scale, fl(B)*scale, fl(g*r)*scale)
                        require(J-g*D-z0-delta > F(S+2, scale))

    def check(l, u, p, q):
        m, r, dv, dr = (l+u)/2, (p+q)/2, (u-l)/2, (q-p)/2
        t, z = l*l, u*u

        def symbol(j):
            x, y = r*(1-j*j*m*m), 2*j*m
            return x/(x*x+y*y), -y/(x*x+y*y)

        e, f = symbol(1)
        e, f = (2+D)*e, -(m+(2+D)*f)
        turn = max(0, F('.65')*(F('.92')-m))
        e, f = e+turn*f, f-turn*e
        den = root(e*e+f*f)
        e, f = e/den, f/den
        require(e >= 0 and f >= 0 and e*e+f*f <= 1)
        n = e*p*(1-z)/(p*p*(1-z)**2+4*z)+f*2*u/(q*q*(1-z)**2+4*z)

        def c(j):
            return 4*q*q+((2*j+1)**2*t*t*q*q+4*t)/((j*j*t-1)*((j+1)**2*t-1))

        G = (1-t)/(p*p*(1-t)**2+4*t)
        g2 = (4*t-1)/(q*q*(4*z-1)**2+16*z)
        R = max(2*q+F('.07')+4*(m-F('.62'))**2, 2*q+F('.08')+F('1.6')*(m-F('.7')),
                2*q+F('.24')+3*(m-F('.8')), F('.54')/root(G))
        T = (R+sqrt_down(R*R-c(8)))/2
        require(T*(R-T) >= c(8)/4)
        for j in range(7, 1, -1):
            require(T > 0)
            T = R-c(j)/(4*T)
        require(T > 0)

        h = max(0, min(1, max(F('3.31')-F('3.87')*m, F('2.71')-3*m)))
        x, y = symbol(2)
        X, Y = symbol(-1)
        x, y = x+X, y+Y
        delta = 3*dr/(16*t)+dv*(2*root(1+z)/(p*p*(1-t)**2+4*t)
                                +4*root(1+4*z)/(p*p*(4*t-1)**2+16*t))
        a = R*G+((1-h)*root(x*x+y*y)+delta)**2/(4*T*g2)
        b = max(0, F('1.07')-F('1.22')*m)
        v, w = -h*(e*x-f*y), -h*(f*x+e*y)
        A, B = root(a*a+b*b), root(v*v+w*w)
        H = max(n, F('2.19')-F('1.9')*m) if m < F('.96') else min(F('.4'), 8*root(G))
        m1 = F('1.25')-F('3.6')*(m-F('.62')) if m < F('.82') else max(0, F('3.4')-F('3.5')*m)
        m1 = min(m1, F('2.8')*a*a/H)
        require(0 < H <= 2 and 0 <= m1 <= 5*H and A <= 2 and B <= 2)

        def coefs(i, j, t):
            x = r*(1-t*t)+4/r
            return [fl(k) for k in (i*x-4*j*t, j*x+4*i*t, 4*i-F(3, 2)*j*r*t,
                                    4*j+F(3, 2)*i*r*t, r*i, r*j)]

        U, V, L, M, J, K = coefs(a, b, m)
        U2, V2, L2, M2, J2, K2 = coefs(v, w, 2*m)
        u0, l0, j0 = [fl(k)*scale for k in (m1, 4*H, r*H)]
        S = 0
        for x, y, t1, t2 in rows:
            lin = U*x+V*y+U2*t1+V2*t2-u0
            quad = l0-L*x-M*y-L2*t1-M2*t2
            cub = j0-J*x-K*y-J2*t1-K2*t2
            S += upper(lin, quad, cub)
        S = F(S, len(rows)*scale)
        # Interpolation in angle, coefficient rounding and box variation.
        rms = root(D/3)
        err = F('0.00032')*((F('6.5')*A+40*B)*rms+(F('1.5')*A+8*B)*D)+F(1, 10**8)
        err += dv*((5*A+12*B)*rms+(A/2+B)*D)
        err += dr*((F('4.6')*A+F('7.6')*B)*rms+(A/2+B)*D+(A+B+H)*D/r0)
        require(2*n-u*f+(n-H)*(D if n <= H else F(1, 28)) > S+err)

    phase()
    rows = list(grid())
    for i in range(94, 100):
        for j in range(300, 500):
            check(F(j, 500), F(j+1, 500), F(i, 100), F(i+1, 100))


def check_sections():
    # Part E. Every integer array uses the common scale D.
    import numpy as np

    D = 1 << 28
    mx, mn = np.maximum, np.minimum

    def guard(ok):
        require(np.all(ok))

    def up(x, d=D):
        return -((-x)//d)

    def expo(x):
        guard(x <= 0)
        z = up(mx(x, -128*D), 128)
        # Horner with negative z requires alternating directions.
        v = D
        for i in (4, 3, 2, 1):
            v = D + (up(z*v, i*D) if i % 2 else (z*v)//(i*D))
        for _ in range(7):
            v = up(v*v)
        return v

    def expfrac(k):
        require(-4 <= k <= 192)
        p = q = F(1)
        for i in range(1, 32):
            p = p*k/(64*i)
            q += p
        m = up((q+abs(p))*D, 1)
        require((q-abs(p))*D >= m-1 and 0 < m <= 21*D)
        return m

    def back(L, V, R, upper, ep, em, i0, H):
        # Test y(0) >= R if upper, y(0) <= R otherwise.
        X, Y, Z = 2*D//128, R//64, V//32
        ok = R >= 0
        for i in range(192):
            if upper:
                a = up(ep[i+1]*Z, 2*D) - (L+D)//64
                t = mn(a, D)
                J = mn(9*D, up(X*(D+t+up(t*t))))
                J = np.where(a > D, 9*D, J)
                U = mx(Y-up(mx(X, J)*(H-i0), 32*H)-up(Z*(i0+1), 128*H), 0)
                Z = Z-U//32
                ok &= Z >= 0
                Z = mx(Z, 0)
            else:
                a = em[i]*mx(0, Z-up(Y, 32))//(2*D) - up(L+D, 64)
                J = mn(9*D, X*(D+a)//D)
                U = (Y-(mn(X, J)*(H-i0-1))//(32*H)
                     -mx(0, Z-up(Y, 32))*i0//(128*H))
                ok &= U >= 0
                Z = mx(Z-up(Y, 32), 0)
                U = mx(U, 0)
            X, Y = J, U
        return ok

    def boxes(lo, hi, d, div, i0, H):
        step = D//d
        require(lo % step == hi % step == D % d == 0)
        L, B = np.meshgrid(np.arange(lo, hi, step, dtype=np.int64),
                           np.arange(0, hi, step, dtype=np.int64))
        take = B <= L
        L, B = L[take], B[take]
        U, C = L+step, B+step
        ep = [expfrac(i) for i in range(193)]
        em = [e-1 for e in ep]
        out = []
        for upper in (False, True):
            l, u = 0, U
            for _ in range(9):
                m = (l+u)//2
                guard(m % 64 == 0)
                possible = back(L if upper else U, C if upper else B,
                                m, upper, ep, em, i0, H)
                l, u = np.where(possible == upper, m, l), np.where(possible == upper, u, m)
            out.append(u if upper else l)
        y, z = out[0], mn(out[1], 2*D)
        A = np.array([L, U, B, C, y, z])[:, (y <= z) & (y < 2*D)]
        splits = []
        for j in range(div):
            q = A.copy()
            q[4] = A[4]+j*(A[5]-A[4])//div
            q[5] = A[4]+(j+1)*(A[5]-A[4])//div
            splits.append(q)
        cover = np.hstack(splits)
        guard(cover % 128 == 0)
        return cover

    def comp(M, N, P, xa, e, i0, H):
        # Scales of G are 64, 64, 256. The time step is 1/32.
        for v in (M, N, P):
            guard((0 <= v) & (v <= 3*D))
        guard((0 <= xa) & (xa <= 6*D))
        a1, a2, a3 = m, t, r = M, N, P
        for j in range(1, 6):
            # Maximize eta*m + (1-eta)*4*r at an endpoint.
            mix = 4*r+up((m-4*r)*i0+mx(m-4*r, 0), H)
            m, t, r = up(m+t, 32*j), up(t+mix, 32*j), up(xa*m, j*D)
            a1, a2, a3 = a1+m, a2+t, a3+r
        g = up(mx(16*m, mx(2*t, r))*12*7, 16*6*(7*32-12))
        return up((a1+g)*e), up((a2+8*g)*e), up((a3+16*g)*e)

    def rad(X):
        return abs(X[1])+abs(X[2])+abs(X[3])+abs(X[4])

    def ab(X):
        return abs(X[0])+rad(X)

    def hi(X):
        return X[0]+rad(X)

    def pulse(l, u, b, c, y, z, i0, H, direct):
        zeros = l*0
        X = np.array([zeros+D//64, zeros, zeros, zeros, zeros])
        Y = np.array([(y+z)//128, zeros, zeros, (z-y)//128, zeros])
        V = np.array([(b+c)//64, zeros, (c-b)//64, zeros, zeros])
        La = np.array([(l+u)//64, (u-l)//64, zeros, zeros, zeros])
        Q = 0*X
        rq = rx = ry = rv = zeros
        M = N = zeros+D//64
        P = zeros+D//256
        e = expfrac(-4)
        crossed, done = zeros > 0, zeros > 0
        for k in range(256 if direct else 128):
            guard(ab(Y) <= 4*D)
            W = La-V
            Xs, Ws = [X], [W]
            xp, yp, vp = X, Y, V
            xh, yh, vh = X, Y, V
            sx = sw = loss = 0
            xaff, waff = rad(X), rad(W)
            sa, sb = ab(X), ab(W)
            # Degree five in time, affine in the four box coordinates.
            for i in range(5):
                Q = Q+(Ws[i]+(i+1)//2)//(i+1)
                t = 0
                guard((sa <= 6*D) & (sb <= 6*D))
                for j in range(i+1):
                    U, R = Xs[j], Ws[i-j]
                    A = U*R[0]+U[0]*R
                    A[0] = U[0]*R[0]
                    t = t+A
                # eta = (2*i0 + 1 + fourth coordinate)/(2H).
                J = vp-4*xp
                loss += rad(J)
                J0 = J[0]
                J = J*(2*i0+1)
                J[4] += J0
                yp1 = ((2*xp-yp)*(4*H)+J+64*H*(i+1))//(128*H*(i+1))
                xp = (t+(i+1)*(D//2))//((i+1)*D)
                yp, vp = yp1, (2*yp-vp+16*(i+1))//(32*(i+1))
                xh, yh, vh = xh+xp, yh+yp, vh+vp
                Xs.append(xp)
                Ws.append(-vp)
                xaff, waff = xaff+rad(xp), waff+rad(vp)
                sa, sb = sa+ab(xp), sb+ab(vp)
                if i >= 1:
                    sx, sw = sx+ab(xp), sw+ab(vp)
            guard((sa <= 6*D) & (sb <= 6*D))
            xm = mx(ab(X), ab(xh))+sx
            wm = mx(W[0], La[0]-vh[0])+waff+sw
            sx = R = 0
            for j in range(6):
                R += ab(Ws[5-j])
                sx += ab(Xs[j])*R
            sx = up(sx, 6*D)+up(xaff*waff)+13
            sy = up(ab(2*xp-yp), 192)+13
            sv = up(ab(2*yp-vp), 192)+13
            guard((rx < D) & (ry < D) & (rv < D) & (sx < D) & (sv < D//32))
            # Simultaneous error bounds up to first contact in X.
            pad = D//4
            sy += up(loss+(2*i0+2)*ab(vp-4*xp), 128*H)
            guard(sy < D//32)
            y1 = up((ry+sy+up(rv+sv,512))*8192,8191)
            v1 = rv+sv+up(y1,16)
            vx = v1+up(rx+pad,255)
            cap = rx+sx+up(xm*v1)
            rc = D-mx(0, wm+vx)-up(xm, 255)
            guard((rc > D//5) & (xm <= 6*D))
            rt = up(cap*D, rc)
            guard(rt < rx+pad)
            yt = y1+up(rt*16, 255)
            vt = rv+sv+up(yt, 16)
            den = D-wm-vt
            guard(den > D//5)
            rx = up(rx*D, den)+up((sx+up(xm*vt))*D, mn(D, den))
            ry = up(ry*32, 33)+sy+up(rt, 16)+up(vt,512)
            rv = up(rv*32, 33)+sv+up(yt, 16)
            rq = rq+vt+up(ab(vp), 6)+13
            xa = xm+rt
            if direct and k >= 200:
                # Exclude T anywhere in the step, unless already finished.
                ymax = hi(Y)+yt+up(xa, 16)+up(4*D*(i0+1), 32*H)
                vmax = hi(V)+vt+up(ymax, 16)
                guard(done | (xa < D//64) | (vmax < b//32) | (ymax < y//64))
            X, Y, V = xh, yh, vh
            M, N, P = comp(M, N, P, xa, e, i0, H)
            if direct:
                crossed |= hi(X)+rx < D//64
                excluded = (X[0]-rad(X)-rx > D//64) & crossed
                stable = (hi(X)+rx < D//64) & (mx(M, mx(N, 4*P)) < D//64)
                if k >= 191:
                    q = D+mx(0, l-b)
                    j = up(2*D*D, q)
                    cv = mx(64*(hi(Y)+ry), 32*(hi(V)+rv))
                    low = (cv+up(j*D, q)+up(b*(i0+1), H) < b) | ((b >= 2*D) & (cv < b))
                    done |= excluded | stable | (crossed & low)
                    if done.all():
                        return
                    for A in (X, Y, V):
                        A[:, done] = 0
                    for a in (rx, ry, rv, M, N, P):
                        a[done] = 0
        require(not direct)
        tail(La, Y, V, Q, ry, rv, rq, M, N, P, b, hi(X)+rx, i0, H)

    def tail(L, Y, V, Q, Ry, Rv, Rq, M, N, P, b, x0, i0, H):
        guard((ab(Y) <= 4*D) & (ab(V) <= 4*D) & (Ry <= 2*D) & (Rv <= 2*D))
        U, B = hi(Y)+Ry, hi(V)+Rv
        guard((x0 < D//64) & (V[0]-rad(V)-Rv >= 2*U))
        done = b < 0
        e, e2 = expfrac(-2), expfrac(-4)
        last = x0
        for k in range(1, 225):
            es = int(expo(np.int64(-k*(D//32))))
            a, r = D-es, D-up(es*(32+k), 32)
            require(a >= 0 and r >= 0)
            a2 = D-up(es*(2048+64*k+k*k), 2048)
            a3 = D-up(es*(196608+6144*k+96*k*k+k*k*k), 196608)
            a2, a3 = max(0, a2), max(0, a3)
            a += (a2*i0)//H
            r += (a3*i0)//H
            t = Q+k*L-32*up(a*V)-64*up(r*Y)
            high = hi(t)+32*up(a*Rv)+64*up(r*Ry)+Rq+500
            xa = up(expo(mn(high, 0)), 64)
            xmax = mx(last, xa)
            if 128+k > 200:
                guard(done | (xmax < D//64))
            last = xa
            xmax = mn(xmax, D//64)
            guard((U >= 0) & (U <= 4*D) & (B >= 0) & (B <= 4*D))
            f = xmax+up(mx(2*U, mx(B, D//16))*(i0+1), 4*H)
            U, B = (up(U*e)+up(2*(D-e+1)*f),
                    up((B+up(U, 16))*e)+up(4*(D-(e-1)*33//32)*f))
            M, N, P = comp(M, N, P, xmax, e2, i0, H)
            m = mx(M, mx(N, 4*P))
            q = D+mx(0, 32*(L[0]-L[1])-b)
            j = up(2*D*D, q)
            z = mx(64*U, 32*B)+up(j*D, q)+up(b*(i0+1), H)
            done |= (m < D//64) | (z < b) | ((b >= 2*D) & (mx(64*U, 32*B) < b))
            if done.all():
                return
        guard(done)

    # Coverage of the full parameter strip from Part D to Part C.
    require(F(1, 9) == F((2-1)**2, (2+1)**2))
    require(7*(1+F(1, 3)) <= F(75, 8))
    require(F(75, 8)*(1+F(75, 8))**2*F(9, 8) < 1152)
    prev = 88
    for lo, top, d, div, n, direct, count in (
            (88, 96, 64, 4, 12, True, 118664),
            (96, 112, 64, 4, 8, True, 170716),
            (112, 128, 32, 4, 8, False, 46856),
            (128, 192, 16, 2, 4, False, 14178),
            (192, 300, 8, 1, 2, False, 1968)):
        require(prev == lo < top and n > 0 and div > 0)
        total = 0
        for i0 in range(n):
            A = boxes(D*lo//32, D*top//32, d, div, i0, 9*n)
            total += A.shape[1]
            for batch in np.array_split(A, max(1, A.shape[1]//4000), axis=1):
                pulse(*batch, i0, 9*n, direct)
        require(total == count)
        prev = top
    require(F(prev, 32) == F(75, 8))


if __name__ == "__main__":
    check_identity()
    check_strip()
    check_wedge()
    check_slope(F(7))
    check_pulse()
    check_boxes()
    check_harmonic()
    check_sections()
    print(json.dumps({"interval": ["1", "1"]}))
