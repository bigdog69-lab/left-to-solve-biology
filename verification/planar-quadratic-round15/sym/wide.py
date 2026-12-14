"""Verify the polynomial coefficient bounds in FiveWide.md. Python 3.8+, no dependencies."""
from fractions import Fraction as R
from collections import defaultdict
from math import isqrt, comb


class Poly(dict):
    """Polynomial in u, z, mu with rational coefficients."""
    def __add__(self, b):
        out = defaultdict(R, self)
        for key, coeff in poly(b).items():
            out[key] += coeff
        return Poly((k, c) for k, c in out.items() if c)

    __radd__ = __add__

    def __mul__(self, b):
        out = defaultdict(R)
        for k, c in self.items():
            for l, d in poly(b).items():
                out[tuple(i+j for i, j in zip(k, l))] += c*d
        return Poly((k, c) for k, c in out.items() if c)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __pow__(self, n):
        return poly(1) if n == 0 else self * self**(n-1)

    def diff(self, axis):
        return Poly((tuple(n-(i == axis) for i, n in enumerate(k)), k[axis]*c)
                    for k, c in self.items() if k[axis])


def poly(b):
    return b if isinstance(b, Poly) else Poly({(0, 0, 0): R(b)})


def equal(a, b):
    if a-b:
        raise ValueError(a-b)


u, z, mu = (Poly({k: R(1)}) for k in [(1,0,0), (0,1,0), (0,0,1)])
w, d = R(1, 8)*mu, 1+mu
h, v = 1-w**2, 1+w*d
X, Y = u, z
x, y = 2*(1+w*(X+Y)), 1+w*Y
P = R(1, 4)*x**2-x*y+h*y**2
Q = R(1, 4)*x**2-x*y+2*h*y**2-h*(1+v)*y+h*v


def field(X,Y):
    a = X**2-(1+w*Y)**2
    V = a+h*Y*(Y-d)
    return R(1, 2)*a-V, V


U,V = field(X,Y)
equal(P,2*w**2*(U+V))
equal(Q,w**2*V)
H = u**2+z**2


def eliminate(residual, seed, limit):
    """Remove nonradial terms from residual(P), in ascending weight."""
    P = seed
    for weight in range(1, limit+1):
        g = residual(P)
        for m in range((weight+1)//2):
            n = weight-2*m
            row = [g.get((n-j,j,m), R(0)) for j in range(n+1)]
            if not any(row):
                continue

            def sweep(t):
                # t is p[0] in odd degree, the radial coefficient in even degree.
                p = [R(t) if n%2 else R(0)]
                for j in range(n+1):
                    radial = t*comb(n//2,j//2) if n%2==0 and j%2==0 else 0
                    a = (n-j+1)*p[j-1] if j else 0
                    p.append((radial+a-row[j])/(j+1))
                return p

            # The final entry is affine in t. Force it to vanish.
            c, d = sweep(0)[-1], sweep(1)[-1]
            p = sweep(c/(c-d))
            if p[-1]:
                raise ValueError("recursion failed")
            P += Poly({(n-j,j,m):a for j,a in enumerate(p[:-1]) if a})
    return P


def require(cond, label):
    if not cond:
        raise ValueError(label)


def check(name, polynomial, degree, weight, radius, tolerance):
    size = R(0)
    for (i,j,m), coeff in polynomial.items():
        n, k = i+j, i+j+2*m
        require(n >= degree and k >= weight, (name, i,j,m))
        # Upper bound on |u^i z^j|/r^n, also valid when n=0.
        fac = R(isqrt(10**12*i**i*j**j//n**n)+1, 10**6)
        require(fac**2*n**n >= i**i*j**j, "angular bound")
        size += abs(coeff)*fac*radius**(n-degree)*R(1,32)**(k-weight)
    require(size < tolerance, (name, size, tolerance))
    print(f"  {name} < {tolerance}")


def verify(X, Y, B, radius):
    U, V = field(X,Y)
    W = -U-V
    D = U.diff(0)+W.diff(1)
    T = B*mu

    def lie(g):
        return U*g.diff(0)+W*g.diff(1)

    def energy_error(g):
        return lie(g)+T*g-R(7,8)*g**2

    E = eliminate(energy_error, H, 7)
    phi = eliminate(lambda g: D+lie(g), poly(0), 5)
    check("energy", E-H, 2, 2, radius, R(8,25))
    check("radial", u*E.diff(0)+z*E.diff(1)-2*H, 2, 2, radius, 1)
    check("angular", u*W-z*U-H, 2, 2, radius, R(1,5))
    check("energy derivative", energy_error(E), 2, 4, radius, B/10)
    check("divergence", D+lie(phi)+T-R(7,4)*H, 0, 2, radius, B/40)

    # Inequalities on the two levels E=0.9T, E=1.5T.
    require(R(17,25)*radius**2 > R(3,2)*B, "outer level inside disk")
    require(-1+R(7,8)*R(9,10)+R(5,34) < 0, "inner derivative")
    require(-1+R(7,8)*R(3,2)-R(5,34) > 0, "outer derivative")
    require(-1-R(1,40)+R(7,4)*R(9,10)*R(25,33) > 0, "multiplier")


print("First equilibrium, forward time")
verify(-1+u, -u-z, R(5,4), R(7,4))
print("Second equilibrium, reversed time")
verify(v-u, d+u+z, R(5,8), R(5,4))

# Endpoint arithmetic. No conversion to floating point is needed.
W = R(1, 2**13)
H0 = 1-W**2
V0 = 1+W*(1+R(1, 2**10))
rates = [R(1,4), R(1), H0, H0*(1+V0), H0*V0, 2*H0]
for rate in rates:
    n = rate*2**49
    require(n.denominator == 1 and 0 < n < 2**51, "endpoint dyadic")
print("Endpoint rates, including the split rate")
print(*(str(r) for r in rates), sep="\n")
