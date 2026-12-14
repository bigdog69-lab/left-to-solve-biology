"""Four reactions, product degrees <= 15. See verify15.md for the proof."""
from fractions import Fraction as Q
from math import lcm

def check(test, what):
    if not test:
        raise ArithmeticError(what)

Z = Q(89965, 109864)
Y = Q(53693, 20292)
T = 9
NETWORK = [
    ((1,0), (3,3), Q(11)),
    ((2,0), (8,7), 11*Z),
    ((1,1), (0,0), (31+75*Z)/Y),
    ((0,2), (9,0), (1+Z)/Y**2)
]


def normalize():
    p, q = {}, {}
    for src, dst, rate in NETWORK:
        check(all(type(i) is int and i >= 0 for i in src+dst), "complex")
        check(sum(src)<=2 and sum(dst)<=15 and rate>0, "reaction")
        for j,P in enumerate((p,q)):
            P[src] = P.get(src,Q(0)) + rate*(dst[j]-src[j])
    def jac(P):
        check(sum(c*Y**j for (i,j),c in P.items()) == 0, "equilibrium")
        return (sum(i*c*Y**j for (i,j),c in P.items()),
                sum(j*c*Y**(j-1) for (i,j),c in P.items()))
    (a,b),(n,d) = jac(p),jac(q)
    m,k = -b,(a-d)/2
    lam,w = (a+d)/(2*T), (m*n-k*k)/T**2
    check(m>0 and w>0 and 3*m*Y>abs(k)+T, "chart")
    def quad(P):
        A,B,C = P[2,0],P[1,1],P[0,2]
        return A+B*k/m+C*(k/m)**2, B*T/m+2*C*k*T/m**2, C*(T/m)**2
    X,V = quad(p),quad(q)
    f = [lam,Q(-1)] + [u/T for u in X]
    g = [w,lam] + [(m*v-k*u)/T**2 for u,v in zip(X,V)]
    check(max(sum(map(abs,F)) for F in (f,g)) <= 3, "Taylor majorant")
    den = lcm(*(x.denominator for x in f+g))
    return den, tuple(int(den*x) for x in f), tuple(int(den*x) for x in g)


D, F, G = normalize()          # coefficients of u,v,u²,uv,v² over D
DIV = F[0]+G[1], 2*F[2]+G[3], F[3]+2*G[4]
S = 2**216                    # interval endpoint unit 1/S
H = 32                        # step size 1/H
N = 48                        # Taylor degree
ZERO = (0,0)


def ceildiv(n, d):
    return -((-n)//d)


def mul(k, a):
    return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def product(a,b):
    p,q = a
    r,s = b
    t = (p*r,p*s,q*r,q*s)
    return min(t),max(t)


def divide(a,d):
    return a[0]//d,ceildiv(a[1],d)


def interval(a,b):
    return a.numerator*S//a.denominator,ceildiv(b.numerator*S,b.denominator)


ERR = ceildiv(S*3**(N+1),H**N*(H-3))
TAIL = (-ERR,ERR)


def apply(P, x, y, xx, xy, yy):
    return add(add(mul(P[0]*S,x),mul(P[1]*S,y)),
               add(mul(P[2],xx),add(mul(P[3],xy),mul(P[4],yy))))


def series(x0, y0, direction):
    check(-S<=x0[0]<=x0[1]<=S and -S<=y0[0]<=y0[1]<=S, "step initial state")
    x,y = [x0],[y0]
    for n in range(N):
        xx = xy = yy = ZERO
        for i in range(n+1):
            j = n-i
            xy = add(xy,product(x[i],y[j]))
            if i<=j:
                k = 1 if i==j else 2
                xx = add(xx,mul(k,product(x[i],x[j])))
                yy = add(yy,mul(k,product(y[i],y[j])))
        d = D*S*H*(n+1)
        for V,P in ((x,F),(y,G)):
            raw = apply(P,x[n],y[n],xx,xy,yy)
            V.append(divide(mul(direction,raw),d))
    return x,y


def value(coeff,z):
    v = coeff[-1]
    for c in reversed(coeff[:-1]):
        v = add(c,divide(product(v,z),S))
    return add(v,TAIL)


def integral(coeff,z):
    # Integral with respect to z from 0 to z. Here 0 <= z <= 1.
    v = ZERO
    for i in range(N,-1,-1):
        v = divide(product(add(v,divide(coeff[i],i+1)),z),S)
    return add(v,TAIL)


def divergence(x,y,z):
    # Integral over one partial or full step in nonnegative elapsed time.
    v = add(mul(DIV[0],z),add(mul(DIV[1],integral(x,z)),mul(DIV[2],integral(y,z))))
    return divide(v,D*H)


def section(initial,direction):
    a,b = initial,ZERO
    accum = ZERO
    for step in range(160):
        x,y = series(a,b,direction)
        X,Ybox = value(x,(0,S)),value(y,(0,S))
        check(-S<3*X[0] and 3*X[1]<S and -S<3*Ybox[0] and 3*Ybox[1]<S, "chart bound")
        a,b = value(x,(S,S)),value(y,(S,S))
        if mul(direction,Ybox)[0]<=0:
            dy = apply(G,X,Ybox,product(X,X),product(X,Ybox),product(Ybox,Ybox))
            if dy[0]>0:
                check(mul(direction,b)[0]>0, "departure")
            else:
                check(step>0 and dy[1]<0, "transversality")
                if mul(direction,b)[0]<=0:
                    check(mul(direction,b)[1]<0, "completed crossing")
                    lo,hi = 0,S
                    for _ in range(140):
                        mid = (lo+hi)//2
                        sign = mul(direction,value(y,(mid,mid)))
                        if sign[0]>0:
                            lo = mid
                        elif sign[1]<0:
                            hi = mid
                        else:
                            break
                    z = (lo,hi)
                    hit = value(x,z)
                    check(hit[1]<0,"negative-axis hit")
                    return hit,add(accum,divergence(x,y,z))
        accum = add(accum,divergence(x,y,(S,S)))
    raise ArithmeticError("step budget")


def shoot(a,b):
    upper,I = section(interval(a,b),1)
    lower,J = section(interval(a,b),-1)
    return sub(lower,upper),add(I,J)


def decimal_box(value,digits):
    def fmt(i):
        unit = 10**digits
        return ("-" if i<0 else "")+str(abs(i)//unit)+"."+str(abs(i)%unit).zfill(digits)
    a,b = divide(mul(10**digits,value),S)
    return "["+fmt(a)+", "+fmt(b)+"]"


def certify():
    seeds = (378000411664129,745704178350839,1330276030487287)
    last = Q(0)
    for center,sign in zip(seeds,(1,-1,1)):
        a,b = Q(center-1,10**16),Q(center+1,10**16)
        check(last<a<b,"disjoint positive brackets")
        left,_ = shoot(a,a)
        right,_ = shoot(b,b)
        _,integrated = shoot(a,b)
        check(mul(-sign,left)[0]>0 and mul(sign,right)[0]>0,"opposite displacements")
        check(mul(sign,integrated)[0]>0,"hyperbolicity")
        print("u bracket",a,b)
        print("left gap ",decimal_box(left,30))
        print("right gap",decimal_box(right,30))
        print("log multiplier",decimal_box(integrated,13))
        print("repelling" if sign>0 else "attracting")
        last = b
    print("Certified at least three distinct hyperbolic positive limit cycles.")


if __name__ == "__main__":
    for src,dst,rate in NETWORK:
        print(src,"->",dst,"at",rate)
    certify()
