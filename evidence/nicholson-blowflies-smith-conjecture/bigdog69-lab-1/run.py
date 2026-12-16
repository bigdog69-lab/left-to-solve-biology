"""Uniform large-c certificate for Smith's conjecture. Exact integer intervals.

With --list, print one complete natural-number witness per amplitude cell.
Lean checks all inequalities independently and proves the area formula.
"""
import json
import sys
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache

Q=10**6
REDUCE=16*Q**2
NORMAL=600*REDUCE**5
T=NORMAL**16
F=Q**3

@lru_cache(maxsize=80000)
def _numerator(x,upper):
    if not (0<=x<=REDUCE):
        raise ArithmeticError(('feedback argument out of bounds',x))
    n=NORMAL+600*x*REDUCE**4+300*x**2*REDUCE**3+100*x**3*REDUCE**2+25*x**4*REDUCE
    return (n+(6*x**5 if upper else 0))**16

def _ceil(p,q):
    return -(-p//q)

def hi(pos,l,u,z):
    """Upper bound satisfying Tail.hiCheck. Also bounds upSec u z if pos."""
    x=(u if pos else l)*z
    if pos:
        if not u: return z
        return _ceil(Q**2*(_numerator(x,True)-T),u*T)
    h=F+1000*u*z
    if not l: return _ceil(h*z,F)
    E=_numerator(x,True)
    return _ceil(h*Q**2*(E-T),F*l*E)

def lo(pos,l,u,z):
    """Lower bound satisfying Tail.loCheck. The l=0 secant is exactly z."""
    x=(l if pos else u)*z
    if pos:
        h=F-1000*u*z
        if h<0: raise ArithmeticError(('lower feedback factor negative',u,z))
        if not l: return h*z//F
        return (h*Q**2*(_numerator(x,False)-T))//(F*l*T)
    if not u: return z
    E=_numerator(x,False)
    return (Q**2*(E-T))//(u*E)


R=1000

def ceildiv(x,y):
    return -(-x//y)

def chart(pos,l,u,A,B,m,n,S):
    K=hi(not pos,l,u,B)
    if K*Q<=R*A:
        raise ValueError("speed")
    start=ceildiv(R*B,Q)+4
    while lo(pos,l,u,start)*Q<=R*B:
        start+=max(1,start//500)
    cuts=[]
    ps=0
    L=0
    j=0
    speeds=[]
    for i in range(1,m+1):
        p=A*i//m
        L+=(p-ps)*(j*Q-R*L)//(K*Q)
        j=lo(pos,l,u,p)
        ps=p
        cuts.append((p,L,j))
        speeds.append(hi(pos,l,u,p))
    losses=[x[1] for x in cuts]
    vv=hi(pos,l,u,A)
    upper=hi(pos,l,u,start)
    lower=lo(pos,l,u,start)
    z=start
    w=0
    M=S*upper
    C=upper
    path=[]
    for i in range(1,n+1):
        t=start+(A-start)*i//n
        c=hi(pos,l,u,t)
        ix=bisect_right(losses,A-z)
        v=speeds[ix] if ix<m else vv
        if min(v,c)<=0 or C>c: raise ValueError("order")
        M+=(S-w)*(c-C)
        w=min(S,w+(Q**2-R*w)*(t-z)//(R*t+Q*v))
        path.append((t,w,c,ix,v))
        z,C=t,c
    return ceildiv(M,Q),(K,start,lower,upper,cuts,path)


ROWS=[(11718, 360), (23436, 360), (35642, 360), (48336, 360), (61518, 360), (72747, 280), (84953, 280), (98135, 280), (112783, 280), (129384, 280), (145497, 224), (160633, 180), (182605, 224), (205553, 180), (230454, 150), (258773, 128), (297835, 128), (342267, 90), (401836, 72), (495586, 60), (661112, 40), (1082010, 20), (1532000, 10)]
S=1530000

def witness(l,u,n):
    h=hi(True,l,u,Q)
    init=ceildiv(S*h,Q)
    b,first=chart(True,l,u,Q,init,12,24,S)
    d,second=chart(True,l,u,Q,b,n//2,n,S)
    end,last=chart(False,l,u,d,Q,n//2,n,S)
    if end>=Q: raise ArithmeticError('contraction failure')
    return (h,init,b,d,first,second,last),end

# Independent replay of the data. All comparisons below are in the natural
# numbers, just as in ScaleBounds, TailPhase and TailBounds.
def require(h):
    if not h:
        raise ArithmeticError("Invalid enclosure or failed phase comparison")


@lru_cache(maxsize=100000)
def enclose(x):
    # Evaluate the two endpoint polynomials by Horner's rule.
    require(x >= 0)
    a = 16*Q*Q
    d = 600*a**5
    p = (((25*x + 100*a)*x + 300*a*a)*x + 600*a**3)*x + d//a
    return (p*a)**16, (p*a + 6*x**5)**16, d**16


def feedback(pos,l,u,z,v,upper):
    require(min(l,u,z,v) >= 0 and l <= u)
    t = u if pos == upper else l
    factor = 1000*u*z
    base = Q**3
    if upper:
        require(t*z <= 16*Q*Q)
    if pos and not upper:
        require(factor <= base)
    if t:
        low,high,den = enclose(t*z)
        e = high if upper else low
        a,b = Q*Q*(e-den), t*(den if pos else e)
    else:
        a,b = z,1
    if pos and not upper:
        a,b = a*(base-factor), b*base
    if not pos and upper:
        a,b = a*(base+factor), b*base
    require(a <= b*v if upper else b*v <= a)


def verify_chart(pos,l,u,A,B,D,body):
    K,start,lower,upper,cuts,path = body
    require(min(K,start,lower,upper,A,B,D) >= 0)
    require(R*A < Q*K and start <= A and R*B < Q*lower)
    feedback(not pos,l,u,B,K,True)
    feedback(pos,l,u,start,lower,False)
    feedback(pos,l,u,start,upper,True)
    p,L,j = 0,0,0
    for q,M,h in cuts:
        require(min(q,M,h) >= 0 and p <= q <= A)
        require(M*K*Q + q*R*L + p*j*Q <= L*K*Q + q*j*Q + p*R*L)
        feedback(pos,l,u,q,h,False)
        p,L,j = q,M,h
    z,w,C,mass = start,0,upper,S*upper
    for t,W,U,ix,v in path:
        require(min(t,W,U,ix,v) >= 0)
        require(z <= t <= A and C <= U and W <= S and v > 0)
        require(W*(R*t+v*Q) + z*Q*Q + R*w*t <= w*(R*t+v*Q) + t*Q*Q + R*w*z)
        feedback(pos,l,u,t,U,True)
        if ix < len(cuts):
            pt,loss,_ = cuts[ix]
            require(A < loss+z)
        else:
            pt = A
        feedback(pos,l,u,pt,v,True)
        mass += (S-w)*(U-C)
        z,w,C = t,W,U
    require(z == A and mass <= Q*D)
    return ceildiv(mass,Q)


def replay():
    l = 0
    total = 0
    maximum = 0
    for u,n in ROWS:
        require(l < u and 0 < n <= 1000)
        w,end = witness(l,u,n)
        h,i,b,d,first,second,last = w
        feedback(True,l,u,Q,h,True)
        require(S*h <= Q*i)
        verify_chart(True,l,u,Q,i,b,first)
        verify_chart(True,l,u,Q,b,d,second)
        contraction = verify_chart(False,l,u,d,Q,Q-1,last)
        require(contraction == end)
        maximum = max(maximum,contraction)
        total += sum(len(t[4])+len(t[5]) for t in (first,second,last))
        if '--list' in sys.argv:
            print(json.dumps([l,u,S,w],separators=(',',':')))
        l = u
    require(S*(Q+R) <= l*Q and l <= 1000*Q)
    print('Amplitude cells',len(ROWS),'levels and steps',total,'maximum contraction',maximum,'/',Q)

    # The single tile's area is independent of its column coordinate.
    # Wide.finite proves that shared vertical edges have zero measure.
    g = Fraction(101,100)
    left, right = Fraction(1501,1000), Fraction(S,Q)
    a = Fraction(1000)
    require(1 < g and 0 < left < right/g and right == Fraction(153,100))
    require(a*left/a == left and (a*g)*(right/(a*g)) == right)
    box = (a*g-a)*(right/(a*g)-left/a)
    require(box == (g-1)*(right/g-left) == Fraction(1399,10100000))
    count = 101000000
    area = count*box
    require(area == 13990)
    print('Rational rectangles',count,'area per rectangle',box)
    print(json.dumps({'interval':[str(area),str(area)]}))


if __name__ == '__main__':
    replay()
