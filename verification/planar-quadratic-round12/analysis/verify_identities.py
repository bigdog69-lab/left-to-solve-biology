"""Check rational identities used in three-reactions.md with SymPy."""
import sympy as s
x,y,c,d,e,w,u,v,t,z,m,L = s.symbols("x y c d e w u v t z m L")
p = 1+c
h = d+e
Delta = p*d+e
D0 = p*d-e
C = 2*c+d+p*e
B0 = c*h
tau = 1-c-d
A9 = p*x-c
Q9 = -tau/(x-1)-C/x+B0/x**2
f9 = (-(1+e)+Delta/A9+c**2/A9**2)/p
g9 = Delta*x**2*(x-1)/A9**2
Q10 = -c/x-(1-c-e)*x/(x**2-1)
f10 = (e-1+c/x**2)/p
g10 = D0*(x-1/x)/p**2

def zero(expr):
    if s.cancel(expr) != 0:
        raise ArithmeticError(s.factor(expr))

for case, A, B, R, f, g, Q, scale, trace, det in [
    (9, A9, x**2, d*x**2+e*x*y-h*y, f9, g9, Q9, Delta, tau, Delta),
    (10, p*x, x**2+c, d*x**2-e*x*y+e-d, f10, g10, Q10, D0/p, 1-c-e, 2*D0)
]:
    P = B-A*y
    J = s.Matrix([P,R]).jacobian([x,y]).subs({x:1,y:1})
    zero(J.trace()-trace)
    zero(J.det()-det)
    W = B/A-y
    zero(P/A-W)
    zero((W.diff(x)*P+W.diff(y)*R)/A + g + f*W)
    zero(scale*f/g-Q)
    print("Liénard change, trace, determinant and Q in case",case,"verified.")

zero(((x-1)*Q10).diff(x)+c/x**2+(1-c-e)/(x+1)**2)
zero(((x-1)*Q9).diff(x)-(-(C+B0)*x+2*B0)/x**3)
zero(Q9.subs(x,c/p)+p**2)
zero(Q9.subs(c,0)+tau.subs(c,0)/(x-1)+h/x)
zero(C*c/p-2*B0-c*(2*c-c*d-p*h)/p)
Qt = Q9.subs(x,1/(1-t))
difference = -tau/(u*v)+C-2*B0+B0*(v-u)
zero((Qt.subs(t,v)-Qt.subs(t,-u))/(u+v)-difference)
zero(difference.subs(u,1/c)-c*((-tau)*(1/v-1)+1+c-h*(1-v)))
print("Endpoint, separation and monotonicity identities verified.")

m_expression = 1-c*u+c*v+2*c*(1-d)/d
zero(difference.subs(e,0)-d*m_expression+tau/(u*v))
for z0, factor in [(-u,u),(v,v)]:
    err = Qt.diff(t).subs({t:z0,e:0})-d*(u+v)/factor*(m_expression+c*z0)
    zero(err+(u+v-factor)/factor*difference.subs(e,0))
zero(((1/x**2)/g9).subs(x,1/(1-t))-(1-t)**3*(1+c*t)**2/(Delta*t))
zero((m_expression.subs({u:z/c,d:(1-c)/(1+L)})-m).subs(L,z*v*m/c)
     + (m*(1-c-2*z*v)-(1-c)*(1-z+c*v)-2*c**2)/(1-c))
ratio = ((1+u)**3*(1-c*u)**2/u**2*(c*u-m))/((1-v)**3*(1+c*v)**2/v**2*(m+c*v))
zero(ratio.subs(u,z/c) - v**2*(c+z)**3*(1-z)**2*(z-m)/(c*z**2*(1-v)**3*(1+c*v)**2*(m+c*v)))
print("Exceptional-case identities verified.")
