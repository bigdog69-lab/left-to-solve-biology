"""Independent nonrigorous first-return check of the wider five-channel family.

Requires scipy. Both charts use the local counterclockwise time direction.
At q local time runs opposite to the physical time.
"""
from math import sin, cos, exp, pi, sqrt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

mu=2.0**-10
w=mu/8
h=1-w*w
d=1+mu
v=1+w*d

def local(chart, u, z):
    # Factor A so both local origins are exact zeros in floating point.
    eps, alpha = (1,1.) if chart=='p' else (-1,v)
    s=u+z
    A=(u-eps*w*s)*(u+eps*w*s-2*alpha)
    W=-A/2
    U=W-h*s*(d+s)
    div=alpha-u-2*eps*w*(alpha-eps*w*s)-h*(d+2*s)
    return U,W,div

def first_return(chart, initial, step):
    def fun(theta, state):
        r, _, _ = state
        c,s=cos(theta),sin(theta)
        U,W,div=local(chart, r*c, r*s)
        inv_speed=r/(c*W-s*U)
        assert inv_speed>0
        return [(c*U+s*W)*inv_speed, inv_speed, div*inv_speed]
    trajectory=solve_ivp(fun,(0,2*pi),[initial,0.,0.],rtol=3e-14,atol=1e-16,
        method='DOP853',max_step=step)
    assert trajectory.success
    r,T,log_multiplier=trajectory.y[:,-1]
    return r-initial, T, log_multiplier

def measure(chart, step):
    def displacement(r): return first_return(chart,r,step)[0]
    left,right=sqrt(mu)/2,1.7*sqrt(mu)
    assert displacement(left)<0<displacement(right)
    root=brentq(displacement,left,right,xtol=5e-16)
    residual, period, exponent = first_return(chart,root,step)
    delta=1e-6
    derivative=1+(displacement(root+delta)-displacement(root-delta))/(2*delta)
    assert abs(exp(exponent)-derivative)<1e-8
    assert abs(residual)<1e-13
    print(f'{chart}, step {step}, ray u={root:.15g} z=0; period={period:.15g}; '
          f'local exponent={exponent:.15g}; local multiplier={exp(exponent):.15g}; '
          f'physical multiplier={exp(exponent if chart=="p" else -exponent):.15g}; '
          f'residual={residual:.3g}; finite diff={derivative:.15g}',flush=True)
    return root,period,exponent

if __name__=='__main__':
    for chart in ('p','q'):
        for step in (0.2,0.1,0.05):
            measure(chart,step)
