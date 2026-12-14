"""Illustration only. Run from this directory with SciPy and Matplotlib."""
from verify9 import Y, NETWORK
from scipy.integrate import solve_ivp
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
mpl.rcParams.update({"font.family":"DejaVu Sans","svg.fonttype":"none",
                     "svg.hashsalt":"order-two","font.size":11})
a, b, c, d = (float(k) for _, _, k in NETWORK)
y0 = float(Y)
m = c-2*d*y0
k = (7*a+2*b-c*y0+4*d*y0)/2
def vector(t, z):
    x,y=z
    return [7*a*x+b*x*x-c*x*y+d*y*y,a*x-2*d*y*y]
def cut(t,z):
    return m*(z[1]-y0)-k*(z[0]-1)
cut.direction=1
fig, ax=plt.subplots(figsize=(9.0,6.0))
fig.subplots_adjust(left=.12, bottom=.19, top=.80, right=.93)
ink="#172D43"
orange="#AC4619"
teal="#007870"
fig.text(.12,.926,"Three nested cycles in four reactions",color=ink,fontsize=19,weight="bold")
fig.text(.12,.868,"The middle orbit attracts nearby trajectories on both sides.",color="#435A6D",fontsize=12)
for j,r in enumerate([.0701045914530079,.2491746643019387,.7955888270709235]):
    z=[1+r,y0+k*r/m]
    sol=solve_ivp(vector,(0,12),z,method="DOP853",events=cut,rtol=1e-12,atol=1e-14,dense_output=True,max_step=.035)
    t=next(t for t in sol.t_events[0] if t>1e-3)
    assert np.max(np.abs(sol.sol(t)-z))<1e-8
    x,y=sol.sol(np.linspace(0,t,420))
    col=teal if j==1 else orange
    ax.plot(x,y,color=col,lw=2.4 if j==1 else 1.9,linestyle="-" if j==1 else (0,(4,2)))
    print("r",r,"period",t,"box",x.min(),x.max(),y.min(),y.max())
ax.scatter([1],[y0],s=22,c=ink,zorder=5)
ax.set_xlabel("Concentration of X",color=ink)
ax.set_ylabel("Concentration of Y",color=ink)
ax.set_axisbelow(True)
ax.grid(color="#e3e9ee",linewidth=.8)
for s in ("right","top"):
    ax.spines[s].set_visible(False)
for s in ("left","bottom"):
    ax.spines[s].set_color("#c1cdd8")
ax.tick_params(length=0,pad=7,colors="#435A6D")
ax.margins(x=.06,y=.12)
fig.legend([Line2D([],[],color=orange,ls="--",lw=2),Line2D([],[],color=teal,lw=2.5),
            Line2D([],[],color=ink,marker="o",ls="")],["Repelling","Attracting","Equilibrium"],
           loc="lower left",bbox_to_anchor=(.11,.036),ncol=3,frameon=False,fontsize=10)
fig.text(.93,.063,"Illustration from numerical integration",ha="right",fontsize=9,color="#546D7E")
fig.savefig("portrait.svg",metadata={"Date":None})
