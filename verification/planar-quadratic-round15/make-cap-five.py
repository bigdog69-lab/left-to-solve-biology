#!/usr/bin/env python3
"""Generate two separate polynomial trapping annuli in rational charts.

Run with Python 3.9 or newer, using only the standard library.

    python3 make-cap-five.py > BarrierFive.lean
    python3 make-cap-five.py --check BarrierFive.lean

The first command emits the Lean witness. The second compares an existing
file with a fresh generation, without changing the file. Both verify
the derivative signs and bounds in CapFive.md with exact fractions. Lean verifies the chart
identities, polynomial errors and oval signs independently.
"""
import argparse
from fractions import Fraction as Q
from math import comb, ceil, lcm
from pathlib import Path

def chart(F, z):
    """Normalize a focus of a rational quadratic vector field.

    Use the change of coordinates z + M·(u,w) and a positive clock k,
    giving linear part ((T, 1), (-B, T)) with B between 1/4 and 1.
    """
    x,y = z
    for i,j,h,d,e,g in F:
        assert i*x*x+j*x*y+h*y*y+d*x+e*y+g == 0
    (a,b),(c,d) = [(2*i*x+j*y+f,j*x+2*h*y+g) for i,j,h,f,g,_ in F]
    T = (a+d)/2
    A = a-T
    omega2 = -A*A-b*c
    assert omega2 > 0
    k=Q(1)
    while omega2 > k*k: k*=2
    while 4*omega2 < k*k: k/=2
    if abs(c) >= abs(b):
        X,Y = Q(1),Q(0)
    else:
        X,Y = Q(0),Q(1)
    U,V = -k*(A*X+b*Y)/omega2, -k*(c*X-A*Y)/omega2
    det=X*V-Y*U
    (p,q)= [(i*X*X+j*X*Y+h*Y*Y,2*i*X*U+j*(X*V+Y*U)+2*h*Y*V,
             i*U*U+j*U*V+h*V*V) for i,j,h,*_ in F]
    first = [(V*i-U*j)/(det*k) for i,j in zip(p,q)]
    second = [(-Y*i+X*j)/(det*k) for i,j in zip(p,q)]
    size = sum(abs(a) for a in first+second)
    scale = Q(1)
    while size * scale > 10: scale/=2
    return (k, tuple(scale*i for i in [X,U,Y,V]), T/k, omega2/(k*k),
            [[scale*a for a in f] for f in (first,second)])


def quadratic(row,v,n):
    """Degree n in the derivative of a degree n-1 polynomial."""
    out=[Q(0)]*(n+1)
    for j,h in enumerate(row):
        for i in range(3):
            if j<n-1: out[j+i]+=(n-1-j)*h*v[0][i]
            if j>0: out[j-1+i]+=j*h*v[1][i]
    return out


def forms(B,v):
    """Solve homological equations in degrees three and four."""
    rows = {2:[1,0,1/B]}
    for n in (3,4):
        error = quadratic(rows[n-1],v,n)
        def sweep(t):
            row=[t if n==3 else 0]
            for j in range(n+1):
                d = (n-j+1)*row[j-1] if j else 0
                c = t*comb(2,j//2)/B**(j//2) if n==4 and j%2==0 else 0
                row.append((error[j]+d-c)/(B*(j+1)))
            return row
        a,b = sweep(Q(0))[-1],sweep(Q(1))[-1]
        t = a/(a-b)
        row = sweep(t)
        assert row[-1]==0
        rows[n]=row[:-1]
    return rows,t


def certificate(F,z,scale):
    """Clear denominators, round the auxiliary energy, bound every residual.

    p[n][j] is the integer coefficient of u^(n-j) w^j after scaling by S.
    C[n] multiplies radius^n in the radial model of S times the derivative.
    E[n] bounds the sum of absolute coefficients of the remaining terms.
    """
    k, M, T, B, v = chart(F,z)
    rows, t = forms(B,v)
    assert T*t < 0, (float(T),float(t))
    S=10**scale
    D=lcm(*(c.denominator for c in [T,B,*v[0],*v[1]]))
    p={n:[round(c*S) for c in rows[n]] for n in rows}
    J=p[2][2]
    assert S <= J <= 4*S
    C={2:round(2*T*S),4:round(t*S)}
    E={}
    for n in range(2,6):
        row=p.get(n,[0]*(n+1))
        e=quadratic(p[n-1],v,n) if n>2 else [Q(0)]*3
        for i in range(n+1):
            e[i]+=T*n*row[i]
            if i>0: e[i]+=(n-i+1)*row[i-1]
            if i<n: e[i]-=B*(i+1)*row[i+1]
            if n%2==0 and i%2==0:
                e[i]-=C[n]*comb(n//2,i//2)*Q(J,S)**(i//2)
        E[n]=ceil(sum(map(abs,e)))
    def passes(i,sign):
        l,h=Q(99,100*10**i),Q(101,100*10**i)
        return sum(min(sign*C.get(n,0)*l**n,sign*C.get(n,0)*h**n)-E[n]*h**n
                   for n in range(2,6))>0
    sign=1 if T>0 else -1
    assert passes(14,-sign)
    inner=next(i for i in range(15,scale+2) if passes(i,sign))
    # Numerical bounds quoted in CapFive.md, all in exact arithmetic.
    assert k == Q(1, 2**149) and inner == 22
    assert 710*S < sign*C[2]*10**45 < 716*S
    assert 122*S < -sign*C[4]*100 < 123*S
    assert E[2]*10**90 <= 2*S and E[3]*10**41 <= 2*S
    assert E[4]*10**41 <= 5*S and E[5] <= 317*S
    return k,M,D,T,B,v,S,p,C,E,sign,inner

def atom(x):
    x=Q(x)
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'


def lean_chart(F,z,tag,scale):
    k,M,D,T,B,v,S,p,C,E,s,inner=certificate(F,z,scale)
    items = [('D',D),('nu',T*D),('k',D),('B',B*D)]
    for row,h in zip(('U','V'),v):
        items += [(row+i,D*x) for i,x in zip('₀₁₂',h)]
    items += [('J',p[2][2]),('S',S)]
    out=f'''namespace {tag}

def center : Plane := ({atom(z[0])},{atom(z[1])})
def basis : Mat := ⟨{','.join(atom(m) for m in M)}⟩

def data : Data where
'''
    for label,i in items:
        assert i==int(i)
        out+=f'  {label} := {int(i)}\n'
    out+='  terms := fun\n'
    for n in [3,4]:
        out+=f'    | {n}, j => [{", ".join(map(str,p[n]))}].getD j 0\n'
    out+='    | _, _ => 0\n'
    for fn,vals in [('c',{1:C[2],2:C[4]}),('E',E)]:
        out+=f'  {fn} := fun\n'
        for key,value in vals.items():
            out+=f'    | {key} => {value}\n'
        out+='    | _ => 0\n'
    out+=f'''
theorem valid : data.Good := by decide +kernel

theorem velocity (z : Plane) :
    system.eval (basis.apply z + center) =
      ({atom(k)} : ℝ) • basis.apply ((data.field 1).eval z) := by
  apply Prod.ext <;>
    norm_num [system,basis,center,Mat.apply,FourCycles.Field.eval,Poly.eval,
      data,Data.field] <;> ring

theorem confined : InBox system center (1/10^47) := by
  apply trapped data system center basis {atom(k)} (1/10^47) ({s})
    (1/10^{inner}) (1/10^14) valid (by norm_num) (by positivity) (by norm_num)
    (by norm_num [Data.R]) _ _ (by norm_num [basis,Mat.det]) (by norm_num)
    velocity (by norm_num [basis,Data.R]) (by norm_num [basis,Data.R])
    (by norm_num [center]) (by norm_num [center])
  all_goals
    apply data.outward valid (by norm_num) (by positivity)
    norm_num [Data.margin,Data.lower,Data.coeff,data,min_def]

end {tag}
'''
    return out


def five():
    """An exact mass-action witness with five reactions and product bound five."""
    w = Q(1, 10**45)
    h = 1 - w*w
    d = 1 + Q(1, 10**42)
    v = 1 + w*d
    F = [(Q(1,4),-1,h,0,0,0), (Q(1,4),-1,2*h,0,-h*(1+v),h*v)]
    z = [(2*(1-w),Q(1)), (2*v*(1+w),v)]
    reactions = [
        ('xx', (3, 1), Q(1,4)),
        ('xy', (0, 0), 1),
        ('yy', (1, 4), h),
        ('y', (0, 0), h*(1+v)),
        ('empty', (0, 1), h*v),
    ]
    return F, z, reactions


def lean(F,z,reactions):
    F=[tuple(map(Q,a)) for a in F]
    bound = max(x+y for _,(x,y),_ in reactions)
    out='''import NestTransport

/-!
# A rational mass-action example with separated positive cycles

Generated by make-cap-five.py. The chart equations, annular signs, positivity
and exact counts are checked below by Lean.
-/
namespace Chemical.Nests.CapFive
open FourCycles Perko Barriers
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

def system : FourCycles.Field :=
  ⟨''' + ',\n   '.join('⟨'+','.join(map(atom,f))+'⟩' for f in F)+'''⟩

'''
    for tag,center in zip(['Left','Right'],z):
        out+=lean_chart(F,center,tag,90)+'\n'
    out+='''theorem apart_system : Apart system.eval :=
  apart Left.confined Right.confined (by norm_num [Left.center,Right.center])

def exampleList : List Reaction :=
  ['''+',\n   '.join(f'⟨.{s},({x},{y}),{atom(t)},by norm_num⟩' for s,(x,y),t in reactions)+''']

theorem field_eq : flow exampleList = system.eval := by
  funext z
  apply Prod.ext <;> norm_num [exampleList, flow, term, counts, system,
    FourCycles.Field.eval, Poly.eval] <;> ring

theorem exact : Apart (flow exampleList) := by
  rw [field_eq]
  exact apart_system

theorem size : exampleList.length = 5 := rfl

theorem products : ∀ r ∈ exampleList, r.dst.1 + r.dst.2 ≤ '''+str(bound)+''' := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with '''+'|'.join(['rfl']*len(reactions))+''' <;> decide

theorem rational : ∀ r ∈ exampleList, ∃ q : ℚ, (q : ℝ) = r.rate := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with '''+'|'.join(['rfl']*len(reactions))+'\n'
    for _,_,t in reactions:
        out+=f'  · refine ⟨{atom(t)},?_⟩\n    norm_num\n'
    out+='''
#print axioms Chemical.Nests.CapFive.exact
#print axioms Chemical.Nests.CapFive.size
#print axioms Chemical.Nests.CapFive.products
#print axioms Chemical.Nests.CapFive.rational
end
end Chemical.Nests.CapFive
'''
    return out

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, metavar="FILE",
                        help="compare against a previous Lean file")
    args = parser.parse_args()
    result = lean(*five())
    if args.check is None:
        print(result, end="")
    elif args.check.read_bytes() != result.encode("utf-8"):
        raise SystemExit(f"{args.check} differs from the generated witness")
    else:
        print(f"{args.check} matches exactly")


if __name__ == "__main__":
    main()
