import OrderedBase

namespace Chemical.Nests
open FourCycles

structure Slice (F : FourCycles.Field) : Prop where
  a : 0 < F.X.xx
  b : F.X.xy < 0
  eq : F.Y.xy = F.X.xy
  c : 0 < F.X.yy
  d : 0 ≤ F.X.x
  e : 0 ≤ F.X.y
  f : 0 ≤ F.X.c
  i : F.Y.yy ≤ 0
  k : F.Y.y ≤ F.X.y

noncomputable def rootY (F : FourCycles.Field) (x : ℝ) : ℝ :=
  (-(F.X.xy*x + F.X.y) + Real.sqrt ((F.X.xy*x + F.X.y)^2 -
    4*F.X.yy*(F.X.xx*x^2 + F.X.x*x + F.X.c)))/(2*F.X.yy)

noncomputable def flux (F : FourCycles.Field) (x y : ℝ) : ℝ :=
  ((2*F.X.xx + F.Y.xy)*x+ F.X.x+ F.Y.y)*y + (F.Y.yy + F.X.xy/2)*y^2

noncomputable def discCoeff (F : FourCycles.Field) (x : ℝ) : ℝ :=
  (2*F.X.xx + F.Y.xy)*x+ F.X.x+ F.Y.y -
    (-F.X.xy/2 - F.Y.yy)*(-F.X.xy*x-F.X.y)/F.X.yy

end Chemical.Nests
