import Three
import FourCycles.Geometry

/-! # Two occupied nests in a coordinate order -/

namespace Chemical.Nests
open FourCycles Chemical.Three

/-- An oriented pair of positive equilibria with nonreal eigenvalues. -/
structure Ordered (F : FourCycles.Field) (p q : Plane) : Prop where
  hp : p ∈ F.good
  hq : q ∈ F.good
  mp : Pos p
  mq : Pos q
  hx : p.1 < q.1
  hy : p.2 < q.2
  rot : q.2 * p.1 < p.2 * q.1
  py : 0 < F.X.dy p
  qx : 0 < F.Y.dx q
  px : F.Y.dx p < 0
  qy : F.X.dy q < 0
  xy : F.X.xy < 0
  yx : F.Y.xy < 0
  c : 0 < F.Y.c
  signs : FaceSigns F
  rp : F.rotation p p < 0
  rq : 0 < F.rotation q q

end Chemical.Nests
