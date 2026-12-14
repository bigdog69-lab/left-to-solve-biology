import TraceLienard
import ThreeJ
import PairOrbit

/-! Convert a full traversal of either normalized field into paired
excursions, retaining the physical divergence integral exactly. -/
namespace Chemical.Three
open FourCycles Set

theorem Lienard.paired {H : FourCycles.Field} {L : Loop H} {z : TwoArcs L}
    {r A s : ℝ} {F f g q : ℝ → ℝ} (v : Lienard z r A f g)
    (h : Positive.Comparison r A s F f g q)
    (cf : ContinuousOn f (Ioi r)) (cg : ContinuousOn g (Ioi r)) :
    ∃ p : Positive.Paired r A F f g,
      p.e.duration - p.i.duration = ∫ t in z.a..z.c, H.trace (L.z t) := by
  obtain ⟨J,dj,hed⟩ := z.jExists (m := fun t => f (L.z t).1) v.db v.hp v.closed
  rw [← hed]
  exact Positive.paired_of_arcs (x := fun t => (L.z t).1)
    h cf cg z.ab z.bc (congrArg Prod.fst z.closed)
    v.lt v.left v.right v.wa v.wb v.wc v.up v.down v.hp v.dx v.dw dj

theorem Nine.paired {c d e A : ℝ} (h : Nine c d e) (hA : c/(1+c) < A) (hA' : A < 1)
    (hf : Positive.f9 c d e A = 0) {L : Loop (f9 c d e)} (z : TwoArcs L)
    (hp : ∀ t, Pos (L.z t)) :
    ∃ p : Positive.Paired (c/(1+c)) A (Positive.F9 c d e) (Positive.f9 c d e) (Positive.g9 c d e),
      p.e.duration - p.i.duration = ∫ t in z.a..z.c, (f9 c d e).trace (L.z t) := by
  have n : Positive.Nine c d e := ⟨h.hc,h.hd.le,h.trace,h.focus,h.arith⟩
  obtain ⟨v⟩ := h.reduce hA hf z hp
  exact v.paired (n.comparison hA hA' hf) n.cf n.cg

theorem Ten.paired {c d e A : ℝ} (h : Ten c d e) (hA : 0 < A) (hA' : A < 1)
    (hf : Positive.f10 c e A = 0) {L : Loop (f10 c d e)} (z : TwoArcs L)
    (hp : ∀ t, Pos (L.z t)) :
    ∃ p : Positive.Paired 0 A (Positive.F10 c e) (Positive.f10 c e) (Positive.g10 c d e),
      p.e.duration - p.i.duration = ∫ t in z.a..z.c, (f10 c d e).trace (L.z t) := by
  have n : Positive.Ten c d e := ⟨h.hc,h.trace,h.det⟩
  obtain ⟨v⟩ := h.reduce hA hf z hp
  exact v.paired (n.comparison hA hA' hf) n.cf n.cg

end Chemical.Three
