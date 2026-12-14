import FourCycles.DistributionProof
import Mathlib.Tactic.FieldSimp

/-!
# Matching positions on a physical cycle

A third equilibrium in the occupied half-plane cannot lie between
the two positions of an equal-force, equal-height match.
-/
namespace Chemical
open FourCycles Set FourCycles.Saddle
noncomputable section

theorem root_data {p : Params} (hp : p.saddleRange) {z : Plane} (he : p.field.eval z = 0) :
    z.2 ≠ 0 ∧ z.1 = p.xNull z.2 ∧ p.R z.2 = 0 := by
  have h := congrArg Prod.snd he
  rw [p.field_eval] at h
  change z.1*z.2+p.A/(1+2*p.q)=0 at h
  have hz : z.2 ≠ 0 := by
    intro z0
    rw [z0,mul_zero,zero_add] at h
    exact div_ne_zero hp.1.ne' hp.2.2.2 h
  have hx : z.1 = p.xNull z.2 := by
    rw [Params.xNull, eq_div_iff (mul_ne_zero hp.2.2.2 hz)]
    have hh := eq_neg_of_add_eq_zero_left h
    rw [← neg_div] at hh
    linear_combination (eq_div_iff hp.2.2.2).mp hh
  refine ⟨hz,hx,?_⟩
  have ee := p.field_nullcline hz
  rw [← hx, Prod.mk.eta, he] at ee
  exact congrArg Prod.fst ee.symm

theorem match_outside {p : Params} (hp : p.saddleRange) {m z : Plane}
    (hm : 0 < m.2) (hu : m ∈ p.field.marks) (hz : p.field.eval z = 0) (hne : z ≠ m) :
    ∃ (f : Flights p) (t : ℝ), t ∈ Ioo 0 (min f.i.h f.e.h) ∧
      W p (f.l t) = W p (f.n t) ∧ (z.2 ≤ f.l t ∨ f.n t ≤ z.2) := by
  obtain ⟨Γ,hΓ⟩ := hu
  obtain ⟨L,rfl,⟨d⟩⟩ := arcs_of_nest hp hm hΓ
  obtain ⟨s⟩ := hor.nonempty_span L (hor_T p)
  have hs := restoring_signs L hp.2.2.2 d.pos s m hΓ.2.2 hΓ.2.1
  obtain ⟨_,hx,hr⟩ := root_data hp hz
  have hne' : z.2 ≠ m.2 := by
    intro e
    exact hne (Prod.ext (hx.trans ((congrArg p.xNull e).trans (root_data hp hΓ.2.1).2.1.symm)) e)
  let f := d.paired hp
  obtain ⟨t,ht,he⟩ := f.common.equal_force
  have ht' : t ∈ Ioo 0 (min f.i.h f.e.h) := by rwa [min_comm]
  refine ⟨f,t,ht',he.symm,?_⟩
  have hlo : (L.z s.a).2 ≤ f.l t := by
    have ll : t ∈ Ioc 0 (height p d.lo) := ⟨ht'.1,ht'.2.le.trans (min_le_left _ _)⟩
    exact (show (L.z s.a).2 ≤ (L.z d.a).2 from by simpa only [Perko.Chart.height] using s.lo d.a).trans
      (left_spec p hp (d.pos d.a) d.middle.1 ll).1
  have hhi : f.n t ≤ (L.z s.b).2 := by
    have rr : t ∈ Ioc 0 (height p d.hi) := ⟨ht'.1,ht'.2.le.trans (min_le_right _ _)⟩
    exact (right_spec p hp d.middle.2 rr).2.1.trans (by simpa only [Perko.Chart.height,TwoArcs.hi,TwoArcs.y] using s.hi d.b)
  by_contra! hh
  rcases lt_or_gt_of_ne hne' with h|h
  · exact (hs.1 _ ⟨hlo.trans hh.1.le,h⟩).ne' hr
  · exact (hs.2 _ ⟨h,hh.2.le.trans hhi⟩).ne hr

theorem represent_pair {p : Params} {m n : Plane}
    (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0)
    (hstrong : p.θ = 0 → p.α ≠ 0 ∨ p.β ≠ 0)
    (hm : 0 < m.2) (hn : n.2 < 0) (hu : m ∈ p.field.marks) (hl : n ∈ p.field.marks) :
    ∃ b : FourCycles.Positive.Profile, FourCycles.Positive.Represents p b := by
  have hp := p.saddleRange_of_positive hA hq hk
  have up := regular_nest hp hm
  have dn := regular_nest (p.flipped_range hp)
    (show 0 < (p.flipPoint n).2 from div_pos (neg_pos.mpr hn) hA)
  have s := PositiveChart.of_regular hA up dn
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hl
  obtain ⟨v⟩ := s.up.flight x hx
  obtain ⟨w⟩ := s.down.flight y hy
  obtain ⟨ρ, hr, hρ⟩ := v.root hq hk hA
  obtain ⟨z, hz, he⟩ := w.root hq hk (one_div_pos.mpr hA)
  have hneg : FourCycles.Positive.correction p (-(p.A * z)) = 0 := by
    rw [FourCycles.Positive.correction_flip p hA, div_eq_zero_iff, neg_mul] at he
    exact he.resolve_right (pow_ne_zero _ hA.ne')
  exact FourCycles.Positive.represents_of_roots p hq hk hA hθ hstrong
    hr (mul_pos hA hz) hρ hneg
end
end Chemical
