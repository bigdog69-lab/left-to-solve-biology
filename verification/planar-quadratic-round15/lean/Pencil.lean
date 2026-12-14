import FourCycles.Geometry
import FourCycles.Orbits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue

/-!
# A transverse line for two equilibria

On the chord through the two equilibria, the quadratic vector field is
parallel to a fixed vector. A second line through the open segment has
the same property. If there are no further zeros, all velocities on the
second line have the same orientation as on the open segment.
-/
namespace Chemical
open FourCycles
noncomputable section
namespace Pencil

def J (F : Field) (a v : Plane) : Plane := (F.X.tangent a v, F.Y.tangent a v)

theorem tangent_det (F : Field) (a d v : Plane) :
    wedge (J F a d) (J F a v) = F.det a * wedge d v := by
  simp only [wedge, J, Poly.tangent, Field.det]
  ring

theorem cross_mix (F : Field) (d v : Plane) :
    2 * wedge (F.quad.eval d) (J F.quad d v) = F.H d * wedge d v := by
  have h : J F.quad d d = (2:ℝ) • F.quad.eval d := by
    ext <;> simp [J, Poly.tangent, Field.quad, Field.eval, Poly.quad,
      Poly.dx, Poly.dy, Poly.eval] <;> ring
  rw [Field.H, ← tangent_det, h]
  simp [wedge]
  ring

theorem mixed_comm (F : Field) (d v : Plane) : J F.quad d v = J F.quad v d := by
  ext <;> simp [J, Poly.tangent, Field.quad, Poly.quad, Poly.dx, Poly.dy] <;> ring

theorem field_add (F : Field) (a v : Plane) (t : ℝ) :
    F.eval (a + t • v) = F.eval a + t • J F a v + t^2 • F.quad.eval v := by
  ext <;> simp [J, Poly.tangent, Field.quad, Field.eval, Poly.quad,
    Poly.dx, Poly.dy, Poly.eval] <;> ring

theorem on_segment (F : Field) (a b v : Plane) (s : ℝ) :
    J F (a + s • (b-a)) v = (1-s) • J F a v + s • J F b v := by
  ext <;> simp [J, Poly.tangent, Poly.dx, Poly.dy] <;> ring

theorem chord {F : Field} {a b : Plane} (ha : F.eval a = 0) (hb : F.eval b = 0) :
    J F a (b-a) = -F.quad.eval (b-a) ∧ J F b (b-a) = F.quad.eval (b-a) := by
  have hu := field_add F a (b-a) 1
  have hv := field_add F b (b-a) (-1)
  simp [ha, hb, add_comm a] at hu
  simp [ha, hb, sub_eq_add_neg, add_comm b] at hv
  rw [add_comm (-a) b, ← sub_eq_add_neg] at hv
  exact ⟨eq_neg_of_add_eq_zero_left hu.symm, (neg_add_eq_zero.mp hv.symm)⟩

theorem parallel {g w : Plane} (hg : g ≠ 0) (hw : wedge g w = 0) :
    ∃ c : ℝ, w = c • g := by
  unfold wedge at hw
  by_cases hx : g.1 = 0
  · have hy : g.2 ≠ 0 := fun h => hg (Prod.ext hx h)
    refine ⟨w.2/g.2, ?_⟩
    rw [hx, zero_mul, zero_sub, neg_eq_zero] at hw
    exact Prod.ext (by simp [hx, (mul_eq_zero.mp hw).resolve_left hy]) (by simp [hy])
  · refine ⟨w.1/g.1, Prod.ext (by simp [hx]) ?_⟩
    change w.2 = w.1 / g.1 * g.2
    field_simp
    linarith

theorem cross_lin (d w v : Plane) (a b : ℝ) :
    wedge d (a • w + b • v) = a * wedge d w + b * wedge d v := by
  simp [wedge]
  ring

theorem rotate {d : Plane} (hd : d ≠ 0) : 0 < wedge d (-d.2,d.1) := by
  by_cases hx : d.1 = 0
  · have hy : d.2 ≠ 0 := fun h => hd (Prod.ext hx h)
    simp [wedge, hx, mul_self_pos.mpr hy]
  · change 0 < d.1 * d.1 - d.2 * -d.2
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg d.2]

theorem transverse {F : Field} (definite : F.positiveDefinite)
    {d : Plane} (hd : d ≠ 0) :
    ∃ v : Plane, 0 < wedge d v ∧ ∃ c : ℝ, c < 0 ∧ F.quad.eval v = c • F.quad.eval d := by
  let g := F.quad.eval d
  let w := (-d.2,d.1)
  have hpos : 0 < wedge g (J F.quad d w) := by
    have h := cross_mix F d w
    have hw := mul_pos (definite d hd) (rotate hd)
    exact pos_of_mul_pos_right (h.symm ▸ hw) (by norm_num)
  have hg : g ≠ 0 := by
    intro hz
    simp [hz, wedge] at hpos
  let r := -(wedge g (F.quad.eval w)) / wedge g (J F.quad d w)
  let v := w + r • d
  have hv : 0 < wedge d v := by
    have he : wedge d v = wedge d w := by simp [v, wedge]; ring
    exact he.symm ▸ rotate hd
  have hv0 : v ≠ 0 := by intro hz; simp [hz, wedge] at hv
  have hvp : wedge g (F.quad.eval v) = 0 := by
    have h := field_add F.quad w d r
    have hq : F.quad.quad = F.quad := rfl
    rw [hq, mixed_comm] at h
    unfold v
    rw [h]
    have hr : r * wedge g (J F.quad d w) = -wedge g (F.quad.eval w) :=
      div_mul_cancel₀ _ hpos.ne'
    change wedge g (_ + r • _ + r^2 • g) = 0
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hr ⊢
    linarith only [hr]
  obtain ⟨c,hc⟩ := parallel hg hvp
  have h1 := cross_mix F v d
  have h2 := cross_mix F d v
  have h3 : wedge v d = -wedge d v := by simp [wedge]; ring
  rw [h3,hc,mixed_comm] at h1
  have h4 : wedge (c • g) (J F.quad d v) = c * wedge g (J F.quad d v) := by
    simp [wedge]; ring
  rw [h4] at h1
  change 2 * wedge g _ = _ at h2
  have hn : c * (F.H d * wedge d v) < 0 := by
    rw [← h2, ← mul_assoc, mul_comm c (2:ℝ), mul_assoc, h1]
    exact mul_neg_of_pos_of_neg (definite _ hv0) (neg_lt_zero.mpr hv)
  exact ⟨v,hv,c,neg_of_mul_neg_left hn (mul_pos (definite _ hd) hv).le,hc⟩

theorem middle {F : Field} {a b : Plane} (ha : a ∈ F.good)
    (hb : b ∈ F.good) (hne : a ≠ b) (v : Plane) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∃ m : ℝ, J F (a + s • (b-a)) v = m • F.quad.eval (b-a) := by
  let d := b-a
  let g := F.quad.eval d
  obtain ⟨ha',hb'⟩ := chord ha.1 hb.1
  have hg : g ≠ 0 := by
    intro h
    have hrot := good_rotation hb (sub_ne_zero.mpr hne.symm)
    have hzero : J F b d = 0 := hb'.trans h
    change 0 < _ * wedge d (J F b d) at hrot
    simp [hzero,wedge] at hrot
  have hA : wedge g (J F a v) = -F.det a * wedge d v := by
    have he := tangent_det F a d v
    change J F a d = -g at ha'
    rw [ha'] at he
    simp [wedge] at he ⊢
    linarith only [he]
  have hB : wedge g (J F b v) = F.det b * wedge d v := by
    change J F b d = g at hb'
    rw [← hb', tangent_det]
  have hpos := add_pos (good_det ha) (good_det hb)
  let s := F.det a / (F.det a + F.det b)
  refine ⟨s,div_pos (good_det ha) hpos,(div_lt_one hpos).mpr (lt_add_of_pos_right _ (good_det hb)),
      parallel hg ?_⟩
  rw [on_segment, cross_lin, hA, hB]
  unfold s
  field_simp
  ring

theorem avoids {a b v : Plane} {s : ℝ} (h : 0 < wedge (b-a) v)
    (hs : 0 < s) (hs' : s < 1) (t : ℝ) :
    a + s • (b-a) + t • v ≠ a ∧ a + s • (b-a) + t • v ≠ b := by
  have hh : wedge (b-a) (a + s • (b-a) + t • v - a) = t * wedge (b-a) v := by
    simp [wedge]; ring
  have hs0 : b-a ≠ 0 := by intro hz; simp [hz,wedge] at h
  constructor
  · intro he
    rw [he, sub_self, show wedge (b-a) 0 = 0 by simp [wedge]] at hh
    have ht := (mul_eq_zero.mp hh.symm).resolve_right h.ne'
    rw [ht,zero_smul,add_zero,add_eq_left] at he
    exact smul_ne_zero hs.ne' hs0 he
  · intro he
    rw [he, show wedge (b-a) (b-a) = 0 by simp [wedge]; ring] at hh
    have ht := (mul_eq_zero.mp hh.symm).resolve_right h.ne'
    rw [ht,zero_smul,add_zero,add_comm,← eq_sub_iff_add_eq] at he
    exact smul_ne_zero (sub_ne_zero.mpr hs'.ne) hs0 (by rw [sub_smul,one_smul,he,sub_self])

end Pencil

open Pencil in
theorem secondLine {F : Field} (definite : F.positiveDefinite)
    {a b : Plane} (ha : a ∈ F.good) (hb : b ∈ F.good) (hne : a ≠ b)
    (uniq : ∀ z : Plane, F.eval z = 0 → z = a ∨ z = b) :
    ∃ (s : ℝ) (v : Plane), 0 < s ∧ s < 1 ∧
      0 < (b.1-a.1)*v.2-(b.2-a.2)*v.1 ∧
      (∃ c : ℝ, c < 0 ∧ F.quad.eval v = c • F.quad.eval (b-a)) ∧
      (∀ t : ℝ, ∃ k : ℝ, k < 0 ∧ F.eval (a + s • (b-a) + t • v) = k • F.quad.eval (b-a)) := by
  obtain ⟨v,hv,c,hc,hvq⟩ := transverse definite (sub_ne_zero.mpr hne.symm)
  obtain ⟨s,hs,h1,m,hm⟩ := middle ha hb hne v
  refine ⟨s,v,hs,h1,hv,⟨c,hc,hvq⟩,?_⟩
  let f := fun (t : ℝ) => s*(s-1) + m*t + c*t^2
  have he (t : ℝ) : F.eval (a + s • (b-a) + t • v) = f t • F.quad.eval (b-a) := by
    rw [field_add, hm, hvq, field_add, ha.1, (chord ha.1 hb.1).1]
    ext <;> simp [f] <;> ring
  intro t
  refine ⟨f t,?_,he t⟩
  by_contra! hn
  have hh : Continuous f := by unfold f; fun_prop
  have h0 : f 0 ≤ 0 := by simpa [f] using (mul_neg_of_pos_of_neg hs (sub_neg.mpr h1)).le
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 t hh (show (0:ℝ) ∈ Set.Icc (f 0) (f t) from ⟨h0,hn⟩)
  have hz := he u
  rw [hu,zero_smul] at hz
  exact (uniq _ hz).elim (avoids hv hs h1 u).1 (avoids hv hs h1 u).2

end
end Chemical
