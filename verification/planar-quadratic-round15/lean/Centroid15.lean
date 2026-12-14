import Moments15
import WeakPersistence

/-!
# A zero-trace point for each occupied nest

At the area centroid the rotation of the linearized field is definite
with the same sign as at the surrounded point. The trace vanishes there.
This uses strict positivity of an integral of squared normal velocity.
-/
namespace Chemical.Nests
open FourCycles Set Chemical.Three intervalIntegral
variable {F : FourCycles.Field} {p q : Plane}
namespace Moments

theorem integral_trace (L : Loop F) (p : Plane) (ha : area L p ≠ 0) :
    F.trace (center L p) = 0 := by
  have x := green L p (1,0) ha F.X
  have y := green L p (0,1) ha F.Y
  simp only [normal,wedge,Field.eval,Poly.tangent,one_mul,zero_mul,mul_one,mul_zero,
    sub_zero,zero_sub,add_zero,zero_add,mul_neg,integral_neg] at x y
  simp_rw [mul_comm (F.Y.eval _)] at y
  apply (mul_eq_zero.mp (show area L p * F.trace (center L p) = 0 from ?_)).resolve_left ha
  unfold Field.trace
  linarith only [x,y]

theorem normal_ne (L : Loop F) (v : Plane) (hv : v ≠ 0) :
    ∃ t ∈ Icc (0:ℝ) L.T, normal F v (L.z t) ≠ 0 := by
  suffices ∃ t, normal F v (L.z t) ≠ 0 by
    obtain ⟨t,ht⟩ := this
    obtain ⟨u,hu,he⟩ := L.per.exists_mem_Ioc L.pos t 0
    rw [zero_add] at hu
    exact ⟨u,⟨hu.1.le,hu.2⟩,he ▸ ht⟩
  by_cases hx : v.1 = 0
  · obtain ⟨t,ht⟩ := Frame.Loop_max L Prod.snd continuous_snd
    have hm : IsLocalMax (fun s => (L.z s).2) t := Filter.Eventually.of_forall ht
    have hy : (F.eval (L.z t)).2 = 0 := hm.hasDerivAt_eq_zero (L.ode t).snd
    have hn : (F.eval (L.z t)).1 ≠ 0 := fun h => L.regular t (Prod.ext h hy)
    have hw : v.2 ≠ 0 := fun h => hv (Prod.ext hx h)
    exact ⟨t,by simp [normal,wedge,hx,hw,hn]⟩
  · obtain ⟨t,ht⟩ := Frame.Loop_max L Prod.fst continuous_fst
    have hm : IsLocalMax (fun s => (L.z s).1) t := Filter.Eventually.of_forall ht
    have hu : (F.eval (L.z t)).1 = 0 := hm.hasDerivAt_eq_zero (L.ode t).fst
    have hn : (F.eval (L.z t)).2 ≠ 0 := fun h => L.regular t (Prod.ext hu h)
    exact ⟨t,by simp [normal,wedge,hu,hx,hn]⟩

theorem integral_turn (L : Loop F) (p : Plane) (ha : area L p ≠ 0) (v : Plane) (hv : v ≠ 0) :
    0 < area L p * F.rotation (center L p) v := by
  have hz := L.continuous
  have hn : Continuous (fun t => normal F v (L.z t)) := by
    unfold normal wedge Field.eval Poly.eval
    fun_prop
  have hc (R : Poly) : Continuous (fun t => R.eval (L.z t) * normal F v (L.z t)) := by
    unfold Poly.eval
    fun_prop
  have h : 0 < ∫ t in (0:ℝ)..L.T, v.1 * (F.Y.eval (L.z t)*normal F v (L.z t)) -
          v.2 * (F.X.eval (L.z t)*normal F v (L.z t)) := by
    have he (z : Plane) : v.1 * (F.Y.eval z*normal F v z) -
          v.2 * (F.X.eval z*normal F v z) = normal F v z ^ 2 := by
      unfold normal wedge Field.eval
      ring
    simp_rw [he]
    obtain ⟨t,ht,hv'⟩ := normal_ne L v hv
    exact integral_pos L.pos (hn.pow 2).continuousOn (fun _ _ => sq_nonneg _)
      ⟨t,ht,sq_pos_of_ne_zero hv'⟩
  rw [integral_sub (((hc F.Y).const_mul v.1).intervalIntegrable _ _)
    (((hc F.X).const_mul v.2).intervalIntegrable _ _),integral_const_mul,
    integral_const_mul, green L p v ha, green L p v ha] at h
  unfold Field.rotation
  linarith only [h]

theorem weighted_pos (L : Loop F) (p : Plane) (hp : p ∈ F.marks)
    (hs : Surrounds (range L.z) p) (t : ℝ) : 0 < F.Y.dx p * weight L p t := by
  obtain ⟨B,hB⟩ := radial_frame F
  have hch : L.z t ∈ B.chords L := ⟨t,t,rfl,rfl,le_rfl,le_rfl⟩
  have hne : L.z t ≠ p := fun he => hs.1 ⟨t,he⟩
  have he := ((disk_marks F).subset_good hp).1
  unfold weight
  rw [← mul_div_assoc]
  exact div_pos (B.chords_angular hB L hs he hch hne) (by norm_num)

theorem mean_pos (L : Loop F) (p : Plane) (hp : p ∈ F.marks)
    (hs : Surrounds (range L.z) p) {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ t, 0 < f t) :
    0 < F.Y.dx p * ∫ t in (0:ℝ)..L.T, weight L p t * f t := by
  have he (t : ℝ) : 0 < F.Y.dx p * (weight L p t * f t) := by
    rw [← mul_assoc]
    exact mul_pos (weighted_pos L p hp hs t) (hf t)
  rw [← integral_const_mul]
  exact integral_pos L.pos (((wt_cont L p).mul hc).const_mul _).continuousOn
    (fun t _ => (he t).le) ⟨0,⟨le_rfl,L.pos.le⟩,he 0⟩

end Moments
open Moments

theorem centroid (hm : p ∈ F.marks) (hp : Pos p) (hi : inward F.eval) :
    ∃ u : Plane, Pos u ∧ F.trace u = 0 ∧ ∀ v : Plane, v ≠ 0 → 0 < F.Y.dx p * F.rotation u v := by
  obtain ⟨Γ,hΓ⟩ := show p ∈ F.marks from hm
  have hpos := (weakPersistence hi hp.1 hp.2 hΓ).2
  obtain ⟨⟨⟨z,hz,hmove,⟨T,hT,hper⟩,rfl⟩,_⟩,_,hsu⟩ := hΓ
  let L : Loop F := ⟨z,hz,hmove,T,hT,hper⟩
  have h0 : 0 < F.Y.dx p * area L p := by
    simpa [area] using mean_pos L p hm hsu (f := fun _ => (1:ℝ)) continuous_const (by simp)
  have ha := right_ne_zero_of_mul h0.ne'
  refine ⟨center L p,?_, integral_trace L p ha, ?_⟩
  · have hc : Continuous (avg L p) := by have := L.continuous; unfold avg; fun_prop
    have hxy (t : ℝ) : Pos (L.z t) := hpos _ ⟨t,rfl⟩
    have hs (t : ℝ) : Pos (avg L p t) :=
      ⟨div_pos (add_pos hp.1 (mul_pos (by norm_num) (hxy t).1)) (by norm_num),
       div_pos (add_pos hp.2 (mul_pos (by norm_num) (hxy t).2)) (by norm_num)⟩
    have hd {a : ℝ} (h : 0 < F.Y.dx p * a) : 0 < a / area L p := by
      rw [← mul_div_mul_left a _ (left_ne_zero_of_mul h0.ne')]
      exact div_pos h h0
    exact ⟨hd (mean_pos L p hm hsu hc.fst (fun t => (hs t).1)),
      hd (mean_pos L p hm hsu hc.snd (fun t => (hs t).2))⟩
  · intro v hv
    have hh := mul_pos h0 (integral_turn L p ha v hv)
    exact pos_of_mul_pos_left (show 0 < F.Y.dx p * F.rotation (center L p) v *
      (area L p)^2 by linarith only [hh]) (sq_nonneg _)

#print axioms centroid
end Chemical.Nests
