import Pencil
import Network
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A boundary contact on a factored conic is transverse

The scalar wedge of a quadratic field with a fixed vector vanishes on
two lines through a point p. A nonzero mixed coefficient makes these its
two distinct linear factors. A ray through a nonzero boundary point z
cannot meet either factor tangentially when p lies inside the quadrant.
If the fixed vector is tangent to that face, the inward inequalities
would force a local extremum there.
-/

namespace Chemical
open FourCycles Filter
open scoped Topology

private theorem two_lines (F : FourCycles.Field) (p d v g : Plane)
    (hdv : 0 < wedge d v)
    (hd : ∀ t : ℝ, wedge g (F.eval (p + t • d)) = 0)
    (hv : ∀ t : ℝ, wedge g (F.eval (p + t • v)) = 0)
    (z : Plane) :
    wedge g (F.eval z) =
      (wedge g (Pencil.J F.quad d v) / (wedge d v)^2) *
      (wedge (z-p) v * wedge d (z-p)) := by
  let a := wedge (z-p) v / wedge d v
  let b := wedge d (z-p) / wedge d v
  have hz : z = p + a • d + b • v := by
    have hn := hdv.ne'
    unfold a b
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      <;> field_simp <;> simp [wedge] <;> ring
  have hp : wedge g (F.eval p) = 0 := by simpa using hd 0
  have hpoly :
      wedge g (F.eval (p + a • d + b • v)) =
        wedge g (F.eval (p + a • d)) + wedge g (F.eval (p + b • v))
        - wedge g (F.eval p) + a*b*wedge g (Pencil.J F.quad d v) := by
    simp [wedge, FourCycles.Field.eval, Pencil.J, Poly.eval, Poly.tangent,
      FourCycles.Field.quad, Poly.quad, Poly.dx, Poly.dy]
    ring
  rw [← hz, hd, hv, hp] at hpoly
  rw [hpoly]
  unfold a b
  ring

/-- A product of linear functions vanishing at a stationary point must
have dependent factors. -/
private theorem dependent (A B C D K : ℝ) (hk : K ≠ 0)
    (h : K * ((A-B)*(C-D)) = 0)
    (he : IsLocalExtr (fun t : ℝ => K * ((t*A-B)*(t*C-D))) 1) :
    A*D-B*C = 0 := by
  have ht := hasDerivAt_id' (1:ℝ)
  have hd := ((((ht.mul_const A).sub_const B).fun_mul ((ht.mul_const C).sub_const D)).const_mul K)
  have hs := (mul_eq_zero.mp (he.hasDerivAt_eq_zero hd)).resolve_left hk
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk) with h'|h'
  · rw [sub_eq_zero.mp h'] at hs ⊢
    linarith only [hs]
  · rw [sub_eq_zero.mp h'] at hs ⊢
    linarith only [hs]

private theorem zero_extremum (h : ℝ → ℝ) (k : ℝ)
    (hh : h 1 = 0) (hk : ∀ t : ℝ, 0 < t → ∃ u : ℝ, 0 ≤ u ∧ h t = k * u) :
    IsLocalExtr h 1 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := lt_mem_nhds (by norm_num)
  rcases le_total 0 k with hp | hn
  · left
    filter_upwards [ht] with t ht'
    obtain ⟨u, hu, he⟩ := hk t ht'
    exact hh.trans_le (he.symm ▸ mul_nonneg hp hu)
  · right
    filter_upwards [ht] with t ht'
    obtain ⟨u, hu, he⟩ := hk t ht'
    exact he.trans_le ((mul_nonpos_of_nonpos_of_nonneg hn hu).trans_eq hh.symm)

theorem no_flat {F : FourCycles.Field} (hi : inward F.eval) (p d v : Plane)
    (hx : 0 < p.1) (hy : 0 < p.2) (hdv : 0 < wedge d v) (g : Plane)
    (hcross : 0 < wedge g (Pencil.J F.quad d v))
    (hd : ∀ t : ℝ, wedge g (F.eval (p + t • d)) = 0)
    (hv : ∀ t : ℝ, wedge g (F.eval (p + t • v)) = 0)
    (_hz : g.1 = 0 ∨ g.2 = 0) (z : Plane)
    (hb : z.1 = 0 ∧ 0 < z.2 ∨ 0 < z.1 ∧ z.2 = 0)
    (he : wedge g (F.eval z) = 0)
    (hm : z.1 = 0 → g.1 = 0) (hn : z.2 = 0 → g.2 = 0) : False := by
  let K := wedge g (Pencil.J F.quad d v) / (wedge d v)^2
  let h := fun t : ℝ => wedge g (F.eval (t • z))
  have hh : h 1 = 0 := by simpa [h] using he
  have hdet : wedge z p ≠ 0 ∧ IsLocalExtr h 1 := by
    rcases hb with ⟨h0,hz⟩|⟨hz,h0⟩
    · refine ⟨?_, zero_extremum h (-g.2) hh ?_⟩
      · simp [wedge, h0, hz.ne', hx.ne']
      intro t ht
      refine ⟨(F.eval (0,t*z.2)).1,hi.1 _ (mul_pos ht hz).le,?_⟩
      have heq : t • z = (0,t*z.2) := Prod.ext (by simp [h0]) rfl
      simp [h, wedge, heq, hm h0]
    · refine ⟨?_, zero_extremum h g.1 hh ?_⟩
      · simp [wedge, h0, hz.ne', hy.ne']
      intro t ht
      refine ⟨(F.eval (t*z.1,0)).2,hi.2 _ (mul_pos ht hz).le,?_⟩
      have heq : t • z = (t*z.1,0) := Prod.ext rfl (by simp [h0])
      simp [h, wedge, heq, hn h0]
  have hfac : h = fun t : ℝ => K *
      ((t*wedge z v - wedge p v)*(t*wedge d z - wedge d p)) := by
    funext t
    rw [show h t = _ from two_lines F p d v g hdv hd hv (t • z)]
    unfold K
    congr 2 <;> simp [wedge] <;> ring
  have hK : 0 < K := div_pos hcross (sq_pos_of_pos hdv)
  have hext := hdet.2
  rw [hfac] at hext hh
  simp only [one_mul] at hh
  have hdep := dependent _ _ _ _ K hK.ne' hh hext
  apply (mul_ne_zero hdet.1 hdv.ne')
  calc
    wedge z p * wedge d v = wedge z v * wedge d p - wedge p v * wedge d z := by
      simp [wedge]
      ring
    _ = 0 := hdep

#print axioms no_flat
end Chemical
