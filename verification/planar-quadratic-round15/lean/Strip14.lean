import Edge14
import StripFlux

/-!
# A strip free of positive isolated cycles

Interchange coordinates. The normal speed on y = R is independent of x
and a positive cycle enclosing m with m.y < R stays below that line.
In reversed time the reciprocal weight 1/(x (R-y)) gives a nonnegative
modified divergence throughout the strip.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three Set
noncomputable section
variable {F : FourCycles.Field} {p q : Plane}

/-- Gerko's radial slope cannot vanish on the orbit's height projection. -/
private theorem below {R : ℝ} {m : Plane} {Γ : Orbit}
    (hc : Γ ∈ F.nest m) (hm : m.2 < R) (hf : F.Y.xx = 0)
    (hz : F.Y.xy * R + F.Y.x = 0) : ∀ z ∈ Γ, z.2 < R := by
  obtain ⟨⟨⟨z,hs,hne,⟨T,hT,hper⟩,rfl⟩,_⟩,_,hsu⟩ := hc
  let L : Loop F := ⟨z,hs,hne,T,hT,hper⟩
  have ht : F.T Perko.Chart.frame.v = 0 := by
    change F.T (1,0) = 0
    simp [Field.T,Field.quad,Poly.quad,Poly.eval,hf]
  obtain ⟨r,_,u,hu⟩ := NestAnnulus.ray_hit L hsu 1 (by norm_num)
  have hu' : (L.z u).2 < R := by simpa [hu] using hm
  rintro _ ⟨t,rfl⟩
  by_contra! hh
  obtain ⟨w,hw⟩ := intermediate_value_univ u t L.continuous.snd ⟨hu'.le,hh⟩
  apply Perko.Chart.frame.slope_ne ht L w
  rw [Perko.Chart.frame.slope_eq ht]
  change F.rotation (L.z w) (1,0) = 0
  change (L.z w).2 = R at hw
  simpa [Field.rotation,Poly.tangent,Poly.dx,hf,hw] using hz

private theorem faces_inward (h : FaceSigns F) : inward F.eval := by
  constructor
  · intro y hy
    simp [Field.eval,Poly.eval]
    exact add_nonneg (add_nonneg (mul_nonneg h.yy (sq_nonneg _)) (mul_nonneg h.y hy)) h.Y
  · intro x hx
    simp [Field.eval,Poly.eval]
    exact add_nonneg (add_nonneg (mul_nonneg h.xx (sq_nonneg _)) (mul_nonneg h.x hx)) h.X

private theorem strip_bound {R : ℝ} (hf : F.Y.xx = 0)
    (hs : FaceSigns F) (hz : F.Y.xy * R + F.Y.x = 0)
    (he : F.Y.eval (0,R) ≤ 0) (hd : 0 ≤ F.Y.yy) (hk : F.X.xx ≤ 0)
    (v : Plane) (hv : Pos v ∧ v.2 < R) :
    ((F.reverse.eval v).1 * (R - v.2) + v.1 * (-(F.reverse.eval v).2)) /
      (v.1 * (R - v.2)) ≤ F.reverse.trace v := by
  apply (div_le_iff₀ (mul_pos hv.1.1 (sub_pos.mpr hv.2))).mpr
  have hx : 0 ≤ F.X.yy*v.2^2 + F.X.y*v.2 + F.X.c - F.X.xx*v.1^2 :=
    sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _))
      (add_nonneg (add_nonneg (mul_nonneg hs.yy (sq_nonneg _)) (mul_nonneg hs.y hv.1.2.le)) hs.Y))
  have hy : 0 ≤ F.Y.yy*(R-v.2)^2 - F.Y.eval (0,R) :=
    sub_nonneg.mpr (he.trans (mul_nonneg hd (sq_nonneg _)))
  simp only [Field.reverse,Poly.negative,Field.eval,Poly.eval,Field.trace,Poly.dx,Poly.dy,hf] at hy ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hv.2.le) hx,mul_nonneg hv.1.1.le hy,
    congrArg (fun t => v.1^2*t) hz]

theorem strip_dulac {R : ℝ} {m : Plane} (hc : m ∈ F.marks) (hm : Pos m)
    (hl : m.2 < R) (hf : F.Y.xx = 0) (hs : FaceSigns F)
    (hz : F.Y.xy * R + F.Y.x = 0) (he : F.Y.eval (0,R) ≤ 0)
    (hd : 0 ≤ F.Y.yy) (hk : F.X.xx ≤ 0) : False := by
  obtain ⟨Γ,hΓ⟩ := hc
  have hpos := (weakPersistence (faces_inward hs) hm.1 hm.2 hΓ).2
  have hbound := below hΓ hl hf hz
  let e : Conjugacy F F.reverse := {
    map := Homeomorph.refl Plane
    scale := -1
    nz := by norm_num
    df := differentiable_id
    db := differentiable_id
    velocity z := by
      change F.reverse.eval z = (-1:ℝ) • fderiv ℝ id z (F.eval z)
      simp }
  have hrev : Γ ∈ F.reverse.nest m := by
    simpa [e] using e.nest hΓ
  apply stripExclusion (by simp [Field.reverse,Poly.negative,hf]) ⟨hm,hl⟩ hrev
    (fun z h => ⟨hpos z h,hbound z h⟩) (fun z => z.1*(R-z.2))
    (fun _ h => mul_pos h.1.1 (sub_pos.mpr h.2))
  · refine ⟨fun x => (x - m.1 * Real.log (m.1 + x))/(R-m.2), fun x hx => ?_⟩
    have hp := add_pos_of_pos_of_nonneg hm.1 hx
    have hd' := ((hasDerivAt_id' x).const_add m.1).log hp.ne'
    refine (((hasDerivAt_id' x).sub (hd'.const_mul m.1)).div_const (R-m.2)).congr_deriv ?_
    simp only [NestAnnulus.launch_x,NestAnnulus.launch_y]
    have hy' := sub_pos.mpr hl
    field_simp
    ring
  intro z T hT hu hp
  have hu' : ContinuousOn z (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hv := F.reverse.smooth.continuous.comp_continuousOn hu'
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) :=
    (mul_pos (hp t ht).1.1 (sub_pos.mpr (hp t ht).2)).ne'
  apply stripIntegrated (w := fun p => p.1*(R-p.2)) (E := fun t =>
    ((F.reverse.eval (z t)).1 * (R-(z t).2) + (z t).1 * (-(F.reverse.eval (z t)).2))
      / ((z t).1 * (R-(z t).2))) hT hu
  · intro t ht
    have hx : HasDerivAt (fun s => (z s).1) (F.reverse.eval (z t)).1 t := (hu t ht).fst
    have hy : HasDerivAt (fun s => (z s).2) (F.reverse.eval (z t)).2 t := (hu t ht).snd
    exact (hx.mul (hy.const_sub R)).log (hw t ht)
  · have hy : ContinuousOn (fun t => R - (z t).2) (Icc 0 T) :=
      continuousOn_const.sub hu'.snd
    exact ((hv.fst.mul hy).add (hu'.fst.mul hv.snd.neg)).div (hu'.fst.mul hy) hw
  exact fun t ht => strip_bound hf hs hz he hd hk (z t) (hp t ht)

theorem Ordered.no_yy (h : Ordered F p q) (hc : p ∈ F.marks)
    (hd : 0 < F.X.xx) (hf : F.X.yy = 0) (hk : F.Y.yy ≤ 0) : False := by
  let R := -F.X.y / F.X.xy
  have hz : F.X.xy * R + F.X.y = 0 := by
    unfold R
    rw [mul_div_cancel₀ _ h.xy.ne]
    ring
  have hl : p.1 < R := by
    have hy := h.py
    simp only [Poly.dy,hf,mul_zero,zero_mul,add_zero] at hy
    by_contra! hh
    linarith only [hz,hy,mul_le_mul_of_nonpos_left hh h.xy.le]
  have hmark : (p.2,p.1) ∈ (Horizontal.swap F).marks := by
    have ht := (Horizontal.swapChange F).toConjugacy.mark hc
    change Perko.Mat.apply ⟨0,1,1,0⟩ p + 0 ∈ (Horizontal.swap F).marks at ht
    simpa [Perko.Mat.apply] using ht
  apply strip_dulac hmark ⟨h.mp.2,h.mp.1⟩ hl hf h.signs.swap hz _ hd.le hk
  have he := h.edge_neg hd hf
  simp [Horizontal.swap,Horizontal.swapPoly,Poly.eval,R] at he ⊢
  exact he.le

#print axioms Chemical.Nests.Ordered.no_yy
end
end Chemical.Nests
