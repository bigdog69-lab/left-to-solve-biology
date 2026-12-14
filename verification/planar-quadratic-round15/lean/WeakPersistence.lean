import Realize
import FourCycles.CycleIsolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strict positivity from weak face inequalities

Adapt the first-contact argument of `Persistence.lean`. At a tangency the
derivative can vanish. On a compact time interval each coordinate satisfies
a differential inequality u' ≥ C u while both coordinates are positive,
so exp(-Ct) u cannot decrease. This also rules out contact at the origin.
-/

namespace Chemical
open FourCycles Set

private theorem scalar_positive {a t : ℝ} (hat : a < t) {u v b : ℝ → ℝ}
    (hu : ∀ s, HasDerivAt u (v s) s) (hb : Continuous b)
    (ha : 0 < u a) (h : ∀ s ∈ Ioo a t, 0 < u s ∧ b s * u s ≤ v s) :
    0 < u t := by
  obtain ⟨m,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hat.le) hb.continuousOn
  let C := b m
  let U := fun s => Real.exp (-C * s) * u s
  have hU (s : ℝ) : HasDerivAt U (Real.exp (-C * s) * (v s - C * u s)) s := by
    convert! (((hasDerivAt_id' s).const_mul (-C)).exp).mul (hu s) using 1
    ring
  have hm : MonotoneOn U (Icc a t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hU s).continuousAt.continuousWithinAt)
    · exact fun s _ => (hU s).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hU s).deriv]
    have he : C ≤ b s := hmin (Ioo_subset_Icc_self hs)
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right he (h s hs).1.le).trans (h s hs).2))
  have ht : 0 < U t :=
    (show 0 < U a from mul_pos (Real.exp_pos _) ha).trans_le
      (hm ⟨le_rfl,hat.le⟩ ⟨hat.le,le_rfl⟩ hat.le)
  exact pos_of_mul_pos_right ht (Real.exp_pos _).le

/-- A solution starting in the open quadrant remains there in forward
time, including when the boundary inequalities are weak. -/
theorem staysPositive {F : FourCycles.Field} (hi : inward F.eval)
    {z : ℝ → Plane} (hz : F.Solution z) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < (z a).1 ∧ 0 < (z a).2) :
    0 < (z b).1 ∧ 0 < (z b).2 := by
  let m := fun t => min (z t).1 (z t).2
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hm : Continuous m := hc.fst.min hc.snd
  have hma : 0 < m a := lt_min ha.1 ha.2
  suffices 0 < m b from lt_min_iff.mp this
  by_contra hnb
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hab hm.continuousOn
    (show (0 : ℝ) ∈ Icc (m b) (m a) from ⟨le_of_not_gt hnb, hma.le⟩)
  have hk : IsCompact (Icc a b ∩ {s | m s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hm continuous_const)
  obtain ⟨t, ⟨ht, ht0⟩, hfirst⟩ := hk.exists_isLeast ⟨u,hu,hu0⟩
  change m t = 0 at ht0
  have hat : a < t := ht.1.lt_of_ne (by
    intro he
    exact hma.ne' (he.symm ▸ ht0))
  have prev : ∀ s ∈ Ioo a t, 0 < (z s).1 ∧ 0 < (z s).2 := by
    intro s hs
    apply lt_min_iff.mp
    by_contra hbad
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1.le hm.continuousOn
      (show (0 : ℝ) ∈ Icc (m s) (m a) from ⟨le_of_not_gt hbad, hma.le⟩)
    exact (hr.2.trans_lt hs.2).not_ge
      (hfirst ⟨⟨hr.1,hr.2.trans (hs.2.le.trans ht.2)⟩,hr0⟩)
  change min (z t).1 (z t).2 = 0 at ht0
  have hx : 0 < (z t).1 := by
    let B := fun s => F.X.xx * (z s).1 + F.X.xy * (z s).2 + F.X.x
    have hB : Continuous B :=
      ((continuous_const.mul hc.fst).add (continuous_const.mul hc.snd)).add continuous_const
    refine scalar_positive hat (u := fun s => (z s).1)
      (v := fun s => (F.eval (z s)).1) (fun s => (hz s).fst) hB ha.1 ?_
    intro s hs
    refine ⟨(prev s hs).1,?_⟩
    have he : (F.eval (z s)).1 = B s * (z s).1 + (F.eval (0,(z s).2)).1 := by
      simp [Field.eval,Poly.eval,B]
      ring
    rw [he]
    exact le_add_of_nonneg_right (hi.1 _ (prev s hs).2.le)
  have hy : 0 < (z t).2 := by
    let B := fun s => F.Y.xy * (z s).1 + F.Y.yy * (z s).2 + F.Y.y
    have hB : Continuous B :=
      ((continuous_const.mul hc.fst).add (continuous_const.mul hc.snd)).add continuous_const
    refine scalar_positive hat (u := fun s => (z s).2)
      (v := fun s => (F.eval (z s)).2) (fun s => (hz s).snd) hB ha.2 ?_
    intro s hs
    refine ⟨(prev s hs).2,?_⟩
    have he : (F.eval (z s)).2 = B s * (z s).2 + (F.eval ((z s).1,0)).2 := by
      simp [Field.eval,Poly.eval,B]
      ring
    rw [he]
    exact le_add_of_nonneg_right (hi.2 _ (prev s hs).1.le)
  exact (lt_min hx hy).ne' ht0

/-- One positive point suffices on a periodic orbit. -/
theorem periodicPositive {F : FourCycles.Field} (hi : inward F.eval)
    {Γ : Orbit} (hc : F.PeriodicOrbit Γ)
    (hp : ∃ a ∈ Γ, 0 < a.1 ∧ 0 < a.2) :
    ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2 := by
  obtain ⟨z,hz,_,⟨T,hT,hper⟩,rfl⟩ := hc
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hp
  rintro _ ⟨b,rfl⟩
  obtain ⟨n,hn⟩ := exists_lt_nsmul hT (a-b)
  have h := staysPositive hi hz (sub_lt_iff_lt_add'.mp hn).le ha
  rw [hper.nsmul n b] at h
  exact h

/-- Every cycle in the nest of a positive equilibrium is positive. -/
theorem weakPersistence {F : FourCycles.Field} (hi : inward F.eval)
    {a : Plane} (ha : 0 < a.1) (hb : 0 < a.2) : F.nest a ⊆ positiveCycles F.eval := by
  intro Γ hΓ
  exact ⟨(F.mem_cycles_iff_pointIsolated Γ).mp hΓ.1,
    periodicPositive hi hΓ.1.1 (touch hΓ.2.2 ⟨ha,hb⟩)⟩

#print axioms weakPersistence

end Chemical
