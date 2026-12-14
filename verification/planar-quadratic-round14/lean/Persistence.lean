import FourCycles.Orbits
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Forward invariance with strict boundary signs

A first contact with an axis would give a nonpositive left slope for the
vanishing coordinate. The equation instead gives a strictly positive derivative.
Periodicity allows any point of the orbit to be reached in forward time.
-/

namespace Chemical
open Set Filter
open scoped Topology

private theorem no_first_zero {f : ℝ → ℝ} {a t d : ℝ}
    (hat : a < t) (hpos : ∀ s ∈ Ioo a t, 0 < f s)
    (hz : f t = 0) (hd : HasDerivAt f d t) (hp : 0 < d) : False := by
  have hs : ∀ᶠ s in 𝓝[<] t, 0 < slope f t s :=
    (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually (eventually_gt_nhds hp)
  obtain ⟨s, hslope, hs'⟩ := (hs.and (Ioo_mem_nhdsLT hat)).exists
  rw [slope_def_field, hz, sub_zero] at hslope
  exact hslope.not_ge
    (div_nonpos_of_nonneg_of_nonpos (hpos s hs').le (sub_nonpos.mpr hs'.2.le))

private theorem stays_positive (F : FourCycles.Field)
    (hf : (∀ y : ℝ, 0 ≤ y → 0 < (F.eval (0,y)).1) ∧
          (∀ x : ℝ, 0 ≤ x → 0 < (F.eval (x,0)).2))
    (z : ℝ → FourCycles.Plane) (hz : F.Solution z) {a b : ℝ}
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
  rcases le_total (z t).1 (z t).2 with h | h
  · have hx : (z t).1 = 0 := (min_eq_left h).symm.trans ht0
    have hd : HasDerivAt (fun s => (z s).1) (F.eval (z t)).1 t := (hz t).fst
    apply no_first_zero hat (fun s hs => (prev s hs).1) hx hd
    have he : z t = (0,(z t).2) := Prod.ext hx rfl
    exact he.symm ▸ hf.1 _ (hx.ge.trans h)
  · have hy : (z t).2 = 0 := (min_eq_right h).symm.trans ht0
    have hd : HasDerivAt (fun s => (z s).2) (F.eval (z t)).2 t := (hz t).snd
    apply no_first_zero hat (fun s hs => (prev s hs).2) hy hd
    have he : z t = ((z t).1,0) := Prod.ext rfl hy
    exact he.symm ▸ hf.2 _ (hy.ge.trans h)

/-- A periodic orbit meeting the positive quadrant stays in it when both
axis components point strictly into the quadrant on the respective faces. -/
theorem persists (F : FourCycles.Field)
    (hf : (∀ y : ℝ, 0 ≤ y → 0 < (F.eval (0,y)).1) ∧
          (∀ x : ℝ, 0 ≤ x → 0 < (F.eval (x,0)).2))
    (Γ : Set FourCycles.Plane) (hc : F.PeriodicOrbit Γ)
    (hi : ∃ a ∈ Γ, 0 < a.1 ∧ 0 < a.2) :
    ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2 := by
  obtain ⟨z,hz,_,⟨T,hT,hper⟩,rfl⟩ := hc
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hi
  rintro _ ⟨b,rfl⟩
  obtain ⟨n,hn⟩ := exists_lt_nsmul hT (a-b)
  have h := stays_positive F hf z hz (sub_lt_iff_lt_add'.mp hn).le ha
  rw [hper.nsmul n b] at h
  exact h

end Chemical
