import HHFoldMicrosteps
import HHFoldSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A forward-invariant compact box for the 1952 equations

Each gating variable satisfies a scalar first-order equation with two
strictly positive rates. The gate bounds imply the voltage bounds, without
any estimate on the exponential rates for voltages outside the box.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

def InBox (x : Phase) : Prop :=
  (-20 ≤ x.1 ∧ x.1 ≤ 150) ∧ ∀ i : Fin 3, 0 ≤ x.2 i ∧ x.2 i ≤ 1

theorem compact_box : IsCompact {x : Phase | InBox x} := by
  have he : {x : Phase | InBox x} =
      Icc (-20 : ℝ) 150 ×ˢ Icc (0 : Gates) 1 := by
    ext x
    change ((_ ∧ _) ∧ ∀ i : Fin 3, _ ∧ _) ↔
      ((_ ∧ _) ∧ (∀ i : Fin 3, 0 ≤ x.2 i) ∧ (∀ i : Fin 3, x.2 i ≤ 1))
    simp [forall_and]
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

theorem psi_pos (z : ℝ) : 0 < psi z := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [psi,if_neg h.ne]
    have hl : Real.exp z < 1 := by simpa using Real.exp_lt_exp.mpr h
    exact div_pos_of_neg_of_neg h (sub_neg.mpr hl)
  · simp [psi,h]
  · rw [psi,if_neg h.ne']
    have hl : 1 < Real.exp z := by simpa using Real.exp_lt_exp.mpr h
    exact div_pos h (sub_pos.mpr hl)

theorem gate_rates (J : ℝ) (x : Phase) (i : Fin 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (rhs J x).2 i = a * (1-x.2 i) - b*x.2 i := by
  fin_cases i
  · exact ⟨_,_,psi_pos _,mul_pos (by norm_num : (0:ℝ) < 4) (Real.exp_pos _),rfl⟩
  · exact ⟨_,_,div_pos (psi_pos _) (by norm_num : (0:ℝ) < 10),
      div_pos (Real.exp_pos _) (by norm_num : (0:ℝ) < 8),rfl⟩
  · refine ⟨(7/100) * Real.exp (-x.1/20), (Real.exp ((30-x.1)/10)+1)⁻¹,
      mul_pos (by norm_num) (Real.exp_pos _), inv_pos.mpr (add_pos (Real.exp_pos _) zero_lt_one), ?_⟩
    norm_num [rhs,vec,div_eq_inv_mul]
    rfl

/-- A negative minimum at a positive time would have a smaller value
immediately to its left. This also covers the final time. -/
private theorem barrier {T a : ℝ} {f d : ℝ → ℝ} (hT : 0 < T)
    (init : a ≤ f 0) (df : ∀ s ∈ Icc 0 T, HasDerivAt f (d s) s)
    (inward : ∀ s ∈ Icc 0 T, f s < a → 0 < d s) :
    ∀ s ∈ Icc 0 T, a ≤ f s := by
  have cont : ContinuousOn f (Icc 0 T) :=
    fun t ht => (df t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) cont
  suffices a ≤ f t from fun _ hs => this.trans (h hs)
  by_contra! hlo
  have hpos : 0 < t := ht.1.lt_of_ne (by intro he; rw [← he] at hlo; exact hlo.not_ge init)
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp (df t ht)).1
  have he : ∀ᶠ u in 𝓝[<] t, 0 < u ∧ u < t ∧ 0 < slope f t u := by
    filter_upwards [(eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin, hlim.eventually (eventually_gt_nhds (inward t ht hlo))] with u hp hu hd
    exact ⟨hp,hu,hd⟩
  obtain ⟨u,up,ut,hd⟩ := he.exists
  rw [slope_comm] at hd
  exact ((slope_pos_iff_of_le ut.le).mp hd).not_ge (h ⟨up.le,ut.le.trans ht.2⟩)

private theorem barriers {T a b : ℝ} {f d : ℝ → ℝ} (hT : 0 < T)
    (init : a ≤ f 0 ∧ f 0 ≤ b) (df : ∀ s ∈ Icc 0 T, HasDerivAt f (d s) s)
    (low : ∀ s ∈ Icc 0 T, f s < a → 0 < d s)
    (high : ∀ s ∈ Icc 0 T, b < f s → d s < 0) :
    ∀ s ∈ Icc 0 T, a ≤ f s ∧ f s ≤ b := by
  have h := barrier (d:=fun t => -d t) (f:=fun t => -f t) hT (neg_le_neg init.2)
    (fun s hs => (df s hs).neg)
    (fun s hs hk => neg_pos.mpr (high s hs (neg_lt_neg_iff.mp hk)))
  exact fun s hs => ⟨barrier hT init.1 df low s hs, neg_le_neg_iff.mp (h s hs)⟩

variable {J T : ℝ} {γ : ℝ → Phase}

theorem Step.gate_bounds (s : Step J T γ)
    (hx : ∀ i, 0 ≤ (γ 0).2 i ∧ (γ 0).2 i ≤ 1)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 3) : 0 ≤ (γ t).2 i ∧ (γ t).2 i ≤ 1 := by
  have dg (v : ℝ) (hv : v ∈ Icc 0 T) :
      HasDerivAt (fun r => (γ r).2 i) ((rhs J (γ v)).2 i) v := by
    have a : HasDerivAt (fun r => (γ r).2) (rhs J (γ v)).2 v := by
      simpa using (s.ode v hv).hasFDerivAt.snd.hasDerivAt
    exact hasDerivAt_pi.mp a i
  refine barriers (d := fun v => (rhs J (γ v)).2 i) s.pos (hx i) dg ?_ ?_ t ht
  · intro v _ h
    obtain ⟨a,b,ha,hb,e⟩ := gate_rates J (γ v) i
    rw [e]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hb h).trans (mul_pos ha (by linarith)))
  · intro v _ h
    obtain ⟨a,b,ha,hb,e⟩ := gate_rates J (γ v) i
    rw [e]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg ha (sub_neg.mpr h)).trans
      (mul_pos hb (zero_lt_one.trans h)))

theorem Step.in_box (s : Step J T γ) (hJ : 6 ≤ J ∧ J ≤ 7)
    (hx : InBox (γ 0)) (t : ℝ) (ht : t ∈ Icc 0 T) : InBox (γ t) := by
  have gates := s.gate_bounds hx.2
  refine ⟨?_,gates t ht⟩
  refine barriers (f:=fun v => (γ v).1) (d := fun v => (rhs J (γ v)).1) s.pos hx.1 (fun _ h => s.voltage h) ?_ ?_ t ht
  · intro v hv h
    have m := (gates v hv 0).1
    have n := (gates v hv 1).1
    have k := (gates v hv 2).1
    have na := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 120 * (γ v).2 0 ^ 3 * (γ v).2 2 by positivity)
      (show (γ v).1 - 115 ≤ 0 by linarith)
    have ka := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 36 * (γ v).2 1 ^ 4 by positivity)
      (show (γ v).1 + 12 ≤ 0 by linarith)
    simp only [rhs]
    linarith [hJ.1]
  · intro v hv h
    have m := (gates v hv 0).1
    have n := (gates v hv 1).1
    have k := (gates v hv 2).1
    have na := mul_nonneg
      (show 0 ≤ 120 * (γ v).2 0 ^ 3 * (γ v).2 2 by positivity)
      (show 0 ≤ (γ v).1 - 115 by linarith)
    have ka := mul_nonneg
      (show 0 ≤ 36 * (γ v).2 1 ^ 4 by positivity)
      (show 0 ≤ (γ v).1 + 12 by linarith)
    simp only [rhs]
    linarith [hJ.2]

#print axioms HHFold.Step.in_box
end HHFold
