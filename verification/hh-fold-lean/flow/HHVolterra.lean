import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Volterra operators on the path space of a normalized flight

For a continuous linear operator L satisfying a pointwise bound, the operator
I − V ∘ L is bijective without a smallness assumption on L. We prove this
with a factorial bound on iterates of the affine integral equation, using
the contraction argument of Mathlib's Picard–Lindelöf theorem.
-/
noncomputable section
namespace HHVolterra

open Function Set MeasureTheory
open scoped Nat NNReal Topology

local notation "S" => Set.Icc (0 : ℝ) 1
local notation "π₀" => Set.projIcc (0 : ℝ) 1 zero_le_one
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma int_path (y : C(S,E)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ y (π₀ t)) volume a b :=
  (y.continuous.comp continuous_projIcc).intervalIntegrable a b

private def volterraLinear : C(S,E) →ₗ[ℝ] C(S,E) where
  toFun y := ⟨fun s ↦ ∫ t in (0:ℝ)..(s:ℝ), y (π₀ t),
    (intervalIntegral.continuous_primitive (int_path y) 0).comp continuous_subtype_val⟩
  map_add' y z := by
    ext s
    exact intervalIntegral.integral_add (int_path y _ _) (int_path z _ _)
  map_smul' c y := by
    ext s
    exact intervalIntegral.integral_smul c (fun t ↦ y (π₀ t))

/-- Integration from the start of the normalized interval up to the path argument. -/
def V : C(S,E) →L[ℝ] C(S,E) :=
  volterraLinear.mkContinuous 1 fun y ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro s
    change ‖∫ t in (0:ℝ)..(s:ℝ), y (π₀ t)‖ ≤ ‖y‖
    calc
      _ ≤ ‖y‖ * |(s:ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ y.norm_coe_le_norm _
      _ ≤ ‖y‖ := by
        rw [sub_zero, abs_of_nonneg s.2.1]
        exact mul_le_of_le_one_right (norm_nonneg _) s.2.2

theorem V_apply (y : C(S,E)) (s : S) :
    V y s = ∫ t in (0:ℝ)..(s:ℝ), y (π₀ t) := rfl

variable (L : C(S,E) →L[ℝ] C(S,E)) (B : ℝ) (hB : 0 ≤ B)
  (hL : ∀ (y : C(S,E)) (s : S), ‖L y s‖ ≤ B * ‖y s‖)

private def pic (b : C(S,E)) (y : C(S,E)) : C(S,E) := b + V (L y)

include hB hL in
private lemma iterate_point (b y z : C(S,E)) (n : ℕ) (s : S) :
    dist (((pic L b)^[n] y) s) (((pic L b)^[n] z) s) ≤
      (B * (s : ℝ)) ^ n / n ! * dist y z := by
  induction n generalizing s with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) s
  | succ n ih =>
    let w := (pic L b)^[n] y - (pic L b)^[n] z
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(b + V (L ((pic L b)^[n] y))) s - (b + V (L ((pic L b)^[n] z))) s‖ ≤ _
    rw [← ContinuousMap.sub_apply, add_sub_add_left_eq_sub, ← map_sub, ← map_sub, V_apply]
    calc
      _ ≤ ∫ t in (0:ℝ)..(s:ℝ), ‖L w (π₀ t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm s.2.1
      _ ≤ ∫ t in (0:ℝ)..(s:ℝ), B^(n+1) * t^n / n ! * dist y z := by
        apply intervalIntegral.integral_mono_on s.2.1 (int_path (L w) _ _).norm
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro t ht
        have ht' : t ∈ S := ⟨ht.1, le_trans ht.2 s.2.2⟩
        rw [projIcc_of_mem zero_le_one ht']
        apply le_trans (hL w _)
        change B * ‖(((pic L b)^[n]) y) ⟨t,ht'⟩ - (((pic L b)^[n]) z) ⟨t,ht'⟩‖ ≤ _
        rw [← dist_eq_norm, pow_succ' B, mul_assoc, mul_div_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hB
        rw [← mul_pow]
        exact ih ⟨t,ht'⟩
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega),
          sub_zero, ← mul_div_assoc, div_div, ← Nat.cast_succ, ← Nat.cast_mul,
          ← Nat.factorial_succ, ← mul_pow]

include hB hL in
private lemma affine_contraction (b : C(S,E)) :
    ∃ (n : ℕ) (K : ℝ≥0), ContractingWith K ((pic L b)^[n]) := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop B).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have h₀ : 0 ≤ B^n / (n !:ℝ) := by positivity
  refine ⟨n, ⟨_, h₀⟩, hn, LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  change dist _ _ ≤ B^n / (n !:ℝ) * dist y z
  apply (ContinuousMap.dist_le (mul_nonneg h₀ dist_nonneg)).mpr
  intro s
  refine (iterate_point L B hB hL b y z n s).trans ?_
  have hs := s.2.1
  gcongr
  exact mul_le_of_le_one_right hB s.2.2

include hB hL in
/-- The derivative in the path argument is invertible for an arbitrarily long
flight, even when a single Picard iteration need not be a contraction. -/
theorem invertibleV [CompleteSpace E] :
    Function.Bijective (ContinuousLinearMap.id ℝ C(S,E) - V.comp L) := by
  have iff (y b : C(S,E)) :
      (ContinuousLinearMap.id ℝ C(S,E) - V.comp L) y = b ↔ IsFixedPt (pic L b) y := by
    change y - V (L y) = b ↔ b + V (L y) = y
    rw [sub_eq_iff_eq_add, eq_comm]
  constructor
  · intro y z hyz
    let b := (ContinuousLinearMap.id ℝ C(S,E) - V.comp L) z
    obtain ⟨n, _, hc⟩ := affine_contraction L B hB hL b
    exact hc.fixedPoint_unique' (iterate_fixed ((iff y b).mp hyz) n)
      (iterate_fixed ((iff z b).mp rfl) n)
  · intro b
    obtain ⟨n, _, hc⟩ := affine_contraction L B hB hL b
    exact ⟨_, (iff _ _).mpr hc.isFixedPt_fixedPoint_iterate⟩

#print axioms HHVolterra.invertibleV

end HHVolterra
