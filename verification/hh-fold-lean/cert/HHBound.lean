import HHNewton
import HHRows
/-!
A posteriori 383-variable test for the shooting equations. All numerical
comparisons below (including every one of the 383 row sums) are checked by
the kernel. A separate obligation is to establish the entrywise enclosures
of the center residual and the derivative over the closed box by validated
integration of the variational equations.
-/
namespace HHBound
open Metric HHRows
abbrev I := Fin 383
abbrev V := I → ℝ
abbrev Linear := V →L[ℝ] V

/-- Entry j of a packed row. -/
def entry : Nat → Nat → Nat
  | 0, g => g % 4294967296
  | j+1, g => entry j (g/4294967296)

theorem total_eq_sum (n g : Nat) :
    total n g = ∑ j : Fin n, entry j.val g := by
  induction n generalizing g with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_succ, total, ih]
    rfl

noncomputable def radius : ℝ := 1 / 2^117
noncomputable def q : ℝ := 174324252 / 2^64
noncomputable def y : ℝ := 19010327736826136723706 / 2^192
noncomputable def Jc : ℝ :=
  39296673536328245051391476694364483997771391951692040830976 / 2^192
noncomputable def Jlo : ℝ := 6260321274513722572174476265528493568277810 / 10^42
noncomputable def Jhi : ℝ := 6260321274513722572174476265528493568281342 / 10^42
noncomputable def g (i j : I) : ℝ := (entry j.val (row i).2 : ℝ) / 2^64
noncomputable def residual (i : I) : ℝ := ((row i).1 : ℝ) / 2^192
noncomputable def e (j : I) : V := Pi.single j 1

theorem all_budgets : 0 < radius ∧ radius < 1/2^92 ∧ 0 ≤ q ∧ q < 1/10^11 ∧
    q * radius + y < radius ∧ 6 < Jlo ∧ Jhi < 13/2 ∧
    Jlo < Jc - (q * radius + 718637095094677634/2^192) ∧
    Jc + (q * radius + 718637095094677634/2^192) < Jhi := by
  norm_num [Jlo,Jhi,Jc,q,radius,y]

theorem rowsum (i : I) : ∑ j, g i j ≤ q := by
  have h := (HHRows.checked i).2
  rw [total_eq_sum] at h
  have t := (Nat.cast_le (α:=ℝ)).mpr h
  unfold g q
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using t)
    (by norm_num)

theorem column_sum (L : Linear) (v : V) (i : I) :
    L v i = ∑ j, v j * L (e j) i := by
  have hv : ∑ j, v j • e j = v := by
    funext k
    simp [Finset.sum_apply,e,Pi.single_apply]
  calc
    _ = L (∑ j, v j • e j) i := by rw [hv]
    _ = _ := by simp [map_sum,Finset.sum_apply]

theorem derivative_bound (L : Linear) (h : ∀ i j, |L (e j) i| ≤ g i j) (v : V) :
    ‖L v‖ ≤ q * ‖v‖ := by
  have hq : 0 ≤ q := all_budgets.2.2.1
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg v))).mpr
  intro i
  rw [Real.norm_eq_abs, column_sum]
  calc
    _ ≤ ∑ j, |v j * L (e j) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, g i j * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,mul_comm]
      have hv : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
      exact mul_le_mul (h i j) hv (abs_nonneg _) ((abs_nonneg _).trans (h i j))
    _ ≤ q * ‖v‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (rowsum i) (norm_nonneg v)

theorem residual_bound (v : V) (h : ∀ i, |v i| ≤ residual i) : ‖v‖ ≤ y := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ y by norm_num [y])).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (h i).trans ?_
  unfold y residual
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (checked i).1

/-- The only analytic inputs used by this root enclosure are derivative
existence on the indicated ball and entrywise upper bounds. The inequality
for the current uses its actual center row and a second application of the
uniform contraction estimate. The reported endpoints are the rationals from
the original claim.json, not a rounded floating-point comparison. -/
theorem shooting (F : V → V) (D : V → Linear) (R : Linear) (c : V)
    (center : c 3 = Jc)
    (diff : ∀ x ∈ closedBall c radius, HasFDerivAt F (D x) x)
    (res : ∀ i, |R (F c) i| ≤ residual i)
    (jac : ∀ x ∈ closedBall c radius, ∀ i j,
      |e j i - R (D x (e j)) i| ≤ g i j) :
    ∃ z ∈ closedBall c radius, F z = 0 ∧ Function.Bijective (D z) ∧
      (∀ w ∈ closedBall c radius, F w = 0 → w = z) ∧
      6 < Jlo ∧ Jlo < z 3 ∧ z 3 < Jhi ∧ Jhi < 13/2 := by
  obtain ⟨hr,_,hq,hq1,hbudget,hlo,hhi,hle,hge⟩ := all_budgets
  have hq2 := hq1.trans (show (1:ℝ)/10^11 < 1 by norm_num)
  have hJ : ∀ x ∈ closedBall c radius, ∀ v, ‖v - R (D x v)‖ ≤ q * ‖v‖ :=
    fun x hx ↦ derivative_bound (ContinuousLinearMap.id ℝ V - R.comp (D x)) (jac x hx)
  obtain ⟨z,hz,hfz,hinv,hcorr,huniq⟩ :=
    HHNewton.newton hr.le hq hq2 hbudget.le (residual_bound _ res) diff hJ
  have h₁ := (norm_le_pi_norm _ (3:I)).trans hcorr
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, center] at h₁
  have h₂ := res 3
  unfold residual at h₂
  rw [HHRows.current, Nat.cast_ofNat] at h₂
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  exact ⟨z,hz,hfz,hinv,huniq,hlo,by linarith only [ha,hd,hle],
    by linarith only [hb,hc,hge],hhi⟩

end HHBound
