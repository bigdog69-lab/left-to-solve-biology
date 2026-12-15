import HHEncloseTower
import HHRateCompose

/-!
# Gate substitution for a mixed variational calculation

A degree k coefficient in physical time uses the rate and its first two
derivatives. Taylor agreement through k+2 is therefore sufficient.
-/

noncomputable section
open scoped ContDiff
open HHRate
namespace HHAlg
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {f : E → W} {a b : ℝ → ℝ}

theorem lift_scalar (ha : ContDiff ℝ ∞ a) (w : W) :
    lift a w = ((a w.1.1,deriv a w.1.1 * w.1.2),
      (deriv a w.1.1 * w.2.1,deriv a w.1.1 * w.2.2 +
        deriv (deriv a) w.1.1 * w.1.2 * w.2.1)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have e := HHFlow.first_linear (x:=w.1.1)
    ((ha.fderiv_right (m:=∞) (by simp)).of_le
      (show 2 ≤ (∞:WithTop ℕ∞) by decide)).contDiffAt L w.1.2
  change fderiv ℝ (deriv a) w.1.1 w.1.2 = fderiv ℝ (fderiv ℝ a) w.1.1 w.1.2 1 at e
  have h : fderiv ℝ (fderiv ℝ a) w.1.1 w.1.2 w.2.1 =
      deriv (deriv a) w.1.1 * w.1.2 * w.2.1 := by
    rw [← fderiv_eq_deriv_mul, e, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [lift,h,fderiv_eq_deriv_mul]

private theorem jet_match {u : E → ℝ} (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : E) (k : ℕ)
    (he : ∀ i ≤ k, rate a i (u x) = rate b i (u x)) :
    jet G (a ∘ u) k x = jet G (b ∘ u) k x := by
  rw [jet_comp_finite hG hu ha k k le_rfl, jet_comp_finite hG hu hb k k le_rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

private theorem jet_mul_match {u v f : E → ℝ} (hG : ContDiff ℝ ∞ G)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (x : E) (k : ℕ) (he : ∀ i ≤ k, jet G u i x = jet G v i x) :
    jet G (fun z => u z * f z) k x = jet G (fun z => v z * f z) k x := by
  rw [jet_mul hG hu hf, jet_mul hG hv hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem tower_lift_congr (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (h : ℝ) (k : ℕ) (x : E)
    (he : ∀ i ≤ k+2, rate a i (f x).1.1 = rate b i (f x).1.1) :
    tower G h (lift a ∘ f) k x = tower G h (lift b ∘ f) k x := by
  let u := fun z => (f z).1.1
  have hu : ContDiff ℝ ∞ u := hf.fst.fst
  have da := (contDiff_infty_iff_deriv.mp ha).2
  have db := (contDiff_infty_iff_deriv.mp hb).2
  have dda := (contDiff_infty_iff_deriv.mp da).2
  have ddb := (contDiff_infty_iff_deriv.mp db).2
  have e := jet_match hG hu ha hb x k (fun i hi => he i (by omega))
  have d (i : ℕ) (hi : i ≤ k) : jet G (deriv a ∘ u) i x = jet G (deriv b ∘ u) i x := by
    apply jet_match hG hu da db
    intro j hj
    rw [rate_deriv_shift ha, rate_deriv_shift hb, he (j+1) (by omega)]
  have dd (i : ℕ) (hi : i ≤ k) : jet G (deriv (deriv a) ∘ u) i x =
      jet G (deriv (deriv b) ∘ u) i x := by
    apply jet_match hG hu dda ddb
    intro j hj
    rw [rate_deriv_shift da, rate_deriv_shift db, rate_deriv_shift ha, rate_deriv_shift hb,
      he (j+1+1) (by omega)]
  have d1 := jet_mul_match hG (da.comp hu) (db.comp hu) hf.fst.snd x k d
  have d2 := jet_mul_match hG (da.comp hu) (db.comp hu) hf.snd.fst x k d
  have d3 := jet_mul_match hG (da.comp hu) (db.comp hu) hf.snd.snd x k d
  have d4 := jet_mul_match hG ((dda.comp hu).mul hf.fst.snd) ((ddb.comp hu).mul hf.fst.snd)
    hf.snd.fst x k (fun i hi => jet_mul_match hG (dda.comp hu) (ddb.comp hu) hf.fst.snd x i
      (fun j hj => dd j (by omega)))
  have d5 := jet_add hG ((da.comp hu).mul hf.snd.snd)
    (((dda.comp hu).mul hf.fst.snd).mul hf.snd.fst) k x
  have d6 := jet_add hG ((db.comp hu).mul hf.snd.snd)
    (((ddb.comp hu).mul hf.fst.snd).mul hf.snd.fst) k x
  simp only [Function.comp_def, u] at e d1 d2 d3 d4 d5 d6
  simp only [tower,Function.comp_apply,lift_scalar ha,lift_scalar hb,e,d1,d2,d5,d6,d3,d4]

end HHAlg
