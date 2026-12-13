import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Part N1–N3. The hypotheses are the analytical bounds on the orbit and
the inequalities from one certified mesh cell. The finite computation
and derivation of those bounds from the flow are separate obligations.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Crest

def f (z w : ℝ) := w*(1+w)*(1+z-w)+w^2/2

/-- The cubic has no strict dip below both endpoints on [z,B]. -/
theorem endpoints {z U B : ℝ} (hz : 0 < z) (hlo : z ≤ U) (hhi : U ≤ B) :
    f z z ≤ f z U ∨ f z B ≤ f z U := by
  let s := 1+3*z/2+U/2-U^2
  by_cases hs : 0 ≤ s
  · left
    have e : f z U - f z z = (U-z)*s := by unfold f s; ring
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr hlo) hs)
  right
  have hu : 0 < U := hz.trans_le hlo
  have hneg : 1/2 < U := by
    by_contra! h
    unfold s at hs
    linarith only [hs, hz, mul_le_mul_of_nonneg_left h hu.le]
  have hs' : s+(B-z)*(1/2-U-B) ≤ 0 := by
    have h1 : 1/2-U-B ≤ 0 := by linarith only [hneg, hu, hhi]
    exact add_nonpos (le_of_not_ge hs)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlo.trans hhi)) h1)
  have e : f z B - f z U = (B-U)*(s+(B-z)*(1/2-U-B)) := by unfold f s; ring
  rw [← sub_nonpos, e]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi) hs'

/-- If the multiplier were at least one, N2 would give a lower bound
on the gain that makes N1 incompatible with the verified crest bound. -/
theorem mass_loss {ρ I Icap D lam mu cap d z U B X Xcap : ℝ}
    (hi : 0 < I) (hle : I ≤ Icap) (hD : 0 < D)
    (hl : 0 < lam) (hm : 0 ≤ mu) (hmc : mu ≤ cap) (hcap : cap < 1)
    (hpeak : lam-1-mu < U) (hupper : U ≤ B) (hX : X ≤ Xcap)
    (hcrest : (1+U)*(mu+U)*(lam-U)+U^2/2 ≤ X) (hU : U < lam)
    (hg : Real.log ρ + I/lam ≤ I/(1-mu)-D)
    (hd : d = 1/(1-cap)-D/Icap) (hdpos : 0 < d)
    (hz : z = 1/d-1-cap) (hzpos : 0 < z)
    (hmesh : z ≤ B → Xcap < f z z ∧ Xcap < f z B) :
    ρ < 1 := by
  by_contra! hr
  have hmd := sub_pos.mpr hcap
  have hlo : I/lam ≤ I/(1-mu)-D := by linarith only [hg, Real.log_nonneg hr]
  have h1 : I/(1-mu) ≤ I/(1-cap) :=
    div_le_div_of_nonneg_left hi.le hmd (sub_le_sub_left hmc 1)
  have h2 : I*(D/Icap) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (hi.trans_le hle)]
    simpa only [mul_comm D Icap, mul_comm D I] using mul_le_mul_of_nonneg_right hle hD.le
  have h3 : I/lam ≤ I*d := by
    rw [hd, mul_sub, ← mul_div_assoc, mul_one]
    linarith only [hlo,h1,h2]
  have h4 : 1/lam ≤ d := by
    apply (mul_le_mul_iff_right₀ hi).mp
    rwa [← mul_div_assoc, mul_one]
  have h5 : 1/d ≤ lam := by
    rw [div_le_iff₀ hdpos, mul_comm]
    exact (div_le_iff₀ hl).mp h4
  have low : z ≤ U := by linarith only [hz,h5,hmc,hpeak]
  have up : 1+z-U ≤ lam-U := by linarith only [h5,hz,hm,hmc]
  have hu := hzpos.trans_le low
  have h6 : f z U ≤ Xcap := by
    apply le_trans _ (hcrest.trans hX)
    unfold f
    apply add_le_add_left
    rw [mul_comm U (1+U)]
    exact (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (1+U)*U)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (by positivity))
        (sub_nonneg.mpr hU.le))
  obtain ⟨hlow,hhigh⟩ := hmesh (low.trans hupper)
  rcases endpoints hzpos low hupper with h | h
  · exact hlow.not_ge (h.trans h6)
  · exact hhigh.not_ge (h.trans h6)

#print axioms endpoints
#print axioms mass_loss
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Crest
