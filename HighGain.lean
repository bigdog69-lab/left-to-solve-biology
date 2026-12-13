import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Part O. A bound for log growth of the shifted system on minors and a
separate certificate implication. The pulse enclosure, estimates on the
two tails and identification of the multiplier are explicit inputs.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

def mass (a d : ℝ) (l n p : ℝ → ℝ) (t : ℝ) := l t + n t / d + p t / (a*d)

structure Shifted (a d : ℝ) (u l n p : ℝ → ℝ) : Prop where
  ha : 0 < a
  hd : 0 < d
  hu : Continuous u
  pos : ∀ t, 0 ≤ u t ∧ 0 < l t ∧ 0 ≤ n t ∧ 0 ≤ p t
  eqs : ∀ t, HasDerivAt l (n t) t ∧ HasDerivAt n (p t-d*n t) t ∧
      HasDerivAt p (u t*l t-a*p t) t

theorem mass_deriv {a d : ℝ} {u l n p : ℝ → ℝ} (h : Shifted a d u l n p) (t : ℝ) :
    HasDerivAt (mass a d l n p) (u t*l t/(a*d)) t := by
  obtain ⟨dl, dn, dp⟩ := h.eqs t
  apply ((dl.add (dn.div_const d)).add (dp.div_const (a*d))).congr_deriv
  have ha := h.ha
  have hd := h.hd
  field_simp
  ring

theorem outside_growth {a d : ℝ} {u l n p : ℝ → ℝ} (h : Shifted a d u l n p) {s t : ℝ} (hst : s ≤ t) :
    Real.log (mass a d l n p t) - Real.log (mass a d l n p s) ≤
      ∫ x in s..t, u x / (a*d) := by
  let M := mass a d l n p
  let f := fun x => u x*l x/(a*d)/M x
  have ha := h.ha
  have hd := h.hd
  have base (x : ℝ) : l x ≤ M x := by
    obtain ⟨_, _, hn, hp⟩ := h.pos x
    dsimp only [M, mass]
    exact (le_add_of_nonneg_right (div_nonneg hn hd.le)).trans
      (le_add_of_nonneg_right (div_nonneg hp (mul_pos ha hd).le))
  have pos (x : ℝ) : 0 < M x := (h.pos x).2.1.trans_le (base x)
  have hM : Continuous M :=
    continuous_iff_continuousAt.mpr fun x => (mass_deriv h x).continuousAt
  have hl : Continuous l :=
    continuous_iff_continuousAt.mpr fun x => (h.eqs x).1.continuousAt
  have hf : Continuous f :=
    ((h.hu.mul hl).div_const (a*d)).div hM (fun x => (pos x).ne')
  have hdlog (x : ℝ) : HasDerivAt (fun r => Real.log (M r)) (f x) x :=
    (mass_deriv h x).log (pos x).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := t) (fun x _ => hdlog x) (hf.intervalIntegrable s t)
  change Real.log (M t) - Real.log (M s) ≤ _
  rw [← he]
  apply intervalIntegral.integral_mono_on hst (hf.intervalIntegrable s t)
    ((h.hu.div_const (a*d)).intervalIntegrable s t)
  intro x _
  dsimp only [f]
  rw [div_le_iff₀ (pos x), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (base x) (h.pos x).1) (mul_pos ha hd).le

/-- The pulse grows by at most G. The two outside costs are bounded by
one percent of b*T and an additive 1/1000. The result gives a strict
margin when the normalized area exceeds two. -/
theorem multiplier_bound {ρ b T G area A : ℝ}
    (hρ : 0 < ρ) (hG : 0 < G) (hA : 0 < A)
    (harea : 2*A < area) (hmass : area ≤ b*T*A)
    (hpulse : G ≤ Real.exp ((97/100)*(area/A)))
    (hgrowth : Real.log ρ + b*T ≤ Real.log G + 1/1000 + (1/100)*(b*T)) :
    ρ < Real.exp (-(39/1000)) ∧ ρ < 1 := by
  have hlo : 2 < area/A := (lt_div_iff₀ hA).mpr harea
  have hhi : area/A ≤ b*T := (div_le_iff₀ hA).mpr hmass
  have hlog := (Real.log_le_iff_le_exp hG).mpr hpulse
  have hlt : Real.log ρ < -(39/1000) := by linarith only [hlo, hhi, hlog, hgrowth]
  have hres := (Real.log_lt_iff_lt_exp hρ).mp hlt
  exact ⟨hres, hres.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩

/-- O4 on a positive shifted trajectory. Its norm is one at s₀.
The pulse data and integral tail bounds are separate assumptions. -/
theorem full_traversal {a d : ℝ} {u l n p : ℝ → ℝ} (h : Shifted a d u l n p)
    {ρ b T s₀ s₁ G area A : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A)
    (harea : 2*A < area) (hmass : area ≤ b*T*A)
    (hpulse : G ≤ Real.exp ((97/100)*(area/A)))
    (hfirst : mass a d l n p 18 ≤ G)
    (hreturn : mass a d l n p (s₀+T) = Real.exp (b*T) * ρ)
    (ht : 18 ≤ s₁) (ht' : s₁ ≤ s₀+T)
    (htail : (∫ x in (18:ℝ)..s₁, u x / (a*d)) ≤ 1/1000)
    (hrest : (∫ x in s₁..s₀+T, u x / (a*d)) ≤ (1/100)*(b*T)) :
    ρ < Real.exp (-(39/1000)) ∧ ρ < 1 := by
  have start : 0 < mass a d l n p 18 := by
    obtain ⟨_, h1, h2, h3⟩ := h.pos 18
    have ha := h.ha
    have hd := h.hd
    unfold mass
    positivity
  have first := (outside_growth h ht).trans htail
  have rest := (outside_growth h ht').trans hrest
  rw [hreturn, Real.log_mul (Real.exp_pos _).ne' hρ.ne', Real.log_exp] at rest
  apply multiplier_bound hρ (start.trans_le hfirst) hA harea hmass hpulse
  linarith only [first, rest, Real.log_le_log start hfirst]

#print axioms full_traversal
#print axioms mass_deriv
#print axioms outside_growth
#print axioms multiplier_bound

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
