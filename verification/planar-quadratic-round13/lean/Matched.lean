import FourCycles.FlightSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Matching across a single Liénard well

This proves the implications from the paired-point inequalities (14) to the
matching and derivative tests in Zegeling, *Nests of limit cycles in quadratic
systems*, Theorems 3.1 and 3.3. We allow a positive constant multiple of
the damping/restoring quotient. The external limit-cycle criterion itself
is not assumed or proved here.

The comparison lemma `FourCycles.Excursion.upcross` is from the quadratic
Hilbert proof at 01071278.
-/

open Set Function Filter
open scoped Topology
namespace Chemical.Matching

/-- A pair meeting both conditions in Zegeling's equation (3.3). -/
def Pair (r : ℝ) (F q : ℝ → ℝ) (a b : ℝ) : Prop :=
  r < a ∧ a < 1 ∧ 1 < b ∧ F a = F b ∧ q a = q b

/-- Hypotheses for the matching argument. The scale allows formulas
for `Q` from (11) and (12) to be used without rescaling derivatives. -/
structure Well (r scale : ℝ) (F f g q : ℝ → ℝ) : Prop where
  domain : r < 1
  positive : 0 < scale
  primitive : ∀ x, r < x → HasStrictDerivAt F (f x) x
  falling : StrictAntiOn f (Ioi r)
  trace : f 1 < 0
  left : ∀ x, r < x → x < 1 → g x < 0
  right : ∀ x, 1 < x → 0 < g x
  ratio : ∀ x, r < x → x ≠ 1 → scale * f x = q x * g x
  smooth : ∀ x, r < x → x ≠ 1 → DifferentiableAt ℝ q x

variable {r scale : ℝ} {F f g q : ℝ → ℝ}

namespace Well
variable (w : Well r scale F f g q)
include w

theorem rightNeg {x : ℝ} (hx : 1 < x) : f x < 0 :=
  lt_trans (w.falling (mem_Ioi.mpr w.domain) (mem_Ioi.mpr (w.domain.trans hx)) hx) w.trace

theorem rightAnti : StrictAntiOn F (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro x hx
    exact (w.primitive x (w.domain.trans hx)).hasDerivAt.continuousAt.continuousWithinAt
  intro x hx
  have hx' : 1 < x := interior_subset hx
  rw [(w.primitive x (w.domain.trans hx')).hasDerivAt.deriv]
  exact w.rightNeg hx'

theorem leftPos {a b : ℝ} (p : Pair r F q a b) : 0 < f a := by
  obtain ⟨ha, ha', hb, _, eq⟩ := p
  have hq : q b * g b < 0 := by
    rw [← w.ratio b (w.domain.trans hb) hb.ne']
    exact mul_neg_of_pos_of_neg w.positive (w.rightNeg hb)
  have hqb : q b < 0 := neg_of_mul_neg_left hq (w.right b hb).le
  have hfa : 0 < scale * f a := by
    rw [w.ratio a ha ha'.ne, eq]
    exact mul_pos_of_neg_of_neg hqb (w.left a ha ha')
  exact pos_of_mul_pos_right hfa w.positive.le

/-- The right inverse is only needed near an actual matched F-value. -/
theorem rightInvDeriv {x y : ℝ} (hx : r < x) (hy : 1 < y) (he : F y = F x) :
    HasDerivAt (invFunOn F (Ioi 1) ∘ F) ((f y)⁻¹ * f x) x := by
  have hloc : ∀ᶠ t in 𝓝 y, invFunOn F (Ioi 1) (F t) = t :=
    (show ∀ᶠ t in 𝓝 y, t ∈ Ioi (1:ℝ) from Ioi_mem_nhds hy).mono fun _ ht =>
      w.rightAnti.injOn.leftInvOn_invFunOn ht
  have h := (w.primitive y (w.domain.trans hy)).to_local_left_inverse (w.rightNeg hy).ne hloc
  exact h.hasDerivAt.comp_of_eq x (w.primitive x hx).hasDerivAt he

/-- At a simultaneous match, differentiating along the F-level correspondence
gives a strictly positive derivative of the difference of the q-values. -/
theorem crossing {x y : ℝ} (hx : r < x) (ha : x < 1) (hb : 1 < y)
    (eq : q x = q y) (h : deriv q x / g x < deriv q y / g y) :
    0 < deriv q x - deriv q y * ((f y)⁻¹ * f x) := by
  have ga := w.left x hx ha
  have gb := w.right y hb
  have a := w.ratio x hx ha.ne
  have b := w.ratio y (w.domain.trans hb) hb.ne'
  have ident : f x * g y = f y * g x := by
    apply mul_left_cancel₀ w.positive.ne'
    rw [← mul_assoc, ← mul_assoc, a, b, eq]
    ring
  have hr : (f y)⁻¹ * f x = g x / g y := by
    rw [inv_mul_eq_div]
    exact (div_eq_div_iff (w.rightNeg hb).ne gb.ne').mpr (ident.trans (mul_comm _ _))
  rw [hr, sub_pos, ← mul_div_assoc, mul_comm (deriv q y), mul_div_assoc,
    mul_comm (g x)]
  exact (div_lt_iff_of_neg ga).mp h

/-- The right-hand sign in Theorem 3.3(iv)(b). -/
theorem rightDerivative (hF : F 1 = 0)
    (hqr : ∀ x : ℝ, 1 < x → 0 < deriv q x)
    (hd : ∀ x : ℝ, 1 < x → deriv (fun z => (z - 1) * q z) x < 0)
    (x : ℝ) (hx : 1 < x) :
    0 < deriv (fun z => q z * F z) x := by
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope F f hx
    (fun z hz => (w.primitive z (w.domain.trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt)
    (fun z hz => (w.primitive z (w.domain.trans hz.1)).hasDerivAt)
  rw [hF, sub_zero] at ht'
  have hf := w.falling (mem_Ioi.mpr (w.domain.trans ht.1)) (mem_Ioi.mpr (w.domain.trans hx)) ht.2
  rw [ht'] at hf
  have hF' := (lt_div_iff₀ (sub_pos.mpr hx)).mp hf
  have dq := (w.smooth x (w.domain.trans hx) hx.ne').hasDerivAt
  have h₁ := hd x hx
  rw [(((hasDerivAt_id' x).sub_const 1).fun_mul dq).deriv] at h₁
  rw [(dq.fun_mul (w.primitive x (w.domain.trans hx)).hasDerivAt).deriv]
  nlinarith only [mul_pos_of_neg_of_neg (w.rightNeg hx) h₁,
    mul_lt_mul_of_pos_left hF' (hqr x hx)]

variable (h14 : ∀ a b : ℝ, r < a → a < 1 → 1 < b → q a = q b →
  deriv q a / g a < deriv q b / g b)
include h14

/-- Two matches cannot be ordered by increasing left endpoints. -/
private theorem noOrdered {a b c d : ℝ} (p : Pair r F q a b) (p' : Pair r F q c d)
    (hac : a < c) : False := by
  have hfc := w.leftPos p'
  obtain ⟨ha, _, hb, Fab, qab⟩ := p
  obtain ⟨hc, hc', hd, Fcd, qcd⟩ := p'
  have hmono : StrictMonoOn F (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx => (w.primitive x (ha.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt
    intro x hx
    have hxc : x ∈ Icc a c := interior_subset hx
    have hrx := ha.trans_le hxc.1
    rw [(w.primitive x hrx).hasDerivAt.deriv]
    exact hfc.trans_le (w.falling.antitoneOn (mem_Ioi.mpr hrx) (mem_Ioi.mpr hc) hxc.2)
  have hma : a ∈ Icc a c := left_mem_Icc.mpr hac.le
  have hmc : c ∈ Icc a c := right_mem_Icc.mpr hac.le
  have hdb : d ≤ b := by
    by_contra! h
    have hx := w.rightAnti (mem_Ioi.mpr hb) (mem_Ioi.mpr hd) h
    rw [← Fcd, ← Fab] at hx
    exact (hmono hma hmc hac).not_ge hx.le
  let Y := invFunOn F (Ioi 1) ∘ F
  have hY (x : ℝ) (tx : x ∈ Icc a c) : 1 < Y x ∧ F (Y x) = F x := by
    have hFx : F x ∈ Icc (F b) (F d) := by
      rw [← Fab, ← Fcd]
      exact ⟨hmono.monotoneOn hma tx tx.1, hmono.monotoneOn tx hmc tx.2⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hdb (f := F)
      (fun z hz => (w.primitive z ((w.domain.trans hd).trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt)
      hFx
    exact invFunOn_pos (f := F) (s := Ioi 1) ⟨y, mem_Ioi.mpr (hd.trans_le hy.1), he⟩
  let U := q - q ∘ Y
  have dU (x : ℝ) (tx : x ∈ Icc a c) : HasDerivAt U
      (deriv q x - deriv q (Y x) * ((f (Y x))⁻¹ * f x)) x := by
    obtain ⟨hy, he⟩ := hY x tx
    have hx := ha.trans_le tx.1
    have hq := (w.smooth (Y x) (w.domain.trans hy) hy.ne').hasDerivAt
    have dY : HasDerivAt Y ((f (Y x))⁻¹ * f x) x := w.rightInvDeriv hx hy he
    exact ((w.smooth x hx (tx.2.trans_lt hc').ne).hasDerivAt).sub (hq.comp x dY)
  have cr (x : ℝ) (tx : x ∈ Icc a c) (hz : U x = 0) : 0 < deriv U x := by
    have he : q x = q (Y x) := sub_eq_zero.mp hz
    have hr := ha.trans_le tx.1
    have hl := tx.2.trans_lt hc'
    have hy := (hY x tx).1
    rw [(dU x tx).deriv]
    exact w.crossing hr hl hy he (h14 x (Y x) hr hl hy he)
  have hu : 0 < U c := by
    refine FourCycles.Excursion.upcross hac (fun x hx => (dU x hx).differentiableAt) cr ?_
    have he : Y a = b := w.rightAnti.injOn (mem_Ioi.mpr (hY a hma).1) (mem_Ioi.mpr hb)
      ((hY a hma).2.trans Fab)
    change 0 ≤ q a - q (Y a)
    rw [he, qab, sub_self]
  have he : Y c = d := w.rightAnti.injOn (mem_Ioi.mpr (hY c hmc).1) (mem_Ioi.mpr hd)
    ((hY c hmc).2.trans Fcd)
  change 0 < q c - q (Y c) at hu
  rw [he, qcd, sub_self] at hu
  exact (lt_irrefl _) hu

/-- The simultaneous equations (3.3) admit at most one pair. -/
theorem unique {a b c d : ℝ} (p : Pair r F q a b) (p' : Pair r F q c d) :
    a = c ∧ b = d := by
  have hac := le_antisymm (le_of_not_gt (w.noOrdered h14 p' p)) (le_of_not_gt (w.noOrdered h14 p p'))
  subst c
  exact ⟨rfl, w.rightAnti.injOn (mem_Ioi.mpr p.2.2.1) (mem_Ioi.mpr p'.2.2.1)
    (p.2.2.2.1.symm.trans p'.2.2.2.1)⟩

/-- The combination needed to apply the no-match or the unique-match
alternative in Theorems 3.1 and 3.3. -/
theorem criteria (hF : F 1 = 0)
    (hqr : ∀ x : ℝ, 1 < x → 0 < deriv q x)
    (hd : ∀ x : ℝ, 1 < x → deriv (fun z => (z - 1) * q z) x < 0) :
    (∀ ⦃a b c d : ℝ⦄, Pair r F q a b → Pair r F q c d → a = c ∧ b = d) ∧
    (∀ x : ℝ, 1 < x → 0 < deriv (fun z => q z * F z) x) :=
  ⟨fun _ _ _ _ => w.unique h14, w.rightDerivative hF hqr hd⟩

end Well

#print axioms Well.criteria

end Chemical.Matching
