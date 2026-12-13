import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
A change of coordinates for the Wilhelm–Heinrich problem.
The time variable and all common periods are unchanged.
-/

namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle

abbrev Path := ℝ → ℝ

def ScalarCycle (k p b d q : ℝ) (x v a : Path) : Prop :=
  (∀ t, 0 < x t ∧ v t < k ∧ a t < b * (k - v t)) ∧
  (∀ t, HasDerivAt x (v t * x t) t ∧ HasDerivAt v (a t) t ∧
    HasDerivAt a (b*q*(k-v t) - (b+q)*a t - p*d*q*x t) t) ∧
  (∃ T, 0 < T ∧ ∀ t, x (t+T) = x t ∧ v (t+T) = v t ∧ a (t+T) = a t) ∧
  (∃ s t, x s ≠ x t ∨ v s ≠ v t ∨ a s ≠ a t)

def First (k p : ℝ) (y : Path) : Path := fun t => k - p*y t
def Second (k p b q : ℝ) (y z : Path) : Path :=
  fun t => b*(k-First k p y t) - p*q*z t

noncomputable def RecoverY (k p : ℝ) (v : Path) : Path := fun t => (k-v t)/p
noncomputable def RecoverZ (k p b q : ℝ) (v a : Path) : Path :=
  fun t => (b*(k-v t)-a t)/(p*q)

private theorem undo {p q : ℝ} (k b : ℝ) (hp : 0 < p) (hq : 0 < q) (y z : Path) :
    RecoverY k p (First k p y) = y ∧
    RecoverZ k p b q (First k p y) (Second k p b q y z) = z := by
  constructor <;> funext t <;> simp only [First, Second, RecoverY, RecoverZ] <;> field_simp <;> ring

private theorem redo {p q : ℝ} (k b : ℝ) (hp : 0 < p) (hq : 0 < q) (v a : Path) :
    First k p (RecoverY k p v) = v ∧
    Second k p b q (RecoverY k p v) (RecoverZ k p b q v a) = a := by
  constructor <;> funext t <;> simp only [First, Second, RecoverY, RecoverZ] <;>
    field_simp <;> ring

theorem toScalar {h p b d q : ℝ} {x y z : Path} (hp : 0 < p) (hq : 0 < q) (hc : IsCycle h p b d q x y z) :
    ScalarCycle (h-d) p b d q x (First (h-d) p y) (Second (h-d) p b q y z) := by
  obtain ⟨pos, derivs, ⟨T, hT, per⟩, ⟨s, t, ne⟩⟩ := hc
  refine ⟨?_, ?_, ⟨T, hT, ?_⟩, ⟨s, t, ?_⟩⟩
  · intro i
    obtain ⟨hx, hy, hz⟩ := pos i
    exact ⟨hx, sub_lt_self _ (mul_pos hp hy), sub_lt_self _ (mul_pos (mul_pos hp hq) hz)⟩
  · intro i
    obtain ⟨hx, hy, hz⟩ := derivs i
    have hv := (hy.const_mul p).const_sub (h-d)
    have ha := ((hv.const_sub (h-d)).const_mul b).sub (hz.const_mul (p*q))
    refine ⟨?_, ?_, ?_⟩
    · rw [show First (h-d) p y i * x i = (h-d) * x i - p * x i * y i by unfold First; ring]
      exact hx
    · rw [show Second (h-d) p b q y z i = -(p * (q*z i-b*y i)) by unfold Second First; ring]
      exact hv
    · rw [show b*q*(h-d-First (h-d) p y i) - (b+q)*Second (h-d) p b q y z i -
              p*d*q*x i = b * - - (p * (q*z i-b*y i)) - p*q*(d*x i-q*z i) by
            unfold Second First; ring]
      exact ha
  · intro i
    obtain ⟨hx, hy, hz⟩ := per i
    simp only [Second, First, hx, hy, hz, and_self]
  · by_contra hn
    have nx := (not_or.mp hn).1
    have na := (not_or.mp (not_or.mp hn).2).2
    have hv := not_not.mp (not_or.mp (not_or.mp hn).2).1
    have ha := not_not.mp na
    obtain ⟨ey, ez⟩ := undo (h-d) b hp hq y z
    have hy : y s = y t := by rw [← ey]; unfold RecoverY; rw [hv]
    have hz : z s = z t := by rw [← ez]; unfold RecoverZ; rw [hv, ha]
    exact ne.elim nx (fun e => e.elim (fun g => g hy) (fun g => g hz))

theorem fromScalar {h p b d q : ℝ} {x v a : Path} (hp : 0 < p) (hq : 0 < q) (hc : ScalarCycle (h-d) p b d q x v a) :
    IsCycle h p b d q x (RecoverY (h-d) p v) (RecoverZ (h-d) p b q v a) := by
  obtain ⟨pos, derivs, ⟨T, hT, per⟩, ⟨s, t, ne⟩⟩ := hc
  refine ⟨?_, ?_, ⟨T, hT, ?_⟩, ⟨s, t, ?_⟩⟩
  · intro i
    obtain ⟨hx, hv, ha⟩ := pos i
    exact ⟨hx, div_pos (sub_pos.mpr hv) hp, div_pos (sub_pos.mpr ha) (mul_pos hp hq)⟩
  · intro i
    obtain ⟨hx, hv, ha⟩ := derivs i
    have ht := hv.const_sub (h-d)
    have hy := ht.div_const p
    have hz := ((ht.const_mul b).sub ha).div_const (p*q)
    refine ⟨?_, ?_, ?_⟩
    · rw [show (h-d)*x i-p*x i*RecoverY (h-d) p v i = v i*x i by
            unfold RecoverY; field_simp; ring]
      exact hx
    · rw [show q*RecoverZ (h-d) p b q v a i - b*RecoverY (h-d) p v i = -a i/p by
            unfold RecoverZ RecoverY; field_simp; ring]
      exact hy
    · rw [show d*x i-q*RecoverZ (h-d) p b q v a i =
              (b*(-a i)-(b*q*(h-d-v i)-(b+q)*a i-p*d*q*x i))/(p*q) by
            unfold RecoverZ; field_simp; ring]
      exact hz
  · intro i
    obtain ⟨hx, hv, ha⟩ := per i
    simp only [RecoverZ, RecoverY, hx, hv, ha, and_self]
  · by_contra hn
    have nx := (not_or.mp hn).1
    have hy := not_not.mp (not_or.mp (not_or.mp hn).2).1
    have hz := not_not.mp (not_or.mp (not_or.mp hn).2).2
    obtain ⟨ev, ea⟩ := redo (h-d) b hp hq v a
    have hv : v s = v t := by rw [← ev]; unfold First; rw [hy]
    have ha : a s = a t := by rw [← ea]; unfold Second First; rw [hy, hz]
    exact ne.elim nx (fun e => e.elim (fun g => g hv) (fun g => g ha))

theorem cycle_iff_scalar {h p b d q : ℝ} {x y z : Path} (hp : 0 < p) (hq : 0 < q) :
    IsCycle h p b d q x y z ↔
    ScalarCycle (h-d) p b d q x (First (h-d) p y) (Second (h-d) p b q y z) := by
  refine ⟨toScalar hp hq, fun hc => ?_⟩
  obtain ⟨ey, ez⟩ := undo (h-d) b hp hq y z
  simpa only [ey, ez] using fromScalar hp hq hc

/-- This quantifier pattern is exactly that of the project statement. -/
def OneOrbit (C : Path → Path → Path → Prop) : Prop :=
  ∃ x y z, C x y z ∧
    ∀ u v w, C u v w → ∃ τ : ℝ, ∀ t : ℝ,
      u t = x (t+τ) ∧ v t = y (t+τ) ∧ w t = z (t+τ)

/-- Equivalent uniqueness questions, with no change to the translation witness. -/
theorem oneOrbit_iff_scalar {h p b d q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    OneOrbit (IsCycle h p b d q) ↔ OneOrbit (ScalarCycle (h-d) p b d q) := by
  constructor
  · rintro ⟨x, y, z, hc, hu⟩
    refine ⟨_, _, _, toScalar hp hq hc, ?_⟩
    intro u v a hs
    obtain ⟨τ, ht⟩ := hu _ _ _ (fromScalar hp hq hs)
    obtain ⟨ev, ea⟩ := redo (h-d) b hp hq v a
    refine ⟨τ, fun t => ?_⟩
    obtain ⟨hx, hy, hz⟩ := ht t
    rw [← ev, ← ea]
    simp only [Second, First, hx, hy, hz, and_self]
  · rintro ⟨x, v, a, hc, hu⟩
    refine ⟨_, _, _, fromScalar hp hq hc, ?_⟩
    intro u y z hs
    obtain ⟨τ, ht⟩ := hu _ _ _ (toScalar hp hq hs)
    obtain ⟨ey, ez⟩ := undo (h-d) b hp hq y z
    refine ⟨τ, fun t => ?_⟩
    obtain ⟨hx, hv, ha⟩ := ht t
    rw [← ey, ← ez]
    simp only [RecoverY, RecoverZ, hx, hv, ha, and_self]

/-! ## Reduction to two dimensionless parameters -/

noncomputable def change (S c : ℝ) (x : Path) : Path := fun t => c * x (t / S)

private theorem change_scalar {x v a : Path} {k p b d q S c P D : ℝ}
    (hs : 0 < S) (hc : 0 < c) (matchRate : p*d = c*S^2*(P*D))
    (hcy : ScalarCycle (S*k) p (S*b) d (S*q) x v a) :
    ScalarCycle k P b D q (change S c x) (change S (1/S) v) (change S (1/S^2) a) := by
  obtain ⟨pos, der, ⟨T, hT, per⟩, ⟨s, t, ne⟩⟩ := hcy
  refine ⟨?_, ?_, ⟨S*T, mul_pos hs hT, ?_⟩, ⟨s*S, t*S, ?_⟩⟩
  · intro i
    obtain ⟨hx, hv, ha⟩ := pos (i/S)
    unfold change
    refine ⟨mul_pos hc hx, ?_, ?_⟩
    · rw [one_div, inv_mul_lt_iff₀ hs]
      exact hv
    · rw [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hs)]
      calc
        _ < S * b * (S * k - v (i/S)) := ha
        _ = _ := by field_simp
  · intro i
    obtain ⟨hx,hv,ha⟩ := der (i/S)
    have dtime : HasDerivAt (fun t : ℝ => t / S) (1/S) i :=
      (hasDerivAt_id' i).div_const S
    unfold change
    refine ⟨?_, ?_, ?_⟩
    · convert ((hx.comp i dtime).const_mul c) using 1 <;> try rfl
      ring
    · convert ((hv.comp i dtime).const_mul (1/S)) using 1 <;> try rfl
      ring
    · convert ((ha.comp i dtime).const_mul (1/S^2)) using 1 <;> try rfl
      rw [matchRate]
      field_simp
  · intro i
    obtain ⟨hx,hv,ha⟩ := per (i/S)
    have hi : (i+S*T)/S = i/S+T := by field_simp
    simp only [change, hi, hx, hv, ha, and_self]
  · simp only [change, mul_div_cancel_right₀ _ hs.ne']
    exact ne.imp (fun h => (mul_right_inj' hc.ne').not.mpr h)
      (Or.imp (fun h => (mul_right_inj' (one_div_ne_zero hs.ne')).not.mpr h)
        (fun h => (mul_right_inj' (one_div_ne_zero (pow_ne_zero 2 hs.ne'))).not.mpr h))

private theorem one_change {k p b d q S c P D : ℝ}
    (hs : 0 < S) (hc : 0 < c) (matchRate : p*d = c*S^2*(P*D))
    (ho : OneOrbit (ScalarCycle (S*k) p (S*b) d (S*q))) :
    OneOrbit (ScalarCycle k P b D q) := by
  obtain ⟨x,v,a,hcy,hu⟩ := ho
  refine ⟨_, _, _, change_scalar hs hc matchRate hcy, ?_⟩
  intro y w z hz
  have matchInv : P*D = c⁻¹*(S⁻¹)^2*(p*d) := by rw [matchRate]; field_simp
  have hi : ScalarCycle (S⁻¹*(S*k)) P (S⁻¹*(S*b)) D (S⁻¹*(S*q)) y w z := by
    simpa [hs.ne'] using hz
  obtain ⟨τ,hτ⟩ := hu _ _ _ (change_scalar (inv_pos.mpr hs) (inv_pos.mpr hc) matchInv hi)
  refine ⟨τ*S, fun i => ?_⟩
  obtain ⟨hy,hw,hz'⟩ := hτ (i/S)
  have arg : (i/S)/S⁻¹ = i := by simp [hs.ne']
  have arg2 : (i+τ*S)/S = i/S+τ := by field_simp
  simp only [change, arg] at hy hw hz'
  simp only [change, arg2]
  rw [← hy, ← hw, ← hz']
  field_simp; simp

/-- Dimensionless system with m = gain divided by the sum of filter rates
and r = the first filter rate divided by the same sum. -/
def Reduced (m r : ℝ) : Prop := OneOrbit (ScalarCycle m r r 1 (1-r))

theorem normalize {h p b d q : ℝ} (hp : 0 < p) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q) :
    OneOrbit (IsCycle h p b d q) ↔ Reduced ((h-d)/(b+q)) (b/(b+q)) := by
  rw [oneOrbit_iff_scalar hp hq]
  unfold Reduced
  have hs := add_pos hb hq
  have hc : 0 < p*d/(b*(b+q)) := by positivity
  have hs1 : (b+q)*((h-d)/(b+q)) = h-d := by field_simp
  have hs2 : (b+q)*(b/(b+q)) = b := by field_simp
  have hs3 : (b+q)*(1-b/(b+q)) = q := by field_simp; ring
  constructor
  · intro H
    apply one_change hs hc (p := p) (d := d)
    · field_simp
    · rwa [hs1, hs2, hs3]
  · intro H
    apply one_change (inv_pos.mpr hs) (inv_pos.mpr hc) (p := b/(b+q)) (d := 1)
    · field_simp
    · have hq' : (b+q)⁻¹*q = 1-b/(b+q) := by field_simp; ring
      rwa [hq', inv_mul_eq_div, inv_mul_eq_div]

/-- The whole five-rate conjecture is equivalent to this two-parameter question. -/
theorem reduce_problem :
    (∀ h p b d q : ℝ, 0 < h → 0 < p → 0 < b → 0 < d → 0 < q →
      b+q < h-d → OneOrbit (IsCycle h p b d q)) ↔
    (∀ m r : ℝ, 1 < m → 0 < r → r < 1 → Reduced m r) := by
  constructor
  · intro H m r hm hr hr'
    have hg : 0 < 1-r := sub_pos.mpr hr'
    have hh := H (m+1) 1 r 1 (1-r) (by linarith) one_pos hr one_pos hg (by linarith)
    rw [normalize one_pos hr one_pos hg, show r+(1-r) = 1 by ring] at hh
    simpa using hh
  · intro H h p b d q _ hp hb hd hq hh
    rw [normalize hp hb hd hq]
    exact H _ _ ((one_lt_div (add_pos hb hq)).mpr hh) (div_pos hb (add_pos hb hq))
      ((div_lt_one (add_pos hb hq)).mpr (lt_add_of_pos_right b hq))

/-- Match the exact type of the proposed theorem without using its placeholder. -/
theorem project_iff_reduced :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) ↔
    (∀ m r : ℝ, 1 < m → 0 < r → r < 1 → Reduced m r) :=
  reduce_problem

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
