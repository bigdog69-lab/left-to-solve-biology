import HHEventData
import HHDyadicTrial

/-! Simultaneous enclosures for the field and one directional derivative.
The two terms of the product rule are accumulated before division by the
dyadic scale. The case d = 2 recovers the acceleration from the second
time coefficient. -/
namespace HHArrival
open HHQ HHJet HHShooting HHTrial HHRate

namespace Eval
abbrev Pair := B × B

def add (a b : Pair) : Pair := (a.1.add b.1, a.2.add b.2)
def sub (a b : Pair) : Pair := (a.1.sub b.1, a.2.sub b.2)
def mul (p : ℕ) (a b : Pair) : Pair :=
  (a.1.mul b.1 p, ((a.1.raw b.2).add (a.2.raw b.1)).rnd p)
def imul (a : Pair) (z : ℤ) : Pair := (times a.1 z, times a.2 z)
def div (a : Pair) (n d : ℤ) : Pair :=
  (a.1.scale 1 n, times (a.2.scale 1 (n*d)) d)
def ratPair (p : ℕ) (n d : ℤ) : Pair := (rat p n d, B.zero)
def ratePair (p : ℕ) (r : ℕ → Fin 6 → B) (i : Fin 6) (v : Pair) : Pair :=
  (r 0 i,(r 1 i).mul (v.2.scale 1 16) p)

noncomputable section
def Valid (p : ℕ) (x y : StartData) (a : Pair) (f : StartData → ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ a.1.In p (f x) ∧ a.2.In p (fderiv ℝ f x y)

namespace Valid
variable {p : ℕ} {x y : StartData} {a b : Pair} {f g : StartData → ℝ}

theorem add (ha : Valid p x y a f) (hb : Valid p x y b g) :
    Valid p x y (Eval.add a b) (fun z => f z + g z) := by
  refine ⟨ha.1.add hb.1,ha.2.1.add hb.2.1,?_⟩
  rw [fderiv_fun_add ha.1 hb.1]
  exact ha.2.2.add hb.2.2

theorem sub (ha : Valid p x y a f) (hb : Valid p x y b g) :
    Valid p x y (Eval.sub a b) (fun z => f z - g z) := by
  refine ⟨ha.1.sub hb.1,ha.2.1.sub hb.2.1,?_⟩
  rw [fderiv_fun_sub ha.1 hb.1]
  exact ha.2.2.sub hb.2.2

theorem mul (ha : Valid p x y a f) (hb : Valid p x y b g) :
    Valid p x y (Eval.mul p a b) (fun z => f z * g z) := by
  refine ⟨ha.1.mul hb.1,ha.2.1.mul hb.2.1,?_⟩
  rw [fderiv_fun_mul ha.1 hb.1,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (g x)]
  exact ((ha.2.1.raw hb.2.2).add (ha.2.2.raw hb.2.1)).rnd

theorem imul (ha : Valid p x y a f) (z : ℤ) :
    Valid p x y (Eval.imul a z) (fun w => f w * z) := by
  refine ⟨ha.1.mul_const _,times_in ha.2.1 z,?_⟩
  rw [fderiv_mul_const ha.1,smul_apply,smul_eq_mul,mul_comm]
  exact times_in ha.2.2 z

theorem div (ha : Valid p x y a f) {n d : ℤ} (hn : 0 < n) (hd : 0 < d) :
    Valid p x y (Eval.div a n d) (fun w => f w / n) := by
  refine ⟨?_,?_,?_⟩
  · simp only [div_eq_mul_inv]; exact ha.1.mul_const _
  · simpa only [Eval.div,Int.cast_one,mul_one] using ha.2.1.scale 1 hn
  · simp only [div_eq_mul_inv]
    rw [fderiv_mul_const ha.1,smul_apply,smul_eq_mul,←div_eq_inv_mul]
    have h := times_in (ha.2.2.scale 1 (mul_pos hn hd)) d
    have dd : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rwa [Int.cast_one,mul_one,Int.cast_mul,←div_div,div_mul_cancel₀ _ dd] at h

theorem ratPair (p : ℕ) (x y : StartData) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    Valid p x y (Eval.ratPair p n d) (fun _ => (n:ℝ) / d) := by
  refine ⟨differentiableAt_const _,rat_in p n hd,?_⟩
  rw [fderiv_fun_const]
  exact B.In.zero p

theorem point {v w : Panel} (hx : Includes p v x.2) (hy : Includes p w y.2)
    {i : ℕ} (hi : i < 4) : Valid p x y (v i, w i) (fun z => row i z.2) := by
  have h := ((row i).comp (ContinuousLinearMap.snd ℝ ℝ Phase)).hasFDerivAt (x:=x)
  exact ⟨h.differentiableAt,hx i hi,by rw [show (fun z : StartData => row i z.2) =
    ⇑((row i).comp (ContinuousLinearMap.snd ℝ ℝ Phase)) from rfl, h.fderiv]; exact hy i hi⟩

theorem current (hx : a.1.In p x.1) (hy : a.2.In p y.1) :
    Valid p x y a (fun z => z.1) := by
  have h := (ContinuousLinearMap.fst ℝ ℝ Phase).hasFDerivAt (x:=x)
  exact ⟨h.differentiableAt,hx,by rw [show (fun z : StartData => z.1) =
    ⇑(ContinuousLinearMap.fst ℝ ℝ Phase) from rfl,h.fderiv]; exact hy⟩

theorem ratePair {r : ℕ → Fin 6 → B}
    (hr : ∀ k ≤ 1, ∀ i, (r k i).In p (16^k * rate (rows i) k 20))
    (hu : x.2.1 = 20) (hv : Valid p x y a (fun z => row 0 z.2)) (i : Fin 6) :
    Valid p x y (Eval.ratePair p r i a) (fun z => rows i (row 0 z.2)) := by
  have dr : HasDerivAt (rows i) (rate (rows i) 1 (row 0 x.2)) (row 0 x.2) := by
    have h := rate_deriv (rows_smooth i) 0 (row 0 x.2)
    simp only [Nat.cast_zero,zero_add,one_mul] at h
    exact h
  have de := dr.comp_hasFDerivAt x hv.1.hasFDerivAt
  have hu' : row 0 x.2 = 20 := hu
  refine ⟨de.differentiableAt,?_,?_⟩
  · dsimp only
    rw [hu']
    simpa only [Eval.ratePair,pow_zero,one_mul,rate_zero] using hr 0 (by decide) i
  · rw [show (fun z : StartData => rows i (row 0 z.2)) = rows i ∘ (fun z => row 0 z.2) from rfl,
      de.fderiv,smul_apply,smul_eq_mul,hu']
    have h := (hr 1 (by decide) i).mul (hv.2.2.scale 1 (by decide : (0:ℤ)<16))
    push_cast at h
    convert h using 1 <;> first | rfl | ring

end Valid
end
end Eval
end HHArrival
