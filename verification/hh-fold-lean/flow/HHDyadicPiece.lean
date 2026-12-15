import HHDyadicMoment

/-!
# Elementary data on a voltage piece

Use 64 guard bits before outward rounding to the required precision.
The monotonicity of each integrated exponential coefficient supplies
bounds on an entire interval, even when it contains the singular voltage.
-/
namespace HHQ
open HHRate

structure Piece where
  lo : ℤ
  hi : ℤ
  expS : ℕ
  expN : ℕ
  ecoN : ℕ
  deriving Repr

namespace Piece
def ok (w : Piece) (p : ℕ) (a d : ℤ) : Prop :=
  |a*2^p - w.lo| * 8 ≤ d * 2^p * 2^w.expS ∧
  |a*2^p - w.hi| * 8 ≤ d * 2^p * 2^w.expS

instance (w : Piece) (p : ℕ) (a d : ℤ) : Decidable (ok w p a d) := by
  unfold ok; infer_instance

def Valid (w : Piece) (p : ℕ) : Prop :=
  w.ok p 10 10 ∧ w.ok p 25 10 ∧ w.ok p 30 10 ∧
  w.ok p 0 80 ∧ w.ok p 0 18 ∧ w.ok p 0 20

instance (w : Piece) (p : ℕ) : Decidable (Valid w p) := by
  unfold Valid; infer_instance

def endpoint (w : Piece) (p : ℕ) (a d v : ℤ) : B :=
  expQ (p+64) w.expN w.expS (a*2^p-v) (d*2^p)

def eco (w : Piece) (p : ℕ) (a v : ℤ) (k : ℕ) : B :=
  momentQ (p+64) (arg (floorArg (p+64) (a*2^p-v) (10*2^p)))
    (w.endpoint p a 10 v) (max k w.ecoN) k

def ex (w : Piece) (p : ℕ) (a d : ℤ) : B :=
  B.enclose (w.endpoint p a d w.hi) (w.endpoint p a d w.lo) 64

def emom (w : Piece) (p : ℕ) (a : ℤ) (k : ℕ) : B :=
  B.enclose (w.eco p a w.hi k) (w.eco p a w.lo k) 64

def en (w : Piece) (p k : ℕ) := w.emom p 10 k
def em (w : Piece) (p k : ℕ) := w.emom p 25 k
def xh (w : Piece) (p : ℕ) := w.ex p 30 10
def bn (w : Piece) (p : ℕ) := w.ex p 0 80
def bm (w : Piece) (p : ℕ) := w.ex p 0 18
def ah (w : Piece) (p : ℕ) := w.ex p 0 20

variable {w : Piece} {p : ℕ} {a d v : ℤ} {u : ℝ}

private theorem limits (hd : 0 < d) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) :
    (↑(a*2^p-w.hi:ℤ):ℝ)/↑(d*2^p:ℤ) ≤ ((a:ℝ)-u)/d ∧
    ((a:ℝ)-u)/d ≤ (↑(a*2^p-w.lo:ℤ):ℝ)/↑(d*2^p:ℤ) := by
  have hp : (0:ℝ) < 2^p := by positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [mul_comm (d:ℝ), ← div_div, ← div_div,div_le_div_iff_of_pos_right hd',
    div_le_div_iff_of_pos_right hd',div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith [hu.1,hu.2]

theorem ok.ex_in (h : w.ok p a d) (hd : 0 < d)
    (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) :
    (w.ex p a d).In p (Real.exp (((a:ℝ)-u)/d)) := by
  have h' := limits (a:=a) hd hu
  have hd' : (0:ℤ)<d*2^p := by positivity
  exact B.enclose_in (expQ_in _ _ _ _ hd' h.2) (expQ_in _ _ _ _ hd' h.1)
    (Real.exp_le_exp.mpr h'.1) (Real.exp_le_exp.mpr h'.2)

private theorem eco_in {w : Piece}
    (h : |a*2^p-v| * 8 ≤ 10 * 2^p * 2^w.expS) (k : ℕ) :
    (w.eco p a v k).In (p+64) (ecoef k ((↑(a*2^p-v:ℤ):ℝ)/↑(10*2^p:ℤ))) := by
  have hd : (0:ℤ)<10*2^p := by positivity
  exact momentQ_in (floorArg_in _ _ hd) (expQ_in _ _ _ _ hd h) _ _ (le_max_left _ _)

theorem ok.emo_in (h : w.ok p a 10)
    (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) (k : ℕ) :
    (w.emom p a k).In p (ecoef k (((a:ℝ)-u)/10)) := by
  have h' := limits (a:=a) (by decide : (0:ℤ)<10) hu
  rw [Int.cast_ofNat] at h'
  exact B.enclose_in (eco_in (w:=w) h.2 k) (eco_in (w:=w) h.1 k)
    (ecoef_mono k h'.1) (ecoef_mono k h'.2)

namespace Valid
variable (h : w.Valid p) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi)
include h hu

theorem en (k : ℕ) : (w.en p k).In p (ecoef k ((10-u)/10)) := by
  simpa only [Piece.en,Int.cast_ofNat] using h.1.emo_in hu k

theorem em (k : ℕ) : (w.em p k).In p (ecoef k ((25-u)/10)) := by
  simpa only [Piece.em,Int.cast_ofNat] using h.2.1.emo_in hu k

theorem xh : (w.xh p).In p (Real.exp ((30-u)/10)) := by
  simpa only [Piece.xh,Int.cast_ofNat] using h.2.2.1.ex_in (by decide) hu

theorem bn : (w.bn p).In p (Real.exp (-u/80)) := by
  simpa only [Piece.bn,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.1.ex_in (by decide) hu

theorem bm : (w.bm p).In p (Real.exp (-u/18)) := by
  simpa only [Piece.bm,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.2.1.ex_in (by decide) hu

theorem ah : (w.ah p).In p (Real.exp (-u/20)) := by
  simpa only [Piece.ah,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.2.2.ex_in (by decide) hu

end Valid
#print axioms Valid.en
#print axioms Valid.bm
end Piece
end HHQ
