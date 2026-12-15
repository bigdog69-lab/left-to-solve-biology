import HHRateReadout
import HHRateReplay
import HHDyadicPiece

/-!
# Verifying staged coefficient rows on one voltage subinterval

The input rows en, em and dh are coefficients of the three denominators.
The rows qn, qm and qh record the reciprocal recurrence. Checking a
single coefficient only reads earlier rows of that table.
-/
namespace HHRate
open HHQ HHFold

def RowCheck (w : Piece) (p : ℕ) (xh : B) (en em dh qn qm qh : ℕ → B) (j : ℕ) : Bool :=
  decide (w.en p j = en j) &&
  decide (w.em p j = em j) &&
  decide (denTable p xh j = dh j) &&
  B.recTest p en qn j &&
  B.recTest p em qm j &&
  B.recTest p dh qh j

theorem piece_in {p : ℕ} {w : Piece} {u : ℝ} {xh : B} {en em dh qn qm qh : ℕ → B}
    (k : ℕ) (hw : w.Valid p)
    (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi)
    (hn : 0 < (w.en p 0).lo) (hm : 0 < (w.em p 0).lo)
    (hd : 0 < (denTable p (w.xh p) 0).lo) (he : w.xh p = xh)
    (hc : ∀ j ≤ k, RowCheck w p xh en em dh qn qm qh j = true) :
    (qn k).In p (rate psi k ((10-u)/10)) ∧
    (qm k).In p (rate psi k ((25-u)/10)) ∧
    (qh k).In p (16^k * rate betaH k u) := by
  simp only [RowCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  have h0 := hc 0 (Nat.zero_le k)
  rw [h0.1] at hn
  rw [h0.2.1] at hm
  rw [he, h0.2.2.1] at hd
  rw [← B.recTest_eq (n:=k) (fun j hj => (hc j hj).2.2.2.1),
      ← B.recTest_eq (n:=k) (fun j hj => (hc j hj).2.2.2.2.1),
      ← B.recTest_eq (n:=k) (fun j hj => (hc j hj).2.2.2.2.2)]
  refine ⟨rate_psi_in (.inr hn) k _ ?_,rate_psi_in (.inr hm) k _ ?_,
    rate_inv_scaled_in denH_smooth betaH_smooth
      (fun z => mul_inv_cancel₀ (denH_ne z)) (.inr hd) k u 16 ?_⟩
  · intro j hj
    rw [←(hc j hj).1]
    exact hw.en hu j
  · intro j hj
    rw [←(hc j hj).2.1]
    exact hw.em hu j
  · intro j hj
    rw [←(hc j hj).2.2.1,←he]
    exact denTable_in (hw.xh hu) j

end HHRate
