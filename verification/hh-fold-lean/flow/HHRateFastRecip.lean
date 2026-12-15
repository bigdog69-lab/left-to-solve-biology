import HHEncodeOps
import HHRateReplay

/-!
# Checking a reciprocal series with a single packed convolution

For k > 0, the recurrence uses coefficient k-1 of the product of
the denominator tail and the proposed reciprocal. All coefficients of
that product can be checked together. Each coefficient is then separately
multiplied by the negated constant term of the reciprocal.
-/

namespace HHQ.B
open Pack

def recPack (p K : ℕ) (d q : ℕ → B) : Vec :=
  Vec.mul (K-1) p (Vec.input (K-1) (fun i => d (i+1))) (Vec.input (K-1) q)

def recVerify (p K : ℕ) (d q : ℕ → B) : Bool :=
  let z := recPack p K d q
  if decide (p ≤ 192 ∧ K ≤ 1024) && z.ok then
    decide ((d 0).inv p = q 0) && (List.range (K-1)).all
      (fun k => decide ((q 0).neg.mul (z.val.atB k) p = q (k+1)))
  else
    (List.range K).all (recTest p d q)

theorem recVerify_sound {p K : ℕ} {d q : ℕ → B} (h : recVerify p K d q = true)
    (k : ℕ) (hk : k < K) : recTest p d q k = true := by
  unfold recVerify at h
  dsimp only at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h ok
    cases k with
    | zero => simpa only [recTest,decide_eq_true_eq] using h.1
    | succ k =>
      have h' : k < K-1 := by omega
      have hq : (recPack p K d q).Is (HHTrial.prod p (fun i => d (i+1)) q) (K-1) :=
        Vec.mul_is ok.1.1 (by omega) (Vec.input_is _ _) (Vec.input_is _ _)
      have e := h.2 k h'
      rw [is_atB (hq ok.2) h'] at e
      exact decide_eq_true e
  · exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

#print axioms recVerify_sound
end HHQ.B
