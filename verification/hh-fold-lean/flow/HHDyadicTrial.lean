import HHTrial
import HHRateNext

/-! Verification of the integer voltage recurrence, including the constant
leak term and the degree-zero contribution of the applied current. -/
namespace HHTrial
open HHQ

theorem times_in {x : ℝ} {a : B} {p : ℕ} (ha : a.In p x) (n : ℤ) :
    (times a n).In p (x*n) := by
  simp only [B.In,B.Near,times,Int.cast_mul,Int.cast_abs]
  rw [mul_right_comm x,←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private theorem shift_covered {p k : ℕ} {u : Series} {U : ℕ → ℝ}
    (hu : ∀ i ≤ k, (u i).In p (U i)) (a : ℤ) :
    ∀ i ≤ k, (shift a p u i).In p (HHRate.shift a U i) := by
  intro i hi
  unfold shift HHRate.shift
  split
  · exact (hu 0 (Nat.zero_le _)).add (by simp [B.In,B.Near])
  · exact hu i hi

private theorem prod_covered {p k : ℕ} {u v : Series} {U V : ℕ → ℝ}
    (hu : ∀ i ≤ k, (u i).In p (U i)) (hv : ∀ i ≤ k, (v i).In p (V i)) :
    ∀ i ≤ k, (prod p u v i).In p (HHRate.prod U V i) :=
  fun _ hi => B.conv_in (fun j hj => hu j (hj.trans hi)) (fun j hj => hv j (hj.trans hi))

theorem nextU_in {p hn den k : ℕ} {j : B} {J : ℝ} {u m n h : Series}
    {U M N H : ℕ → ℝ} (hd : 0 < den) (hj : j.In p J)
    (hu : ∀ i ≤ k, (u i).In p (U i)) (hm : ∀ i ≤ k, (m i).In p (M i))
    (hnn : ∀ i ≤ k, (n i).In p (N i)) (hh : ∀ i ≤ k, (h i).In p (H i)) :
    (nextU p hn den j u m n h k).In p (HHRate.nextU ((hn:ℝ)/den) J U M N H k) := by
  have m3 := prod_covered (prod_covered hm hm) hm
  have g := prod_covered m3 hh
  have n2 := prod_covered hnn hnn
  have n4 := prod_covered n2 n2
  have a := prod_covered g (shift_covered hu (-115)) k le_rfl
  have b := prod_covered n4 (shift_covered hu 12) k le_rfl
  have c := ((times_in a (-1200)).add (times_in b (-360))).add (times_in (hu k le_rfl) (-3))
  have d := (c.add (times_in hj 10)).add (rat_in p 31839 (by decide : (0:ℤ)<1000))
  push_cast at c d
  have scale {e : B} {v : ℝ} (he : e.In p v) :
      (e.scale hn (10*((k:ℤ)+1)*den)).In p (v*((hn:ℝ)/den)/(10*((k:ℝ)+1))) := by
    have h := he.scale hn (by positivity : (0:ℤ)<10*((k:ℤ)+1)*den)
    push_cast at h
    rw [←mul_div_assoc,div_div,mul_comm (den:ℝ)]
    exact h
  unfold nextU HHRate.nextU
  dsimp only
  split
  · exact scale d
  · exact scale c

#print axioms nextU_in
end HHTrial
