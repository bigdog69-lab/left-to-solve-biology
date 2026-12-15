import HHTrialFast2
import HHEncloseConv
import HHEncodeSound

namespace HHTrial.Fast2
open HHQ

theorem mul_eq (p : ℕ) (f g : Series) {k : ℕ} (hk : k < 25) : mul p f g k = prod p f g k := by
  unfold mul
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact Pack.conv_eq (Pack.is_of h.1) (Pack.is_of h.2) hk (by omega)
  · rfl

private theorem mem_eq (f : Series) {k : ℕ} (hk : k < 25) : mem f k = f k := by
  simp [mem,hk]

private theorem accum_eq {f g : Series} {k : ℕ} (e : ∀ i < k, f i = g i) :
    B.accum f k = B.accum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [B.accum, ih (fun i h => e i (by omega)), e k k.lt_succ_self]

private theorem prod_eq {p k : ℕ} {f g r s : Series}
    (e : ∀ i ≤ k, f i = r i) (h : ∀ i ≤ k, g i = s i) :
    prod p f g k = prod p r s k := by
  unfold prod B.conv B.dot
  congr 1
  apply accum_eq
  intro i hi
  simp only [e i (by omega),h (k-i) (Nat.sub_le _ _)]

private theorem powers_eq (p : ℕ) (u : Series) (i : ℕ) {k : ℕ} (hk : k < 25) :
    powersF p u i k = powers p u i k := by
  induction i generalizing k with
  | zero => exact mem_eq _ hk
  | succ i ih =>
    simp only [powersF,powers,mem_eq _ hk,mul_eq _ _ _ hk]
    split
    · rfl
    · exact prod_eq (fun j hj => mem_eq _ (by omega)) (fun j hj => ih (by omega))

theorem rate_eq (p : ℕ) (r u : Series) {k : ℕ} (hk : k < 25) :
    rateF p r u k = rate p r u k := by
  unfold rateF rate
  rw [mem_eq _ hk]
  simp only [powers_eq _ _ _ hk]

theorem prodF_eq (p : ℕ) (f g : Series) {k : ℕ} (hk : k < 25) : prodF p f g k = prod p f g k := by
  rw [prodF,mem_eq _ hk,mul_eq _ _ _ hk]

#print axioms rate_eq
#print axioms prodF_eq
end HHTrial.Fast2
