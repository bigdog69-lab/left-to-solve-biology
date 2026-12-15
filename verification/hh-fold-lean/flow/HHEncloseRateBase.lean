import HHEncodeVec
import HHTrial
import HHEncloseLanes

/-!
# Triangular structure of the gate substitution

Powers of the centered voltage vanish exactly below their degree. This
allows all degrees to share one weighted sum, with a separate constant.
-/
namespace HHQ.Pack

private theorem raw_zero (a : B) : a.raw B.zero = B.zero := by
  simp [B.raw,B.zero,B.mag]

private theorem zero_raw (a : B) : B.zero.raw a = B.zero := by
  simp [B.raw,B.zero]

private theorem add_zeroB (a : B) : a.add B.zero = a := by simp [B.add,B.zero]

private theorem accum_const {f : ℕ → B} {k m : ℕ} (hle : k ≤ m)
    (h : ∀ i < m, k ≤ i → f i = B.zero) :
    B.accum f m = B.accum f k := by
  induction m with
  | zero => rw [show k = 0 by omega]
  | succ m ih =>
    by_cases eq : k = m+1
    · rw [eq]
    rw [B.accum,h m (by omega) (by omega),add_zeroB]
    exact ih (by omega) (fun i hi => h i (by omega))

theorem powers_nil (p : ℕ) (u : HHTrial.Series) {i k : ℕ} (hk : k ≤ i) :
    HHTrial.powers p u i k = B.zero := by
  cases i with
  | zero => simp [show k = 0 by omega,HHTrial.powers,HHTrial.delta]
  | succ i => simp [HHTrial.powers,show k < i+2 by omega]

theorem powers_shift (p : ℕ) (u : HHTrial.Series) (i : ℕ) :
    HHTrial.powers p u (i+1) =
      HHTrial.prod p (HHTrial.delta u) (HHTrial.powers p u i) := by
  ext k
  by_cases h : k < i+2
  · rw [powers_nil p u (show k ≤ i+1 from Nat.le_of_lt_succ h)]
    unfold HHTrial.prod B.conv B.dot
    rw [accum_const (k:=0) (Nat.zero_le _) (by
      intro j hj _
      dsimp only
      by_cases hj' : j = 0
      · rw [hj',show HHTrial.delta u 0 = B.zero by simp [HHTrial.delta],zero_raw]
      · rw [powers_nil p u (by omega : k-j ≤ i),raw_zero])]
    simp [B.accum,B.rnd,B.reduce,B.zero]
  · simp [HHTrial.powers,h]

def allDots (m p : ℕ) (r u : HHTrial.Series) (k : ℕ) :=
  B.dot p m (fun i => r (i+1)) (fun i => HHTrial.powers p u i k)

theorem allDots_eq (p : ℕ) (r u : HHTrial.Series) {m k : ℕ} (hk : k ≤ m) :
    allDots m p r u k =
      B.dot p k (fun i => r (i+1)) (fun i => HHTrial.powers p u i k) := by
  unfold allDots B.dot
  rw [accum_const hk (by
    intro i _ hi
    dsimp only
    rw [powers_nil p u hi,raw_zero])]

theorem allDots_zero (m p : ℕ) (r u : HHTrial.Series) :
    allDots m p r u 0 = B.zero := by
  rw [allDots_eq p r u (Nat.zero_le m)]
  simp [B.dot,B.accum,B.rnd,B.reduce,B.zero]

private theorem weight_digit {d : ℕ} (hd : d ≤ bound) (k : ℕ) :
    digit d k = if k = 0 then d else 0 := by
  have h : d < base := hd.trans_lt (by unfold bound base; decide +kernel)
  cases k with
  | zero => rw [digit_zero, Nat.mod_eq_of_lt h]; rfl
  | succ k => rw [digit_succ,Nat.div_eq_of_lt h]; simp [digit]

theorem is_prepend {n : ℕ} {a : B} {x : Pack} {f : ℕ → B} (ha : fits a = true)
    (hx : x.Is f n) (hzero : f 0 = B.zero) :
    ((weight a).plus x).Is (fun k => if k = 0 then a else f k) n := by
  rw [fits,decide_eq_true_eq] at ha
  have hlim : bound + bound < base := by unfold bound base; decide +kernel
  intro k hk
  have add {d y : ℕ} (hd : d ≤ bound) (hy : ∀ i<n, digit y i ≤ bound) :
      digit (d+y) k = (if k = 0 then d else 0) + digit y k := by
    have hi (i : ℕ) (hl : i ≤ k) : digit d i + digit y i < base := by
      rw [weight_digit hd]
      exact (Nat.add_le_add (by split <;> omega) (hy i (hl.trans_lt hk))).trans_lt hlim
    rw [digit_add hi,weight_digit hd]
  simp only [plus,weight,
    add ha.1 (y:=x.pos) (fun i hi => (hx i hi).2.2.2.1),
    add ha.2.1 (y:=x.neg) (fun i hi => (hx i hi).2.2.2.2.1),
    add ha.2.2.2 (y:=x.rad) (fun i hi => (hx i hi).2.2.2.2.2)]
  have ht := hx k hk
  by_cases e : k = 0
  · simp [e,hzero,B.zero] at ht
    simp [e,ht.1,ht.2.1,ht.2.2.1,Int.toNat_of_nonneg ha.2.2.1,ha.1,ha.2.1,ha.2.2.2]
  · simpa [e] using ht

end HHQ.Pack
