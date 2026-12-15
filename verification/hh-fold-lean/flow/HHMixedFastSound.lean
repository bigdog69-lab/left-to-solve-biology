import HHMixedFast
import HHTrialFast2Sound
import HHEncloseConv4

/-! Exact agreement of the accelerated trial with the arithmetic recurrence. -/
namespace HHMixed
open HHQ HHTrial

theorem mul_eq (p : ℕ) (f g : ℕ → D) {k : ℕ} (hk : k < 25) :
    mul p f g k = D.conv p f g k := by
  unfold mul
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact Pack.conv4_eq (Pack.is_of4 h.1) (Pack.is_of4 h.2) hk (by omega)
  · rfl

private theorem memo_eq (f : ℕ → D) {k : ℕ} (hk : k < 25) : memo f k = f k := by
  simp [memo,hk]

private theorem accum_eq {f g : ℕ → D} {k : ℕ} (e : ∀ i < k, f i = g i) :
    D.accum f k = D.accum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [D.accum, ih (fun i h => e i (by omega)), e k k.lt_succ_self]

theorem conv_eq {p k : ℕ} {f g r s : ℕ → D}
    (e : ∀ i ≤ k, f i = r i) (h : ∀ i ≤ k, g i = s i) :
    D.conv p f g k = D.conv p r s k := by
  unfold D.conv
  congr 1
  apply accum_eq
  intro i hi
  simp only [e i (by omega),h (k-i) (Nat.sub_le _ _)]

private theorem mem_eq (f : Series) {k : ℕ} (hk : k < 25) : Fast2.mem f k = f k := by
  simp [Fast2.mem,hk]

private theorem accum1_eq {f g : Series} {k : ℕ} (e : ∀ i < k, f i = g i) :
    B.accum f k = B.accum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [B.accum, ih (fun i h => e i (by omega)), e k k.lt_succ_self]

theorem prod_eq {p k : ℕ} {f g r s : Series}
    (e : ∀ i ≤ k, f i = r i) (h : ∀ i ≤ k, g i = s i) :
    prod p f g k = prod p r s k := by
  unfold prod B.conv B.dot
  congr 1
  apply accum1_eq
  intro i hi
  simp only [e i (by omega),h (k-i) (Nat.sub_le _ _)]

theorem factored_eq (p : ℕ) (r : Series) (u : ℕ → D) {k : ℕ} (hk : k < 25) :
    factored p r u k = D.factored p r u k := by
  simp only [factored,memo_eq _ hk,D.factored,Fast2.mul_eq _ _ _ hk,
    Fast2.rate_eq _ _ _ hk,Prod.mk.injEq]
  refine ⟨⟨trivial,?_⟩,?_,congrArg₂ B.add ?_ ?_⟩
  all_goals
    apply prod_eq
    · intro i hi
      simp only [Fast2.rate_eq _ _ _ (hi.trans_lt hk),Fast2.prodF_eq _ _ _ (hi.trans_lt hk)]
      all_goals
        apply prod_eq
        · exact fun j hj => Fast2.rate_eq _ _ _ ((hj.trans hi).trans_lt hk)
        · exact fun j hj => mem_eq _ ((hj.trans hi).trans_lt hk)
    · exact fun i hi => mem_eq _ (hi.trans_lt hk)

theorem nextU_eq (p hn den : ℕ) (j : D) (u m n h : ℕ → D) {k : ℕ} (hk : k < 25) :
    nextU p hn den j u m n h k = D.nextU p hn den j u m n h k := by
  have f {a b c d : ℕ → D} (h₁ : ∀ i ≤ k, a i = c i) (h₂ : ∀ i ≤ k, b i = d i) :
      ∀ i ≤ k, prodF p a b i = D.conv p c d i := by
    intro i hi
    rw [prodF,memo_eq _ (hi.trans_lt hk),mul_eq _ _ _ (hi.trans_lt hk)]
    exact conv_eq (fun j hj => h₁ j (hj.trans hi)) (fun j hj => h₂ j (hj.trans hi))
  have m2 := f (a:=m) (c:=m) (b:=m) (d:=m) (by intros; rfl) (by intros; rfl)
  have n2 := f (a:=n) (c:=n) (b:=n) (d:=n) (by intros; rfl) (by intros; rfl)
  have g := f (f m2 (b:=m) (d:=m) (by intros; rfl)) (b:=h) (d:=h) (by intros; rfl)
  simp only [nextU,D.nextU,mul_eq _ _ _ hk]
  rw [conv_eq (p:=p) (g:=D.shift (-115) p u) (s:=D.shift (-115) p u) g (by intros; rfl),
    conv_eq (p:=p) (g:=D.shift 12 p u) (s:=D.shift 12 p u) (f n2 n2) (by intros; rfl)]

theorem nextGate_eq (p hn den : ℕ) (u v : ℕ → D) (a b : Series) {k : ℕ} (hk : k < 25) :
    nextGate p hn den v (factored p a u) (factored p b u) k =
    D.nextGate p hn den v (D.factored p a u) (D.factored p b u) k := by
  rw [nextGate,D.nextGate,factored_eq _ _ _ hk,mul_eq _ _ _ hk,
    conv_eq (p:=p) (g:=v) (s:=v)
      (fun i hi => factored_eq p b u (hi.trans_lt hk)) (by intros; rfl)]

theorem passes_eq (A : Table) (p hn den : ℕ) (j : D) (rs : Rates) {k : ℕ} (hk : k < 25) :
    A.passesF p hn den j rs k = A.passes D.factored p hn den j rs k := by
  simp only [Table.passesF,Table.passes,nextU_eq _ _ _ _ _ _ _ _ hk,nextGate_eq _ _ _ _ _ _ _ hk]

#print axioms passes_eq
end HHMixed
