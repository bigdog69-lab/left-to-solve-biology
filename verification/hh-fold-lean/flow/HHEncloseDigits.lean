import HHEnclosePack

/-! Kronecker substitution for a truncation of two natural coefficient series.

The representations may contain arbitrary higher digits. Products need
a no-carry hypothesis only when the output coefficient is extracted.
-/
namespace HHQ.Pack

def tail (f : ℕ → ℕ) (i : ℕ) := f (i+1)

def Rep (x : ℕ) (f : ℕ → ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ y, x = f 0 + base*y ∧ Rep y (tail f) n

def diag (f g : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), f i * g (k-i)

variable {x y n : ℕ} {f g : ℕ → ℕ}

theorem Rep.congr (hx : Rep x f n) (hg : ∀ i < n, f i = g i) : Rep x g n := by
  induction n generalizing x f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    exact ⟨x', by rw [e,hg 0 (by omega)], ih h (fun i hi => hg _ (by omega))⟩

theorem Rep.shorten (hx : Rep x f (n+1)) : Rep x f n := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    exact ⟨x',e,ih h⟩

theorem Rep.add (hx : Rep x f n) (hy : Rep y g n) :
    Rep (x+y) (fun i => f i + g i) n := by
  induction n generalizing x y f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    obtain ⟨y',d,k⟩ := hy
    exact ⟨x'+y',by rw [e,d]; ring,ih h k⟩

theorem Rep.scale (hx : Rep x f n) (c : ℕ) : Rep (c*x) (fun i => c*f i) n := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    exact ⟨c*x',by rw [e]; ring,ih h⟩

theorem Rep.mul (hx : Rep x f n) (hy : Rep y g n) : Rep (x*y) (diag f g) n := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    let v := fun i => if i = 0 then 0 else diag (tail f) g (i-1)
    have r : Rep (base*(x'*y)) v (n+1) := by
      refine ⟨x'*y, by simp [v], (ih h hy.shorten).congr ?_⟩
      intro i hi
      simp [v,tail]
    rw [e,add_mul,mul_assoc]
    apply ((hy.scale (f 0)).add r).congr
    intro i hi
    cases i with
    | zero => simp [v,diag]
    | succ i =>
      unfold diag
      rw [Finset.sum_range_succ']
      simp [v,diag,tail,add_comm]

theorem digit_zero (x : ℕ) : digit x 0 = x % base := by simp [digit]

theorem digit_succ (x k : ℕ) : digit x (k+1) = digit (x/base) k := by
  simp only [digit,base,Nat.div_div_eq_div_mul, mul_add,mul_one,
    show 480*k+480 = 480+480*k by omega,pow_add]

theorem rep_digit (x n : ℕ) : Rep x (digit x) n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨x/base, by rw [digit_zero,Nat.mod_add_div], (ih _).congr ?_⟩
    exact fun i _ => (digit_succ x i).symm

theorem Rep.get (hx : Rep x f n) {k : ℕ} (hk : k < n) (hs : ∀ i ≤ k, f i < base) :
    digit x k = f k := by
  induction n generalizing x f k with
  | zero => omega
  | succ n ih =>
    obtain ⟨x',e,h⟩ := hx
    have b := hs 0 (Nat.zero_le _)
    cases k with
    | zero =>
      rw [digit_zero,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
    | succ k =>
      have t : 0 < base := by unfold base; positivity
      rw [digit_succ,e,Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt b,zero_add]
      exact ih h (by omega : k<n) (fun i hi => hs _ (by omega))

end HHQ.Pack
