import HHDyadic

/-! Single-rounding scalar products and convolution coefficients. -/
namespace HHQ.B

def accum (f : ℕ → B) : ℕ → B
  | 0 => zero
  | n+1 => (accum f n).add (f n)

def dot (p n : ℕ) (f g : ℕ → B) : B :=
  (accum (fun i => (f i).raw (g i)) n).rnd p

def conv (p n : ℕ) (f g : ℕ → B) : B := dot p (n+1) f (fun i => g (n-i))

theorem accum_in {f : ℕ → B} {x : ℕ → ℝ} {p n : ℕ}
    (h : ∀ i < n, (f i).In p (x i)) :
    (accum f n).In p (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simpa [accum] using In.zero p
  | succ n ih =>
    rw [accum,Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem dot_in {f g : ℕ → B} {x y : ℕ → ℝ} {p n : ℕ}
    (h : ∀ i < n, (f i).In p (x i))
    (k : ∀ i < n, (g i).In p (y i)) :
    (dot p n f g).In p (∑ i ∈ Finset.range n, x i * y i) :=
  (accum_in (x := fun i => x i * y i) (n:=n) (f:=fun i => (f i).raw (g i))
    (fun i hi => (h i hi).raw (k i hi))).rnd

theorem conv_in {f g : ℕ → B} {x y : ℕ → ℝ} {p n : ℕ}
    (h : ∀ i ≤ n, (f i).In p (x i))
    (k : ∀ i ≤ n, (g i).In p (y i)) :
    (conv p n f g).In p (∑ i ∈ Finset.range (n+1), x i * y (n-i)) :=
  dot_in (f:=f) (g:=fun i => g (n-i)) (x:=x) (y:=fun i => y (n-i))
    (fun i hi => h i (by omega)) (fun i _ => k _ (by omega))

#print axioms conv_in
end HHQ.B
