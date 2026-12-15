import HHEventDefs

/-!
# Signs on the voltage-section tubes of the 345-step integration mesh

Entries of each state enclosure are integer pairs in units of 2⁻¹²⁸.
The crossing decisions use the 1952 differential equation for voltage.
-/
noncomputable section
open Set HHFold
namespace HHMesh

structure Band where
  lo : ℤ
  hi : ℤ

def unit : ℤ := 2^128

def Band.In (b : Band) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * unit ∧ x * unit ≤ b.hi

structure Box where
  len : ℕ
  u : Band
  m : Band
  n : Band
  h : Band

def Box.In (b : Box) (x : Phase) : Prop :=
  b.u.In x.1 ∧ b.m.In (x.2 0) ∧ b.n.In (x.2 1) ∧ b.h.In (x.2 2)

def Box.time (b : Box) : ℝ := b.len / (2^14:ℝ)

def Box.up (b : Box) : Prop :=
  19*unit ≤ b.u.lo ∧ b.u.hi ≤ 21*unit ∧ unit ≤ 4*b.m.lo ∧
  0 ≤ b.n.lo ∧ 20*b.n.hi ≤ 9*unit ∧ 17*unit ≤ 50*b.h.lo

def Box.down (b : Box) : Prop :=
  19*unit ≤ b.u.lo ∧ b.u.hi ≤ 21*unit ∧ 0 ≤ b.m.lo ∧
  50*b.m.hi ≤ 37*unit ∧ 37*unit ≤ 50*b.n.lo ∧ 0 ≤ b.h.lo ∧ 100*b.h.hi ≤ 7*unit

def Box.ordinary (b : Box) (first : Prop) : Prop :=
  0 < b.len ∧ (20*unit < b.u.lo ∨ b.u.hi < 20*unit ∨ b.down ∨ first ∧ b.up)

instance (b : Box) : Decidable b.up := by unfold Box.up; infer_instance
instance (b : Box) : Decidable b.down := by unfold Box.down; infer_instance
instance (b : Box) (first : Prop) [Decidable first] : Decidable (b.ordinary first) := by
  unfold Box.ordinary; infer_instance

private theorem un : (0:ℝ) < unit := by norm_num [unit]

theorem Band.gt20 {b : Band} {x : ℝ} (q : 20*unit < b.lo) (hx : b.In x) : 20 < x :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le (by exact_mod_cast q : (20:ℝ)*unit < b.lo) hx.1) un.le

theorem Band.lt20 {b : Band} {x : ℝ} (q : b.hi < 20*unit) (hx : b.In x) : x < 20 :=
  lt_of_mul_lt_mul_right (lt_of_le_of_lt hx.2 (by exact_mod_cast q : (b.hi:ℝ) < 20*unit)) un.le

private theorem lo {b : Band} {x : ℝ} (a d : ℤ) (hd : 0 < d)
    (q : a*unit ≤ d*b.lo) (hx : b.In x) : (a:ℝ) / d ≤ x := by
  have h : (a:ℝ)*unit ≤ (d:ℝ)*b.lo := by exact_mod_cast q
  have h' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ h']
  apply le_of_mul_le_mul_right _ un
  exact (h.trans (mul_le_mul_of_nonneg_left hx.1 h'.le)).trans_eq (by ring)

private theorem hi {b : Band} {x : ℝ} (a d : ℤ) (hd : 0 < d)
    (q : d*b.hi ≤ a*unit) (hx : b.In x) : x ≤ (a:ℝ) / d := by
  have h : (d:ℝ)*b.hi ≤ (a:ℝ)*unit := by exact_mod_cast q
  have h' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ h']
  apply le_of_mul_le_mul_right _ un
  rw [mul_comm x, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx.2 h'.le).trans h

private theorem nn {b : Band} {x : ℝ} (q : 0 ≤ b.lo) (hx : b.In x) : 0 ≤ x :=
  le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans (by exact_mod_cast q) hx.1) un

private theorem range19 {b : Band} {x : ℝ} (h : b.In x)
    (l : 19*unit ≤ b.lo) (u : b.hi ≤ 21*unit) : 19 ≤ x ∧ x ≤ 21 := by
  exact ⟨le_of_mul_le_mul_right (le_trans (by exact_mod_cast l) h.1) un,
    le_of_mul_le_mul_right (le_trans h.2 (by exact_mod_cast u)) un⟩

theorem up_speed {J : ℝ} {x : Phase} {b : Box} (j : 6 ≤ J) (h : b.In x) (ok : b.up) :
    14 < (rhs J x).1 := by
  obtain ⟨u,m,n,t⟩ := h
  obtain ⟨ul,uh,ml,nl,nh,tl⟩ := ok
  obtain ⟨a,c⟩ := range19 u ul uh
  have l : 1 / 4 ≤ x.2 0 := by simpa using lo 1 4 (by decide) (by simpa using ml) m
  have r : x.2 1 ≤ 9 / 20 := by simpa using hi 9 20 (by decide) nh n
  have s : 17 / 50 ≤ x.2 2 := by simpa using lo 17 50 (by decide) tl t
  have m3 := pow_le_pow_left₀ (by norm_num) l 3
  have n4 := pow_le_pow_left₀ (nn nl n) r 4
  have mh := mul_le_mul m3 s (by norm_num) (le_trans (by norm_num) m3)
  have gl := mul_le_mul mh (show 94 ≤ 115 - x.1 by linarith) (by norm_num)
    (le_trans (by norm_num) mh)
  have gu := mul_le_mul n4 (show x.1+12 ≤ 33 by linarith) (by linarith) (by norm_num)
  change 14 < J - 120 * x.2 0^3 * x.2 2 * (x.1 - 115) - 36 * x.2 1^4 * (x.1+12) -
    (3/10)*(x.1 - 10613/1000)
  linarith only [gl,gu,c,j]

theorem down_speed {J : ℝ} {x : Phase} {b : Box} (j : J ≤ 7) (h : b.In x) (ok : b.down) :
    (rhs J x).1 < -3 := by
  obtain ⟨u,m,n,t⟩ := h
  obtain ⟨ul,uh,ml,mh,nl,tl,th⟩ := ok
  obtain ⟨a,c⟩ := range19 u ul uh
  have l : x.2 0 ≤ 37 / 50 := by simpa using hi 37 50 (by decide) mh m
  have r : 37 / 50 ≤ x.2 1 := by simpa using lo 37 50 (by decide) nl n
  have s : x.2 2 ≤ 7 / 100 := by simpa using hi 7 100 (by decide) th t
  have m3 := pow_le_pow_left₀ (nn ml m) l 3
  have n4 := pow_le_pow_left₀ (by norm_num) r 4
  have mt := mul_le_mul m3 s (nn tl t) (by norm_num)
  have gl := mul_le_mul mt (show 115 - x.1 ≤ 96 by linarith) (by linarith) (by norm_num)
  have gu := mul_le_mul n4 (show 31 ≤ x.1+12 by linarith) (by norm_num)
    (le_trans (by norm_num) n4)
  change J - 120 * x.2 0^3 * x.2 2 * (x.1 - 115) - 36 * x.2 1^4 * (x.1+12) -
    (3/10)*(x.1 - 10613/1000) < -3
  linarith only [gl,gu,a,j]

theorem clear {J : ℝ} {γ : ℝ → Phase} {b : Box} {first : Prop}
    (hj : J ∈ Icc (6:ℝ) 7) (cert : b.ordinary first)
    (tube : ∀ s ∈ Icc (0:ℝ) b.time, b.In (γ s)) (start : first → (γ 0).1 = 20) :
    Step.Clear J b.time γ := by
  rcases cert.2 with above|below|down|⟨fst,up⟩
  · exact Or.inl fun s hs => Band.gt20 above (tube s hs).1
  · exact Or.inr (Or.inl fun s hs => Band.lt20 below (tube s hs).1)
  · exact Or.inr (Or.inr (Or.inl fun s hs =>
      (down_speed hj.2 (tube s hs) down).trans (by norm_num)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨fun s hs => lt_trans (by norm_num) (up_speed hj.1 (tube s hs) up), (start fst).ge⟩)))

end HHMesh
