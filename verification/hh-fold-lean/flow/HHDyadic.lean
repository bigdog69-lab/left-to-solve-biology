import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer balls for validated time integration

A ball at precision p represents a centre and a radius, both in units of
2^(-p). Every enclosure statement is about real numbers. The integer
operations use Euclidean division, including on negative centres. Products
and scalar products are formed at double scale before rounding.
-/
namespace HHQ

structure B where
  c : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def rat (p : ℕ) (n d : ℤ) : B :=
  let t := n * 2^p
  ⟨t / d, if t % d = 0 then 0 else 1⟩

namespace B

def zero : B := ⟨0,0⟩
def lo (a : B) := a.c - a.r
def hi (a : B) := a.c + a.r
def mag (a : B) := |a.c| + a.r
def lohi (l u : ℤ) : B := ⟨(l+u)/2, u-(l+u)/2⟩
def add (a b : B) : B := ⟨a.c + b.c, a.r + b.r⟩
def neg (a : B) : B := ⟨-a.c,a.r⟩
def sub (a b : B) : B := ⟨a.c-b.c,a.r+b.r⟩
def raw (a b : B) : B := ⟨a.c*b.c, |a.c| * b.r + a.r*b.mag⟩
def reduce (a : B) (d off : ℤ) : B :=
  if a.c == 0 && a.r == 0 then zero else ⟨(a.c+off)/d, a.r/d+2⟩
def rnd (a : B) (p : ℕ) := a.reduce (2^p) (2^p / 2)
def mul (a b : B) (p : ℕ) := (a.raw b).rnd p
def scale (a : B) (n d : ℤ) := (B.mk (a.c*n) (a.r*|n|)).reduce d 0
def invPos (a : B) (p : ℕ) : B :=
  let num : ℤ := 2^(2*p)
  lohi (num / a.hi) (-((-num) / a.lo))
def inv (a : B) (p : ℕ) : B :=
  if a.hi < 0 then (a.neg.invPos p).neg else a.invPos p

def Near (a : B) (u : ℝ) : Prop := |u - a.c| ≤ (a.r : ℝ)
def In (a : B) (p : ℕ) (x : ℝ) : Prop := a.Near (x * 2^p)

variable {a b : B} {p : ℕ} {x y : ℝ}

theorem near_iff : a.Near x ↔ (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ) := by
  simp only [Near,abs_le,lo,hi,Int.cast_sub,Int.cast_add]
  constructor <;> intro h <;> constructor <;> linarith

theorem in_iff : a.In p x ↔ (a.lo:ℝ) ≤ x * 2^p ∧ x * 2^p ≤ (a.hi:ℝ) :=
  near_iff

theorem Near.radius (h : a.Near x) : (0 : ℝ) ≤ a.r :=
  (abs_nonneg _).trans h

theorem Near.mag (h : a.Near x) : |x| ≤ (a.mag:ℝ) := by
  simp only [B.mag, Int.cast_add, Int.cast_abs]
  rw [add_comm]
  simpa using (abs_add_le (x - a.c) (a.c:ℝ)).trans (add_le_add_left h |(a.c:ℝ)|)

theorem Near.add (h : a.Near x) (k : b.Near y) : (a.add b).Near (x+y) := by
  simp only [Near,B.add,Int.cast_add]
  rw [show x + y - (↑a.c + ↑b.c) = (x-↑a.c)+(y-↑b.c) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Near.neg (h : a.Near x) : a.neg.Near (-x) := by
  simp only [Near,B.neg,Int.cast_neg,neg_sub_neg,abs_sub_comm (a.c:ℝ) x]
  exact h

theorem Near.raw (h : a.Near x) (k : b.Near y) : (a.raw b).Near (x*y) := by
  simp only [Near,B.raw,Int.cast_mul,Int.cast_add,Int.cast_abs]
  rw [show x*y - ↑a.c * ↑b.c = ↑a.c*(y-↑b.c) + (x-↑a.c)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left k (abs_nonneg _))
    (mul_le_mul h k.mag (abs_nonneg _) h.radius)

theorem floor_down (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) * d ≤ n := by exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem floor_up (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n:ℝ) < (((n / d : ℤ) : ℝ) + 1) * d := by
  exact_mod_cast Int.lt_ediv_add_one_mul_self n hd

theorem Near.reduce (h : a.Near x) {d o : ℤ} (hd : 0 < d) (ho : 0 ≤ o) (hod : o ≤ d) :
    (a.reduce d o).Near (x/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold B.reduce
  split
  · rename_i eq
    simp at eq
    have : x = 0 := by simpa [Near,eq] using h
    simp [this, Near, zero]
  · have h₁ := floor_down (a.c+o) hd
    have h₂ := floor_up (a.c+o) hd
    have h₃ := floor_up a.r hd
    have h₄ : (0:ℝ) ≤ o := by exact_mod_cast ho
    have h₅ : (o:ℝ) ≤ d := by exact_mod_cast hod
    rw [Int.cast_add] at h₁ h₂
    rw [near_iff]
    simp only [lo,hi,Int.cast_sub,Int.cast_add,Int.cast_ofNat]
    obtain ⟨l,u⟩ := abs_le.mp h
    rw [le_div_iff₀ hd',div_le_iff₀ hd']
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,l,u]

theorem Near.rnd (h : a.Near x) (p : ℕ) : (a.rnd p).Near (x/2^p) := by
  have pos : (0 : ℤ) < 2^p := by positivity
  simpa only [B.rnd,Int.cast_pow,Int.cast_ofNat] using h.reduce (o:=(2:ℤ)^p/2) pos
    (by omega) (by omega)

theorem In.add (h : a.In p x) (k : b.In p y) : (a.add b).In p (x+y) := by
  rw [In,add_mul]
  exact Near.add h k

theorem In.neg (h : a.In p x) : a.neg.In p (-x) := by
  rw [In,neg_mul]
  exact Near.neg h

theorem In.sub (h : a.In p x) (k : b.In p y) : (a.sub b).In p (x-y) := by
  simpa [B.add,B.neg,B.sub,sub_eq_add_neg] using h.add k.neg

theorem In.raw (h : a.In p x) (k : b.In p y) : (a.raw b).In (2*p) (x*y) := by
  rw [In, two_mul, pow_add, mul_mul_mul_comm]
  exact Near.raw h k

theorem In.rnd (h : a.In (2*p) x) : (a.rnd p).In p x := by
  have k := Near.rnd h p
  rw [two_mul,pow_add,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at k
  exact k

theorem In.mul (h : a.In p x) (k : b.In p y) : (a.mul b p).In p (x*y) :=
  (h.raw k).rnd

theorem In.scale (h : a.In p x) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (a.scale n d).In p (x*n/d) := by
  have k : (B.mk (a.c*n) (a.r*|n|)).Near (x*2^p*n) := by
    simp only [Near, Int.cast_mul, Int.cast_abs]
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [In,div_mul_eq_mul_div,mul_right_comm x]
  exact k.reduce hd le_rfl hd.le

theorem In.zero (p : ℕ) : B.zero.In p 0 := by simp [In, Near, B.zero]

theorem Near.lohi {l u : ℤ} (hl : (l:ℝ) ≤ x) (hu : x ≤ u) :
    (B.lohi l u).Near x := by
  have e : (↑((l+u)/2 : ℤ):ℝ)*2 ≤ (l:ℝ)+u := by
    simpa only [Int.cast_ofNat,Int.cast_add] using floor_down (l+u) (by decide : (0:ℤ)<2)
  rw [near_iff]
  simp only [B.lohi,B.lo,B.hi,Int.cast_sub,Int.cast_add]
  constructor <;> linarith

theorem In.invPos (h : a.In p x) (ha : 0 < a.lo) : (a.invPos p).In p x⁻¹ := by
  obtain ⟨hl,hu⟩ := in_iff.mp h
  have hlo : (0:ℝ) < a.lo := by exact_mod_cast ha
  have hhi : 0 < a.hi := by exact_mod_cast (hlo.trans_le (hl.trans hu))
  have hp : (0:ℝ)<2^p := by positivity
  have hx := pos_of_mul_pos_left (hlo.trans_le hl) hp.le
  have ee : (2:ℝ)^(2*p) = 2^p * 2^p := by rw [two_mul,pow_add]
  apply Near.lohi
  · have ff := floor_down ((2:ℤ)^(2*p)) hhi
    rw [Int.cast_pow,Int.cast_ofNat,ee] at ff
    apply le_of_mul_le_mul_right _ (hlo.trans_le hl)
    rw [show x⁻¹ * 2^p * (x * 2^p) = 2^p * 2^p by rw [mul_mul_mul_comm,inv_mul_cancel₀ hx.ne',one_mul]]
    exact le_trans (mul_le_mul_of_nonneg_left hu (by exact_mod_cast Int.ediv_nonneg (by positivity : (0:ℤ) ≤ 2^(2*p)) hhi.le)) ff
  · have ff := floor_down (-((2:ℤ)^(2*p))) ha
    rw [Int.cast_neg,Int.cast_pow,Int.cast_ofNat,ee] at ff
    rw [Int.cast_neg]
    have fn : (0:ℝ) ≤ -↑((-((2:ℤ)^(2*p))) / a.lo) :=
      le_of_mul_le_mul_right (by rw [zero_mul,neg_mul]; linarith [mul_pos hp hp]) hlo
    apply le_of_mul_le_mul_right _ (hlo.trans_le hl)
    rw [show x⁻¹ * 2^p * (x * 2^p) = 2^p * 2^p by rw [mul_mul_mul_comm,inv_mul_cancel₀ hx.ne',one_mul]]
    exact le_trans (by rw [neg_mul]; linarith) (mul_le_mul_of_nonneg_left hl fn)

theorem In.inv (h : a.In p x) (ha : a.hi < 0 ∨ 0 < a.lo) : (a.inv p).In p x⁻¹ := by
  unfold B.inv
  split
  · rename_i hh
    have hn : 0 < a.neg.lo := by simp only [B.neg,lo]; unfold hi at hh; linarith
    simpa using (h.neg.invPos hn).neg
  · exact h.invPos (ha.resolve_left (by assumption))

end B

theorem rat_in (p : ℕ) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (rat p n d).In p ((n:ℝ) / d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let t : ℤ := n * 2^p
  have he : (n:ℝ) / d * 2^p = (t:ℝ) / d := by
    simp [t,div_mul_eq_mul_div]
  rw [B.In,he]
  change |(t:ℝ)/d - ↑(t/d)| ≤ (↑(if t % d = 0 then 0 else 1 : ℤ) : ℝ)
  split
  · rename_i ht
    have h : (t:ℝ)/d = ↑(t/d) := by
      rw [div_eq_iff hd'.ne',mul_comm]
      exact_mod_cast (Int.mul_ediv_cancel_of_dvd (Int.dvd_of_emod_eq_zero ht)).symm
    simp [h]
  · rw [Int.cast_one,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mpr (B.floor_down t hd)))]
    exact sub_le_iff_le_add'.mpr ((div_le_iff₀ hd').mpr (B.floor_up t hd).le)

#print axioms B.In.mul
#print axioms B.In.inv
#print axioms rat_in
end HHQ
