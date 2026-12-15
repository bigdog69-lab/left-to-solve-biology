import HHEventJets
import HHDyadic
import HHCenter

/-!
# Certified arithmetic for the final projection

The four coordinates of one column are represented by closed dyadic
balls. Three products are accumulated at twice the working precision
before rounding, to match the validated calculation.
-/
noncomputable section
namespace HHArrival
open HHQ HHJet HHShooting

abbrev Panel := ℕ → B

def Includes (p : ℕ) (b : Panel) (x : Phase) : Prop :=
  ∀ i < 4, (b i).In p (row i x)

def shiftB (p : ℕ) (f x : Panel) : B :=
  (x 0).mul ((f 0).invPos p).neg p

def projectB (p : ℕ) (f x : Panel) : Panel :=
  fun i => (x i).add ((f i).mul (shiftB p f x) p)

def dot3 (p : ℕ) (a b c d e g : B) : B :=
  (((a.raw b).add (c.raw d)).add (e.raw g)).rnd p

def wB (p : ℕ) (f a b c da db acc : Panel) : Panel :=
  fun i =>
    let s := shiftB p f a
    let t := shiftB p f b
    (c i).add (dot3 p (db i) s (da i) t ((acc i).mul t p) s)

def mixedB (p : ℕ) (f a b c da db acc : Panel) : Panel :=
  projectB p f (wB p f a b c da db acc)

variable {p : ℕ} {f a b c da db acc : Panel}

theorem dot3_in {i j k l m n : B} {x y z u v w : ℝ}
    (hx : i.In p x) (hy : j.In p y) (hz : k.In p z)
    (hu : l.In p u) (hv : m.In p v) (hw : n.In p w) :
    (dot3 p i j k l m n).In p (x*y + z*u + v*w) :=
  (((hx.raw hy).add (hz.raw hu)).add (hv.raw hw)).rnd

theorem shift_in {F X : Phase} (hf : Includes p f F) (h : 0 < (f 0).lo)
    (ha : Includes p a X) : (shiftB p f a).In p (Event.timeShift F X) := by
  have k : (shiftB p f a).In p (X.1 * -(F.1)⁻¹) :=
    (ha 0 (by decide)).mul (((hf 0 (by decide)).invPos h).neg)
  simpa [Event.timeShift,div_eq_mul_inv] using k

theorem project_in {F X : Phase} (hf : Includes p f F) (h : 0 < (f 0).lo)
    (ha : Includes p a X) :
    Includes p (projectB p f a) (Event.project F X) := by
  intro i hi
  rw [Event.project,map_add,map_smul,smul_eq_mul,mul_comm]
  exact (ha i hi).add ((hf i hi).mul (shift_in hf h ha))

theorem mixed_in {q A B C : StartData}
    (hf : Includes p f (augmented q).2) (h : 0 < (f 0).lo)
    (ha : Includes p a A.2) (hb : Includes p b B.2) (hc : Includes p c C.2)
    (hu : Includes p da (fderiv ℝ augmented q A).2)
    (hv : Includes p db (fderiv ℝ augmented q B).2)
    (hw : Includes p acc (fderiv ℝ augmented q (augmented q)).2) :
    Includes p (mixedB p f a b c da db acc) (Event.mixed q A B C) := by
  have hs := shift_in hf h ha
  have ht := shift_in hf h hb
  apply project_in hf h
  intro i hi
  have e := (hc i hi).add (dot3_in (hv i hi) hs (hu i hi) ht ((hw i hi).mul ht) hs)
  simp only [map_add,map_smul,smul_eq_mul]
  convert e using 1
  all_goals first | rfl | ring

def contained (a : B) (b : HHJet.Ball) : Bool :=
  let m := (b.1 : ℤ) - b.2.1
  let r := (b.2.2 : ℤ)
  decide (m - r ≤ a.lo ∧ a.hi ≤ m + r)

theorem contained_sound {a : B} {b : HHJet.Ball} {x : ℝ}
    (h : a.Near x) (test : contained a b = true) : HHJet.encl x b := by
  obtain ⟨hl,hu⟩ := B.near_iff.mp h
  simp only [contained, decide_eq_true_eq] at test
  have s := (Int.cast_le (R:=ℝ)).mpr test.1
  have t := (Int.cast_le (R:=ℝ)).mpr test.2
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at s t
  rw [encl,abs_le]
  constructor <;> linarith

theorem holds_sound {a : B} {b : HHJet.Ball} {x : ℝ}
    (h : a.In 128 x) (test : contained a b = true) : HHJet.holds x b := by
  apply contained_sound _ test
  simpa only [B.In,HHJet.O,Nat.cast_pow,Nat.cast_ofNat] using h

#print axioms mixed_in
end HHArrival
