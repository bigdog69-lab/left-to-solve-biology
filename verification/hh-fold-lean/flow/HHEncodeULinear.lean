import HHEncloseScaleDefs
import HHDyadicMixed

/-!
# Combining the voltage contributions without per-coefficient extraction

A lane is allowed to store both a positive and a negative contribution
until it is normalized. The source contributes only to the first lane.
-/
namespace HHQ.Pack

set_option exponentiation.threshold 512

def linear (x y z c : ℕ) := 1200*x + 360*y + 3*z + c

def voltage (a b u : Pack) (r : B) : Pack :=
  ⟨linear a.neg b.neg u.neg r.c.toNat,linear a.pos b.pos u.pos (-r.c).toNat,
    linear a.rad b.rad u.rad r.r.toNat⟩

def rhsU (a b u r : B) (k : ℕ) :=
  let c := ((HHTrial.times a (-1200)).add (HHTrial.times b (-360))).add (HHTrial.times u (-3))
  if k = 0 then c.add r else c

private theorem scalar_digit {c : ℕ} (hc : c ≤ bound) (k : ℕ) :
    digit c k = if k = 0 then c else 0 := by
  have h := hc.trans_lt (show bound < base by decide)
  cases k with
  | zero => simp [digit_zero,Nat.mod_eq_of_lt h]
  | succ k => rw [digit_succ,Nat.div_eq_of_lt h]; simp [digit]

private theorem linear_digit {x y z c n k : ℕ}
    (hx : ∀ i < n, digit x i ≤ bound) (hy : ∀ i < n, digit y i ≤ bound)
    (hz : ∀ i < n, digit z i ≤ bound) (hc : c ≤ bound) (hk : k < n) :
    digit (linear x y z c) k =
      linear (digit x k) (digit y k) (digit z k) (if k=0 then c else 0) ∧
    digit (linear x y z c) k < 2^300 := by
  let d := linear (digit x k) (digit y k) (digit z k) (digit c k)
  have r : Rep (linear x y z c)
      (fun j => linear (digit x j) (digit y j) (digit z j) (digit c j)) n :=
    ((((rep_digit x n).scale 1200).add ((rep_digit y n).scale 360)).add
      ((rep_digit z n).scale 3)).add (rep_digit c n)
  have h (i : ℕ) (hi : i < n) :
      linear (digit x i) (digit y i) (digit z i) (digit c i) < 2^300 := by
    have a := hx i hi
    have b := hy i hi
    have g := hz i hi
    have e : digit c i ≤ bound := by rw [scalar_digit hc]; split <;> omega
    unfold linear
    have : 1564 * bound < 2^300 := by decide
    omega
  rw [r.get hk (fun i hi => (h i (hi.trans_lt hk)).trans (by decide : 2^300 < base))]
  exact ⟨by rw [scalar_digit hc], h k hk⟩

theorem voltage_spec {n : ℕ} {a b u : Pack} {A B U : ℕ → HHQ.B} {r : HHQ.B}
    (ha : a.Is A n) (hb : b.Is B n) (hu : u.Is U n) (hr : fits r = true) :
    Light (voltage a b u r) n ∧
    ∀ k < n, (voltage a b u r).atB k = rhsU (A k) (B k) (U k) r k := by
  rw [fits,decide_eq_true_eq] at hr
  have pos {k : ℕ} (hk : k < n) := linear_digit
    (fun i hi => (ha i hi).2.2.2.2.1) (fun i hi => (hb i hi).2.2.2.2.1)
    (fun i hi => (hu i hi).2.2.2.2.1) hr.1 hk
  have neg {k : ℕ} (hk : k < n) := linear_digit
    (fun i hi => (ha i hi).2.2.2.1) (fun i hi => (hb i hi).2.2.2.1)
    (fun i hi => (hu i hi).2.2.2.1) hr.2.1 hk
  have rad {k : ℕ} (hk : k < n) := linear_digit
    (fun i hi => (ha i hi).2.2.2.2.2) (fun i hi => (hb i hi).2.2.2.2.2)
    (fun i hi => (hu i hi).2.2.2.2.2) hr.2.2.2 hk
  refine ⟨fun _ hk => ⟨(pos hk).2,(neg hk).2,(rad hk).2⟩,?_⟩
  intro k hk
  rw [← is_atB ha hk,← is_atB hb hk,← is_atB hu hk]
  have e : (r.c.toNat:ℤ) - (-r.c).toNat = r.c := by omega
  have ab (m : ℤ) (h : m ≥ 0) : |-m| = m := by rw [abs_neg,abs_of_nonneg h]
  simp only [atB,voltage,(pos hk).1,(neg hk).1,(rad hk).1]
  simp only [linear,rhsU,HHTrial.times,
    HHQ.B.add,ab 1200 (by decide),ab 360 (by decide),ab 3 (by decide)]
  split <;> simp only [HHQ.B.mk.injEq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
    Int.toNat_of_nonneg hr.2.2.1] <;> constructor <;> omega

#print axioms voltage_spec
end HHQ.Pack
