import HHEncloseScaleDefs
import HHEncodeOps
import HHDyadicMixed

/-! A packed gate update compares each predicted coefficient at index k
to the recorded coefficient at k+1, checking every lane in parallel. -/

namespace HHQ.Pack
set_option exponentiation.threshold 512

def stepOut (x : Pack) : Pack := ⟨x.pos/base, x.neg/base, x.rad/base⟩

def difference (a b : Pack) : Pack :=
  ⟨a.pos+b.neg, a.neg+b.pos, a.rad+b.rad⟩

def gateLane (N hn den : ℕ) (v a b : Pack) : Bool :=
  scaleCheck N hn den (difference a b) v.stepOut

def Vec4.gate (N p hn den : ℕ) (v a b : Vec4) : Bool :=
  let q := Vec4.mul N p b v
  a.ok && q.ok &&
    gateLane N hn den v.val.1.1 a.val.1.1 q.val.1.1 &&
    gateLane N hn den v.val.1.2 a.val.1.2 q.val.1.2 &&
    gateLane N hn den v.val.2.1 a.val.2.1 q.val.2.1 &&
    gateLane N hn den v.val.2.2 a.val.2.2 q.val.2.2

variable {n k : ℕ} {f g : ℕ → B} {x y : Pack}

theorem stepOut_is (h : x.Is f (n+1)) : x.stepOut.Is (fun i => f (i+1)) n := by
  intro i hi
  simpa only [stepOut,←digit_succ] using h (i+1) (by omega)

theorem Is.toLight (h : x.Is f n) : Light x n := by
  have t : bound < 2^300 := by unfold bound; decide +kernel
  intro i hi
  obtain ⟨a,b,c⟩ := (h i hi).2.2.2
  exact ⟨a.trans_lt t,b.trans_lt t,c.trans_lt t⟩

private theorem plus_lane {x y : ℕ} (hx : ∀ i < n, digit x i ≤ bound)
    (hy : ∀ i < n, digit y i ≤ bound) (hk : k < n) :
    digit (x+y) k = digit x k + digit y k ∧ digit (x+y) k < 2^300 := by
  have t (i : ℕ) (hi : i < n) : digit x i + digit y i < 2^300 :=
    (Nat.add_le_add (hx _ hi) (hy _ hi)).trans_lt (by decide +kernel)
  rw [digit_add (fun i hi => (t i (hi.trans_lt hk)).trans (by decide +kernel : 2^300 < base))]
  exact ⟨rfl,t k hk⟩

theorem difference_ok (hx : x.Is f n) (hy : y.Is g n) :
    Light (difference x y) n ∧ ∀ k < n, (difference x y).atB k = (f k).sub (g k) := by
  have pos (i : ℕ) (hi : i < n) := plus_lane
    (fun j hj => (hx j hj).2.2.2.1) (fun j hj => (hy j hj).2.2.2.2.1) hi
  have neg (i : ℕ) (hi : i < n) := plus_lane
    (fun j hj => (hx j hj).2.2.2.2.1) (fun j hj => (hy j hj).2.2.2.1) hi
  have rad (i : ℕ) (hi : i < n) := plus_lane
    (fun j hj => (hx j hj).2.2.2.2.2) (fun j hj => (hy j hj).2.2.2.2.2) hi
  refine ⟨fun i hi => ⟨(pos i hi).2,(neg i hi).2,(rad i hi).2⟩,?_⟩
  intro i hi
  rw [←is_atB hx hi,←is_atB hy hi]
  simp only [difference,atB,B.sub,(pos i hi).1,(neg i hi).1,(rad i hi).1,Int.natCast_add]
  congr 1
  ring

theorem Vec4.restrict {v : Vec4} {V : ℕ → D} (hv : v.Is V (n+1)) : v.Is V n := by
  intro h
  obtain ⟨a,b,c,d⟩ := hv h
  exact ⟨fun i hi => a i (by omega), fun i hi => b i (by omega),
    fun i hi => c i (by omega), fun i hi => d i (by omega)⟩

#print axioms difference_ok
end HHQ.Pack
