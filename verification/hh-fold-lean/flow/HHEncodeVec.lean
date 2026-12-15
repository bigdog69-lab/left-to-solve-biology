import HHEncodeRoundSound
import HHEncloseConv
import HHEncloseWeights

/-! Whole-series multiplication and weighted sums. Intermediate products
are formed at double precision and all lanes are rounded together. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

variable {n p : ℕ} {x y : Pack} {f g : ℕ → B}

def vmul (n p : ℕ) (x y : Pack) := round n p (raw x y)

theorem is_round_of (hp : p ≤ 192)
    (h : ∀ i < n, digit x.pos i < 2^477 ∧ digit x.neg i < 2^477 ∧ digit x.rad i < 2^477)
    (hs : small n (round n p x) = true)
    (he : ∀ i < n, (x.atB i).rnd p = f i) :
    (round n p x).Is f n := by
  intro k hk
  rw [← he k hk]
  exact is_round hp h hs k hk

theorem is_vmul (hp : p ≤ 192) (hn : n ≤ 1024) (hx : x.Is f n) (hy : y.Is g n)
    (hs : small n (vmul n p x y) = true) :
    (vmul n p x y).Is (fun k => B.conv p k f g) n := by
  apply is_round_of hp _ hs
  · exact fun _ hk => conv_eq hx hy hk (hk.trans_le hn)
  intro i hi
  obtain ⟨u,v,w⟩ := raw_small hx hy hi (hi.trans_le hn)
  have b : (2:ℕ)^475 < 2^477 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨u.trans b,v.trans b,w.trans b⟩

def vdot (n p : ℕ) (r : ℕ → B) (q : ℕ → Pack) (m : ℕ) :=
  round n p (weighted r q m)

theorem is_vdot {r : ℕ → B} {q : ℕ → Pack} {z : ℕ → ℕ → B} {m : ℕ}
    (hp : p ≤ 192) (hm : m < 1024)
    (hr : check r m = true) (hq : ∀ i < m, (q i).Is (z i) n)
    (hs : small n (vdot n p r q m) = true) :
    (vdot n p r q m).Is (fun k => B.dot p m r (fun i => z i k)) n := by
  apply is_round_of hp _ hs
  · intro i hi
    rw [weighted_raw hr hq hi hm]
    rfl
  intro i hi
  obtain ⟨u,v,w⟩ := weighted_small hr hq hi hm
  have b : (2:ℕ)^475 < 2^477 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨u.trans b,v.trans b,w.trans b⟩

#print axioms is_vmul
#print axioms is_vdot
end HHQ.Pack
