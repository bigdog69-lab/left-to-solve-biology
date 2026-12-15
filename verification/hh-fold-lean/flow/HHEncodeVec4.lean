import HHEncodeVec
import HHEncloseRaw4

/-! All four variational columns are multiplied and rounded at once.
The mixed component is rounded only after the four raw contributions
have been added at double precision. -/
namespace HHQ.Pack
open HHAlg

def round4 (n p : ℕ) (x : Four Pack) : Four Pack :=
  ((round n p x.1.1,round n p x.1.2),(round n p x.2.1,round n p x.2.2))

def small4 (n : ℕ) (x : Four Pack) : Bool :=
  small n x.1.1 && small n x.1.2 && small n x.2.1 && small n x.2.2

def vmul4 (n p : ℕ) (x y : Four Pack) := round4 n p (raw4 x y)

theorem is_vmul4 {n p : ℕ} {x y : Four Pack} {f g : ℕ → D}
    (hp : p ≤ 192) (hn : n ≤ 1024) (hx : Is4 x f n) (hy : Is4 y g n)
    (hs : small4 n (vmul4 n p x y) = true) :
    Is4 (vmul4 n p x y) (D.conv p f g) n := by
  have h (k : ℕ) (hk : k < n) := raw4_small hx hy hk (hk.trans_le hn)
  simp only [small4,vmul4,round4,Bool.and_eq_true] at hs
  refine ⟨is_round_of hp (fun i hi => (h i hi).1) hs.1.1.1 ?_,
    is_round_of hp (fun i hi => (h i hi).2.1) hs.1.1.2 ?_,
    is_round_of hp (fun i hi => (h i hi).2.2.1) hs.1.2 ?_,
    is_round_of hp (fun i hi => (h i hi).2.2.2) hs.2 ?_⟩
  all_goals
    intro i hi
    rw [D.conv,← raw4_eq hx hy hi (hi.trans_le hn)]
    rfl

#print axioms is_vmul4
end HHQ.Pack
