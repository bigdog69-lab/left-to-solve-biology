import ThreeTest
import Mathlib.Data.List.Permutation

/-!
# An executable decision procedure for positive oscillation at some rates

Input is a list of pairs (source, product). The test visits at most
twelve orderings and uses only exact integer arithmetic.
-/
namespace Chemical.Three

abbrev Channel := Source × (ℕ × ℕ)

@[instance_reducible] private def same : DecidableEq Source := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

attribute [local instance] same

def accept (a b w : Channel) : Bool :=
  let u : ℤ := (a.2.1:ℤ)-2
  let v : ℤ := a.2.2
  let j : ℤ := (b.2.2:ℤ)-1
  let m : ℤ := w.2.1
  let t : ℤ := (w.2.2:ℤ)-(counts w.1).2
  decide (a.1 = .xx ∧ b.1 = .xy ∧ (w.1 = .y ∨ w.1 = .empty) ∧ b.2.1 = 0 ∧
    0 < u ∧ 0 < v ∧ 0 < v+u*j ∧ m*j+t < 0 ∧ m*(v+u*j) < -u*(m*j+t))

def triple : List Channel → Bool
  | [a,b,w] => accept a b w
  | _ => false

def exchange (q : Channel) : Channel := (turn q.1,q.2.swap)

/-- For inputs of length at most three, return true exactly when some
positive rates give a positive isolated cycle. Other lengths give false. -/
def canOscillate (l : List Channel) : Bool :=
  if l.length = 3 then
    [false,true].any fun b => (if b then l.map exchange else l).permutations'.any triple
  else false

private theorem triple_iff (l : List Channel) :
    triple l = true ↔ ∃ (s : Source) (A B U : ℕ × ℕ), (s = .y ∨ s = .empty) ∧
      l = [(.xx,A),(.xy,B),(s,U)] ∧ B.1 = 0 ∧
      Signs (A.1-2:ℝ) A.2 (B.2-1:ℝ) U.1 ((U.2:ℝ)-(counts s).2) := by
  constructor
  · intro h
    match l with
    | [a,b,w] =>
      simp only [triple,accept,decide_eq_true_eq] at h
      obtain ⟨ha,hb,hw,hb',hs⟩ := h
      refine ⟨w.1,a.2,b.2,w.2,hw,?_,hb',?_⟩
      · rw [←ha,←hb]
      · unfold Signs
        exact_mod_cast hs
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [triple] at h
  · rintro ⟨s,A,B,U,hs,rfl,hB,h⟩
    simp only [triple,accept,decide_eq_true_eq]
    refine ⟨trivial,trivial,hs,hB,?_⟩
    unfold Signs at h
    exact_mod_cast h

private theorem skeleton_exchange (rs : List Reaction) (b : Bool) :
    (if b then (skeleton rs).map exchange else skeleton rs) = skeleton (ordered b rs) := by
  cases b
  · rfl
  · simp [skeleton,ordered,List.map_map,Function.comp_def,flip,exchange]

theorem canOscillate_iff_pass (rs : List Reaction) : canOscillate (skeleton rs) = true ↔ Pass rs := by
  unfold canOscillate
  have hlen (b : Bool) : (skeleton (ordered b rs)).length = (skeleton rs).length := by
    cases b <;> simp [skeleton,ordered]
  have hh (p : Prop) [Decidable p] (q : Bool) : (if p then q else false) = true ↔ p ∧ q = true := by
    by_cases h : p <;> simp [h]
  rw [hh]
  simp only [List.any_eq_true,skeleton_exchange,List.mem_permutations',triple_iff]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨b,_,l,hp,s,A,B,U,hs,rfl,hb,h⟩ := h
    exact ⟨b,s,A,B,U,hs,hp.symm,hb,h⟩
  · rintro ⟨b,s,A,B,U,hs,hp,hb,h⟩
    have ht : (skeleton rs).length = 3 := (hlen b).symm.trans hp.length_eq
    refine ⟨ht,b,?_,_,hp.symm,s,A,B,U,hs,rfl,hb,h⟩
    cases b <;> simp

/-- Correctness against the existence of a genuine positive limit cycle
after retuning the rates of the supplied directed channels. -/
theorem canOscillate_iff (rs : List Reaction) (h : rs.length ≤ 3) :
    canOscillate (skeleton rs) = true ↔ Oscillates rs :=
  (canOscillate_iff_pass rs).trans (oscillates_iff_pass rs h).symm

example : canOscillate [(.xx,(3,1)),(.xy,(0,1)),(.y,(0,0))] = true := by decide
example : canOscillate [(.xx,(3,2)),(.xy,(0,0)),(.y,(1,1))] = false := by decide

#print axioms Chemical.Three.canOscillate_iff
end Chemical.Three
