import S2Model
import Sharp13

/-! The proposed statement follows from the proof over six source types.
The two translations preserve the vector field itself at every point. -/
namespace PlanarOrderTwo
open Chemical
noncomputable section

def encode : ℕ × ℕ → Source
  | (0, 0) => .empty
  | (1, 0) => .x
  | (0, 1) => .y
  | (2, 0) => .xx
  | (1, 1) => .xy
  | _ => .yy

theorem encode_eq (s : ℕ × ℕ) (h : s.1 + s.2 ≤ 2) : counts (encode s) = s := by
  obtain ⟨x,y⟩ := s
  change x + y ≤ 2 at h
  have : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
      (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by omega
  rcases this with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> rfl

def lift (r : Channel) : Reaction := ⟨encode r.substrate, r.product, r.rate, r.positive⟩

def lower (r : Reaction) : Channel :=
  ⟨counts r.src, r.dst, r.rate, by cases r.src <;> decide, r.pos⟩

theorem lift_field (rs : List Channel) : flow (rs.map lift) = field rs := by
  funext z
  induction rs with
  | nil => simp [flow,field]
  | cons a rs ih =>
    simp only [List.map_cons, flow, ih, field, List.sum_cons, term, lift, velocity,
      encode_eq a.substrate a.order]

theorem lower_field (rs : List Reaction) : field (rs.map lower) = flow rs := by
  funext z
  induction rs with
  | nil => simp [flow,field]
  | cons a rs ih =>
    rw [flow, ← ih]
    simp only [field, List.map_cons, List.sum_cons, term, lower, velocity]

theorem of_field {rs : List Channel} {as : List Reaction} (h : flow as = field rs) :
    positiveCycles (flow as) = positiveLimitCycles rs := by rw [h]; rfl

theorem solved : goal := by
  constructor
  · intro rs
    rw [← of_field (lift_field rs)]
    exact upperTwo _
  · obtain ⟨rs,hq,hc⟩ := quadraticChemicalHilbert.2
    refine ⟨rs.map lower, ?_, (of_field (lower_field rs).symm) ▸ hc⟩
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact hq a ha

#print PlanarOrderTwo.goal
#print axioms PlanarOrderTwo.solved
end
end PlanarOrderTwo
