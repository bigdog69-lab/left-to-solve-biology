import FourCycles.Statement
import FourCycles.PolynomialField
import Mathlib.Tactic.Positivity

/-! Real mass action in two species, with arbitrary products.
The sole external analytic hypothesis in the upper-bound application is
the single-nest conclusion of Goel, Corollary B. -/
namespace Chemical
open QuadraticODE

inductive Source where
  | empty | x | y | xx | xy | yy

def counts : Source → ℕ × ℕ
  | .empty => (0,0)
  | .x => (1,0)
  | .y => (0,1)
  | .xx => (2,0)
  | .xy => (1,1)
  | .yy => (0,2)

structure Reaction where
  src : Source
  dst : ℕ × ℕ
  rate : ℝ
  pos : 0 < rate

noncomputable section

def term (r : Reaction) (z : Point) : Point :=
  let a := counts r.src
  let w := r.rate * z.1^a.1 * z.2^a.2
  (w * ((r.dst.1:ℝ) - a.1), w * ((r.dst.2:ℝ) - a.2))

def flow : List Reaction → Point → Point
  | [], _ => 0
  | r::rs, z => term r z + flow rs z

def inward (v : Point → Point) : Prop :=
  (∀ y : ℝ, 0 ≤ y → 0 ≤ (v (0,y)).1) ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ (v (x,0)).2)

def positiveCycles (v : Point → Point) : Set (Set Point) :=
  {Γ | Γ ∈ cycles v ∧ ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2}

/-- Explicit hypothesis corresponding to Goel, Corollary B. -/
def goelB : Prop :=
  ∀ v, quadratic v → inward v → 3 ≤ (positiveCycles v).encard →
    ∃ a : Point, positiveCycles v ⊆ nest v a

theorem inwardReaction (r : Reaction) : inward (term r) := by
  obtain ⟨s, ⟨i,j⟩, k, hk⟩ := r
  cases s <;> constructor <;> intro z hz <;> simp [term, counts] <;> positivity

theorem faces (rs : List Reaction) : inward (flow rs) := by
  induction rs with
  | nil => simp [inward, flow]
  | cons r rs ih =>
    have h := inwardReaction r
    exact ⟨fun y hy => add_nonneg (h.1 y hy) (ih.1 y hy),
           fun x hx => add_nonneg (h.2 x hx) (ih.2 x hx)⟩

def one (s : Source) (w : ℝ) : FourCycles.Poly :=
  match s with
  | .empty => ⟨0,0,0,0,0,w⟩
  | .x => ⟨0,0,0,w,0,0⟩
  | .y => ⟨0,0,0,0,w,0⟩
  | .xx => ⟨w,0,0,0,0,0⟩
  | .xy => ⟨0,w,0,0,0,0⟩
  | .yy => ⟨0,0,w,0,0,0⟩

def plus (p q : FourCycles.Poly) : FourCycles.Poly :=
  ⟨p.xx+q.xx, p.xy+q.xy, p.yy+q.yy, p.x+q.x, p.y+q.y, p.c+q.c⟩

theorem reprFlow (rs : List Reaction) : ∃ F : FourCycles.Field, F.eval = flow rs := by
  induction rs with
  | nil =>
    refine ⟨⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩, ?_⟩
    funext z
    apply Prod.ext <;> simp [FourCycles.Field.eval, FourCycles.Poly.eval, flow]
  | cons r rs ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨s,⟨i,j⟩,k,hk⟩ := r
    refine ⟨⟨plus (one s (k*(i-(counts s).1:ℝ))) F.X,
             plus (one s (k*(j-(counts s).2:ℝ))) F.Y⟩, ?_⟩
    funext z
    rw [flow, ← hF]
    cases s <;> apply Prod.ext <;>
      simp [FourCycles.Field.eval, FourCycles.Poly.eval, term, counts, plus, one] <;> ring

theorem degree (rs : List Reaction) : quadratic (flow rs) :=
  (FourCycles.Field.representable_iff _).mp (reprFlow rs)

theorem applyBounds (global : Claim) (goel : goelB) (rs : List Reaction) :
    (positiveCycles (flow rs)).encard ≤ 3 := by
  rcases le_total (positiveCycles (flow rs)).encard 3 with h | h
  · exact h
  obtain ⟨a, ha⟩ := goel _ (degree rs) (faces rs) h
  exact (Set.encard_mono ha).trans ((global.1 _ (degree rs)).1 a)

end
end Chemical
