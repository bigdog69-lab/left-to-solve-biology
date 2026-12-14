import Positive
import FourCycles.Dilation

/-! Two half-excursions at the zero A of the damping function. -/
namespace Chemical.Positive
open Matching Set FourCycles.Excursion
noncomputable section

def push (f g : ℝ → ℝ) (x : ℝ) := -g x / f x

/-- The heights on the left and right are F(A)-F(x).
Both legs in each flight run from the section to the turn. -/
structure Paired (r A : ℝ) (F f g : ℝ → ℝ) where
  l : ℝ → ℝ
  n : ℝ → ℝ
  i : Flight (fun t => push f g (l t))
  e : Flight (fun t => push f g (n t))
  common : i.Match e
  left : ∀ t ∈ Ioc 0 i.h, r < l t ∧ l t < A ∧ F (l t) = F A - t
  right : ∀ t ∈ Ioc 0 e.h, A < n t ∧ F (n t) = F A - t

structure Comparison (r A scale : ℝ) (F f g q : ℝ → ℝ) : Prop extends Well r scale F f g q where
  root : r < A
  root_lt : A < 1
  damp : f A = 0
  eqG : g 1 = 0
  eqF : F 1 = 0
  compare : ∀ a b : ℝ, r < a → a < 1 → 1 < b → q a = q b →
    deriv q a / g a < deriv q b / g b
  q_inc : ∀ x : ℝ, 1 < x → 0 < deriv q x
  prod_inc : ∀ x : ℝ, 1 < x → 0 < deriv (fun z => q z * F z) x
  far : ∀ m : ℝ, ∃ x : ℝ, 1 < x ∧ F x < m

end
end Chemical.Positive
