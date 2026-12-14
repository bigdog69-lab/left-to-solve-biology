import Sparse
import Mathlib.Tactic.NormNum

namespace Chemical
open QuadraticODE
noncomputable section

def height : ℝ := 5129 / 13434
def inflow : ℝ := height * (100237415 / 678881579)
def drift : ℝ := -1 / 4748006160350919214080
def branch : ℝ := (inflow/height + 2*inflow + height + 2*drift)/height
def linear : ℝ := 1 - inflow/height - branch*height
def boundedFive := five inflow linear branch height

set_option maxHeartbeats 800000 in
theorem boundedFiveUpper (global : Claim) :
    (positiveCycles boundedFive.eval).encard ≤ 3 := by
  apply fiveUpper global
  all_goals norm_num [coeff0, coeff1, coeff2, coeff3, linear, branch, drift, inflow, height]

/-- The antecedent of Corollary 1.2 suffices for the four-reaction family.
Neither row contains y². The rates are arbitrary. -/
def sparseFour (l r k A B : ℝ) : FourCycles.Field :=
  ⟨⟨A,-k,0,-l,30*r,0⟩, ⟨B,-k,0,0,-r,0⟩⟩

/-- The strict six-reaction family. The X² and XY vectors are parallel. -/
def strictSix (l r k A C w : ℝ) : FourCycles.Field :=
  ⟨⟨A,-k,C/2,-l,r,w⟩, ⟨A,-k,C,l,-r,w⟩⟩

theorem fourH (l r k A B : ℝ) : ¬ (sparseFour l r k A B).positiveDefinite := by
  intro h
  have hp := h (0,1) (by simp)
  simp [sparseFour, FourCycles.Field.H, FourCycles.Field.quad, FourCycles.Field.det,
    FourCycles.Poly.quad, FourCycles.Poly.dx, FourCycles.Poly.dy] at hp

theorem sixH (l r k A C w : ℝ) : ¬ (strictSix l r k A C w).positiveDefinite := by
  intro h
  have hp := h (1,0) (by simp)
  have hz : (strictSix l r k A C w).H (1,0) = 0 := by
    simp [strictSix, FourCycles.Field.H, FourCycles.Field.quad, FourCycles.Field.det,
      FourCycles.Poly.quad, FourCycles.Poly.dx, FourCycles.Poly.dy]
    ring
  exact (lt_irrefl 0) (hz ▸ hp)

end
end Chemical

namespace Chemical
open QuadraticODE
noncomputable section

def beta : ℝ := 989615/109864
def gammaRate : ℝ := 51506975607/1474731938
def eta : ℝ := 10285330117482/39591390973517
def yStar : ℝ := 53693/20292
def otherSlope : ℝ := 2796599905/1653984633

def smallFour : FourCycles.Field :=
  ⟨⟨6*beta,-gammaRate,9*eta,22,0,0⟩, ⟨7*beta,-gammaRate,-2*eta,33,0,0⟩⟩

set_option maxHeartbeats 800000 in
theorem smallFourUpper (global : Claim) :
    (positiveCycles smallFour.eval).encard ≤ 3 := by
  apply oneMark global smallFour (1,yStar)
  rintro ⟨x,y⟩ (hx : 0 < x) hxy
  have P := congrArg Prod.fst hxy
  have Q := congrArg Prod.snd hxy
  simp [smallFour, FourCycles.Field.eval, FourCycles.Poly.eval] at P Q
  have hfactor : (31*eta)*((y-yStar*x)*(y-otherSlope*x)) = 0 := by
    unfold eta yStar otherSlope
    unfold eta beta gammaRate at P Q
    linear_combination 3*P - 2*Q
  have h0 : (31:ℝ)*eta ≠ 0 := by norm_num [eta]
  have h1 : 11*x+beta*x^2-11*eta*y^2=0 := by linear_combination Q - P
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left h0) with h | h
  · have hy := sub_eq_zero.mp h
    rw [hy] at h1
    have hu : x*(11*(1-x)) = 0 := by
      unfold beta eta yStar at h1
      linear_combination h1
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hx.ne')).resolve_left
      (by norm_num)
    have he := (sub_eq_zero.mp hh).symm
    rw [hy, he, mul_one]
  · have hy := sub_eq_zero.mp h
    rw [hy] at h1
    have hp : 0 < beta - 11*eta*otherSlope^2 := by norm_num [beta,eta,otherSlope]
    have he : 11*x+(beta - 11*eta*otherSlope^2)*x^2 = 0 := by linear_combination h1
    exact False.elim ((ne_of_gt (show 0 < 11*x+(beta - 11*eta*otherSlope^2)*x^2 by
      positivity)) he)

end
end Chemical
