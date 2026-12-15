import HHFoldFlights
import HHCombined
import HHStart

/-!
# Physical fold implication for the Hodgkin–Huxley equations

The theorem below has a single remaining mathematical input, the validated
shooting data. Expanding CertifiedBounds and ArcPhysical displays each
obligation. The bounds concern the full three-gate return map at u = 20 mV,
with current in μA/cm². The 383-dimensional trial point, radius, row
budgets and jet bounds are constants of this development. No assumption
of a periodic solution, existence of a bifurcation or branch count is used.

Stability here means linear orbital stability via the moduli of the three
section multipliers. Only the local first-return problem is classified.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

/-- Exact vector field used in the positive entropy formalization, transcribed
in its original nested-product order for comparison. -/
def original1952 (J : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let u := z.1
  let m := z.2.1
  let n := z.2.2.1
  let h := z.2.2.2
  (J + 120*m^3*h*(115-u) - 36*n^4*(u+12) + (3/10)*(10613/1000-u),
   psi ((25-u)/10)*(1-m) - 4*Real.exp (-u/18)*m,
   psi ((10-u)/10)/10*(1-n) - Real.exp (-u/80)*n/8,
   (7/100)*Real.exp (-u/20)*(1-h) - h/(1+Real.exp ((30-u)/10)))

def pack (z : Phase) : ℝ × ℝ × ℝ × ℝ := (z.1, z.2 0, z.2 1, z.2 2)

theorem same_equations (J : ℝ) (z : Phase) :
    pack (rhs J z) = original1952 J (pack z) := by
  simp [pack, rhs, original1952, vec]
  all_goals (repeat' apply And.intro)
  all_goals ring

def PhysicalBranches (P : Point → Gates) (x : Point) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ ε > (0:ℝ),
    (∀ z ∈ U, P z = z.1 → x.2 ≤ z.2 ∧ (z.2 = x.2 → z = x)) ∧
    ∀ J ∈ Ioo x.2 (x.2 + ε), ∃ s ∈ U, ∃ u ∈ U,
      s.2 = J ∧ u.2 = J ∧ s.1 2 < x.1 2 ∧ x.1 2 < u.1 2 ∧
      IsSaddle P s ∧ IsStable P u ∧
      (∀ z ∈ U, (P z = z.1 ∧ z.2 = J) ↔ z = s ∨ z = u) ∧
      ∃ γ T η S, Firing s γ T ∧ Firing u η S ∧ ∀ d, ¬ ∀ t, γ (t+d) = η t

theorem branches {P : Point → Gates} {x : Point} {v : Gates}
    (r : Result P x v (ReturnSegment P)) : PhysicalBranches P x := by
  obtain ⟨U,hU,ε,hε,_,minim,pair⟩ := r.count
  refine ⟨U,hU,ε,hε,?_,?_⟩
  · intro z hz heq
    exact minim z hz (sub_eq_zero.mpr heq)
  · intro J hJ
    obtain ⟨s,hs,u,hu,sideS,sideU,ne,⟨retS,sad⟩,⟨retU,stab⟩,exactly⟩ := pair J hJ
    have eq (z) (hz : z ∈ U) : (P z = z.1 ∧ z.2 = J) ↔ z = s ∨ z = u := by
      rw [← exactly z hz]
      change (_ ↔ P z - z.1 = 0 ∧ z.2 = J)
      rw [sub_eq_zero]
    obtain ⟨fs,js⟩ := (eq s hs).mpr (Or.inl rfl)
    obtain ⟨fu,ju⟩ := (eq u hu).mpr (Or.inr rfl)
    obtain ⟨γ,T,fireS⟩ := fire retS fs
    obtain ⟨η,S,fireU⟩ := fire retU fu
    exact ⟨s,hs,u,hu,js,ju,sub_neg.mp sideS,sub_pos.mp sideU,sad,stab,eq,
      γ,T,η,S,fireS,fireU,distinct fireS fireU (js.trans ju.symm) ne⟩

/-- The physical conclusion is independent of all auxiliary shooting variables. -/
def PhysicalFold : Prop :=
  ∃ x : Point, (6 < x.2 ∧ x.2 < 13/2) ∧ (HHBound.Jlo < x.2 ∧ x.2 < HHBound.Jhi) ∧
  ∃ P : Point → Gates, ContDiffAt ℝ 2 P x ∧
    (∀ᶠ p in 𝓝 x, ReturnSegment P p) ∧
    (∃ v : Gates, Result P x v (ReturnSegment P)) ∧
    (∃ γ T, Firing x γ T) ∧ PhysicalBranches P x

open HHShooting (Arcs returnMap trial start tangent CertifiedBounds)

/-- A precise account of the remaining numerical validation obligation. -/
def Validation : Prop :=
  ∃ A : Arcs, ∃ R : HHBound.Linear, CertifiedBounds A trial R (ArcPhysical A)

/-- Complete implication from the arc and derivative enclosures. -/
theorem physical_fold (validated : Validation) : PhysicalFold := by
  obtain ⟨A,R,H⟩ := validated
  have domain (z) (hz : z ∈ Metric.closedBall trial HHBound.radius) :
      ∀ᶠ p in 𝓝 (start z), ReturnSegment (returnMap A) p := by
    filter_upwards [H.domain z hz,HHShooting.rising_start hz] with p h k
    exact first_return h k
  have H' : CertifiedBounds A trial R (ReturnSegment (returnMap A)) :=
    ⟨H.center,H.diff,H.centerError,H.matrixError,H.arcDiff,H.smooth,H.spectrum,domain⟩
  obtain ⟨z,hz,_,⟨lo,l,u,hi⟩,r⟩ :=
    HHShooting.fold A trial R (ReturnSegment (returnMap A)) H'
  exact ⟨start z,⟨lo.trans l,u.trans hi⟩,⟨l,u⟩,returnMap A,H.smooth z hz,
    domain z hz,⟨tangent z,r⟩,fire (domain z hz).self_of_nhds r.fixed,branches r⟩

#print axioms HHFold.physical_fold
end HHFold
