import AssemblyTwelve
import FlightX10
import FlightX11
import FlightX12
import FlightX13
import FlightX14
import FlightX15
import FlightX16
import FlightX17
import FlightX18
import FlightX19

/-!
# Robust positive topological entropy for the Hodgkin–Huxley equations

StatementTwelve imports only Mathlib and defines the ODE and the target
RobustPositiveEntropy. No crossing or dynamical hypothesis remains.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

theorem last_ten : Ten :=
  ⟨S10.crossing,S11.crossing,S12.crossing,S13.crossing,S14.crossing,
    S15.crossing,S16.crossing,S17.crossing,S18.crossing,S19.crossing⟩

theorem all_edges : HH26.Tilted := last_ten.full

theorem twenty_seven :
    (HH11.covered ∪ HH11.pending).card = 27 ∧
    (∀ i j, (i,j) ∈ HH11.covered ∪ HH11.pending ↔ HH.Edge i j) ∧
    ∀ i j, (i,j) ∈ HH11.covered ∪ HH11.pending → TiltedEdge i j :=
  ⟨HH11.count.2.2,HH11.listed,fun i j e => all_edges i j ((HH11.listed i j).mp e)⟩

theorem positive_entropy : RobustPositiveEntropy := HH12.robust all_edges

theorem at_center : PositiveEntropy (78575827403/10^10) := by
  obtain ⟨δ,pos,_,all⟩ := positive_entropy
  exact all (78575827403/10^10) (by simpa using pos.le)

theorem quantitative :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ J, |J-J0| ≤ δ → Quantified J :=
  every_current all_edges

theorem center : Quantified J0 := by
  obtain ⟨δ,pos,_,all⟩ := quantitative
  exact all J0 (by simpa using pos.le)

theorem section_entropy :
    0 < (Real.log HH26.rate : EReal) ∧
    (Real.log HH26.rate : EReal) ≤ coverEntropy (nextAt J0) (coreAt J0) ∧
    coverEntropy (nextAt J0) (coreAt J0) < ⊤ := by
  obtain ⟨pos,lo⟩ := center.1.returns.2.2.2.2.2.2.2
  exact ⟨pos,lo,center.2.1⟩

theorem binary_factor : HH9.BinaryFactor J0 := HH9.Coding.factor center.1.returns

end HH12

#check HH12.last_ten
#print axioms HH12.last_ten
#check HH12.all_edges
#print axioms HH12.all_edges
#check HH12.twenty_seven
#print axioms HH12.twenty_seven
#check HH12.positive_entropy
#print axioms HH12.positive_entropy
#check HH12.at_center
#print axioms HH12.at_center
#check HH12.quantitative
#print axioms HH12.quantitative
#check HH12.center
#print axioms HH12.center
#check HH12.section_entropy
#print axioms HH12.section_entropy
#check HH12.binary_factor
#print axioms HH12.binary_factor
