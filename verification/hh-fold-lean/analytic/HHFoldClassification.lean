import HHFoldPhysical
import HHFoldSmooth

/-!
# Intrinsic count of local Hodgkin–Huxley firing orbits

A section point represents an orbit when it lies on a full solution of the
1952 equations with just one rising section state. We show that this
condition is equivalent to being a fixed point of the verified first-return
map. This step uses the smoothness through both removable singularities.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

def HasFiring (p : Point) : Prop := ∃ γ T, Firing p γ T

theorem intrinsic {P : Point → Gates} {x : Point} (s : ReturnSegment P x) :
    HasFiring x ↔ P x = x.1 := by
  refine ⟨?_,fire s⟩
  rintro ⟨γ,T,f⟩
  obtain ⟨U,pos,g,init,finish,_,crossing,dg,_⟩ := s
  have same : g U = γ U :=
    ode_unique dg (fun t _ => f.ode t) (init.trans f.start.symm)
      (right_mem_Icc.mpr pos.le)
  have back := f.only U (same ▸ crossing)
  rw [← same,finish,f.start] at back
  exact congrArg Prod.snd back

/-- Two solutions through the same section point agree for all t ≥ 0. -/
theorem Firing.forward_unique {x : Point} {γ η : ℝ → Phase} {T S : ℝ}
    (f : Firing x γ T) (g : Firing x η S) {t : ℝ} (ht : 0 ≤ t) :
    γ t = η t :=
  ode_unique (J := x.2) (fun s _ => f.ode s) (fun s _ => g.ode s)
      (f.start.trans g.start.symm) (right_mem_Icc.mpr ht)

/-- Only one phase representative occurs on the section for the orbits
considered here. This definition does not mention the auxiliary return map. -/
def CountAt (x : Point) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ ε > (0 : ℝ),
    (∀ y ∈ U, HasFiring y → x.2 ≤ y.2 ∧ (y.2 = x.2 → y = x)) ∧
    ∀ J ∈ Ioo x.2 (x.2 + ε), ∃ l ∈ U, ∃ u ∈ U, l ≠ u ∧
      (∀ y ∈ U, (HasFiring y ∧ y.2 = J) ↔ y = l ∨ y = u)

theorem intrinsic_count {P : Point → Gates} {x : Point} {v : Gates}
    (near : ∀ᶠ p in 𝓝 x, ReturnSegment P p)
    (r : Result P x v (ReturnSegment P)) : CountAt x := by
  obtain ⟨U,hU,ε,hε,_,minim,pair⟩ := r.count
  let V := U ∩ {p | ReturnSegment P p}
  refine ⟨V,inter_mem hU near,ε,hε,?_,?_⟩
  · intro z hz firing
    exact minim z hz.1 (sub_eq_zero.mpr ((intrinsic hz.2).mp firing))
  · intro J hJ
    obtain ⟨l,hl,u,hu,_,_,ne,sl,su,exactly⟩ := pair J hJ
    refine ⟨l,⟨hl,sl.1⟩,u,⟨hu,su.1⟩,ne,?_⟩
    intro z hz
    rw [intrinsic hz.2,← exactly z hz.1]
    change (_ ↔ P z - z.1 = 0 ∧ z.2 = J)
    rw [sub_eq_zero]

/-- The section map has a unique germ. This rules out a dependence of the
computed derivatives on the arbitrary extension away from the section domain. -/
def UniqueGerm (P : Point → Gates) (x : Point) : Prop :=
  ∀ Q : Point → Gates, (∀ᶠ p in 𝓝 x, ReturnSegment Q p) →
      P =ᶠ[𝓝 x] Q ∧ fderiv ℝ P x = fderiv ℝ Q x ∧
      fderiv ℝ (fderiv ℝ P) x = fderiv ℝ (fderiv ℝ Q) x

theorem unique_germ {P : Point → Gates} {x : Point}
    (near : ∀ᶠ p in 𝓝 x, ReturnSegment P p) : UniqueGerm P x := by
  intro Q nearQ
  have eq : P =ᶠ[𝓝 x] Q := by
    filter_upwards [near,nearQ] with p a b
    exact unique_return a b
  exact ⟨eq,eq.fderiv_eq, (eq.fderiv (𝕜 := ℝ)).fderiv_eq⟩

/-- Local fold of first returns. Counts are for nearby firing orbits
crossing the rising section at a single state. The condition below does
not exclude distant periodic solutions or orbits with several section states. -/
def Target : Prop :=
  ∃ x : Point, (6 < x.2 ∧ x.2 < 13/2) ∧ (HHBound.Jlo < x.2 ∧ x.2 < HHBound.Jhi) ∧
    HasFiring x ∧ CountAt x ∧
    ∃ P : Point → Gates, ContDiffAt ℝ 2 P x ∧
      (∀ᶠ p in 𝓝 x, ReturnSegment P p) ∧ UniqueGerm P x ∧
      (∃ v : Gates, Result P x v (ReturnSegment P)) ∧ PhysicalBranches P x

theorem classify (validation : Validation) : Target := by
  obtain ⟨x,interval,prec,P,s,n,⟨v,r⟩,cycle,pr⟩ := physical_fold validation
  exact ⟨x,interval,prec,cycle,intrinsic_count n r,P,s,n,unique_germ n,⟨v,r⟩,pr⟩

#print axioms HHFold.classify
end HHFold
