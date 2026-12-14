import FourCycles.StarCycles
import FourCycles.Perko
import FourCycles.CycleIsolation
import Network

/-!
# From polynomial annuli to two separated positive limit cycles

A rational affine chart about a positive point transports Gerko's isolated
cycle in a thin annulus into a small positive box. The bound on the x
coordinate extends to every bounded component of the cycle's complement
by the vertical-line argument. Thus boxes separated along x give cycles
with disjoint interiors.
-/
namespace Chemical.Nests
open FourCycles Perko Barriers Set

noncomputable section

def InBox (F : FourCycles.Field) (p : Plane) (r : ℝ) : Prop :=
  ∃ Γ ∈ positiveCycles F.eval, F.eval p = 0 ∧ Surrounds Γ p ∧
    ∀ z ∈ Γ, |z.1 - p.1| < r ∧ |z.2 - p.2| < r

def Apart (f : Plane → Plane) : Prop :=
  ∃ Γ ∈ positiveCycles f, ∃ Δ ∈ positiveCycles f,
    Γ ≠ Δ ∧ Disjoint Γ Δ ∧ Disjoint {z | Surrounds Γ z} {z | Surrounds Δ z} ∧
      ∃ a b, a ≠ b ∧ f a = 0 ∧ f b = 0 ∧ Surrounds Γ a ∧ Surrounds Δ b

theorem inside_box {Γ : Orbit} {p : Plane} {r : ℝ}
    (hb : ∀ z ∈ Γ, |z.1-p.1| < r ∧ |z.2-p.2| < r)
    {z : Plane} (hs : Surrounds Γ z) : |z.1-p.1| < r := by
  by_contra hn
  let S : Set Plane := ({z.1} : Set ℝ) ×ˢ (univ : Set ℝ)
  have hc : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_univ
  have ht : S ⊆ Γᶜ := by
    intro a h ha
    have he : a.1 = z.1 := h.1
    exact hn (he ▸ (hb a ha).1)
  have hm : z ∈ S := ⟨rfl,mem_univ _⟩
  have hS : Bornology.IsBounded S :=
    hs.2.subset (hc.subset_connectedComponentIn hm ht)
  exact not_bddAbove_univ (hS.snd_of_prod (singleton_nonempty _)).bddAbove

theorem apart {F : FourCycles.Field} {p q : Plane} {r : ℝ}
    (hp : InBox F p r) (hq : InBox F q r) (h : p.1+r < q.1-r) :
    Apart F.eval := by
  obtain ⟨Γ,hΓ,he,hs,hb⟩ := hp
  obtain ⟨Δ,hΔ,hf,ht,hd⟩ := hq
  have hx {z : Plane} (a : |z.1-p.1| < r) (b : |z.1-q.1| < r) : False :=
    by linarith only [h,(abs_lt.mp a).2,(abs_lt.mp b).1]
  have hj : Disjoint {z | Surrounds Γ z} {z | Surrounds Δ z} :=
    disjoint_left.mpr fun _ a b => hx (inside_box hb a) (inside_box hd b)
  refine ⟨Γ,hΓ,Δ,hΔ,?_,disjoint_left.mpr fun z a b => hx (hb z a).1 (hd z b).1,
    hj,p,q,?_,he,hf,hs,ht⟩
  · rintro rfl
    exact disjoint_left.mp hj hs hs
  · rintro rfl
    exact disjoint_left.mp hj hs ht

private theorem linear_bound {x y u w r : ℝ} (hu : |u| ≤ Data.R) (hw : |w| ≤ Data.R)
    (h : (|x| + |y|) * Data.R < r) : |x*u + y*w| < r := by
  rw [add_mul] at h
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hw (abs_nonneg _))) h

/-- Transport from a chart whose two oval derivative inequalities have been checked. -/
theorem trapped (A : Data) (F : FourCycles.Field) (p : Plane) (M : Mat)
    (clock r s lo hi : ℝ)
    (hA : A.Good) (hs : s ≠ 0) (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ Data.R / 2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi)
    (hd : M.det ≠ 0) (hk : clock ≠ 0)
    (hv : ∀ z, F.eval (M.apply z + p) = clock • M.apply ((A.field 1).eval z))
    (hu : (|M.a|+|M.b|) * Data.R < r) (hw : (|M.c|+|M.d|) * Data.R < r)
    (hx : r < p.1) (hy : r < p.2) :
    InBox F p r := by
  let e : Conjugacy (A.field 1) F := {
    map := M.affine hd p
    scale := clock
    nz := hk
    df := fun z => (M.affine_deriv hd p z).differentiableAt
    db := M.affine_symm_diff hd p
    velocity := by
      intro z
      rw [(M.affine_deriv hd p z).fderiv]
      exact hv z }
  obtain ⟨Γ,hΓ,hsub⟩ := A.nest_in_annulus hA hs hl hlh hR hin hout
  have ht := (A.retime s hs).nest hΓ
  change id '' Γ ∈ (A.field 1).nest 0 at ht
  rw [image_id] at ht
  have hnest := e.nest ht
  have he : e.map 0 = p := by
    change M.apply 0 + p = p
    simp [Mat.apply]
  rw [he] at hnest
  have hb : ∀ z ∈ e.map '' Γ, |z.1-p.1| < r ∧ |z.2-p.2| < r := by
    rintro _ ⟨z,hz,rfl⟩
    have hdisk := (hsub hz).1.le
    have h := A.axes z.1 z.2 hA (Real.sqrt_nonneg _) (A.radius_sq hA z.1 z.2)
    have h₁ := h.1.trans hdisk
    have h₂ := h.2.1.trans hdisk
    change |M.a*z.1 + M.b*z.2 + p.1 - p.1| < r ∧ |M.c*z.1 + M.d*z.2 + p.2 - p.2| < r
    rw [add_sub_cancel_right,add_sub_cancel_right]
    exact ⟨linear_bound h₁ h₂ hu,linear_bound h₁ h₂ hw⟩
  refine ⟨e.map '' Γ,⟨(F.mem_cycles_iff_pointIsolated _).mp hnest.1,?_⟩,
    hnest.2.1,hnest.2.2,hb⟩
  intro z hz
  exact ⟨by linarith only [hx,(abs_lt.mp (hb z hz).1).1],
    by linarith only [hy,(abs_lt.mp (hb z hz).2).1]⟩
end
end Chemical.Nests
