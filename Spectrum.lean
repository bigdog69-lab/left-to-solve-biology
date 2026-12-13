import SectionFlow
import Mathlib.Tactic.LinearCombination

/-!
A direct two-dimensional diagonalization. For the transverse block we
only need its determinant to be positive and its larger characteristic
root r to be positive and simple. The block need not be symmetric.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins

open Set Filter Function Topology

namespace Transverse

def block (a b c d : ℝ) (y : Section) : Section :=
  (a*y.1+b*y.2, c*y.1+d*y.2)

def form (a b c d : ℝ) : Section →ₗ[ℝ] Section where
  toFun := block a b c d
  map_add' := by
    intro x y
    simp only [block, Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  map_smul' := by
    intro t x
    apply Prod.ext <;> simp [block] <;> ring

theorem invertible {a b c d : ℝ} (hne : a*d - b*c ≠ 0) :
    Injective (form a b c d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  change (a*y.1 + b*y.2,c*y.1 + d*y.2) = ((0,0) : Section) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply Prod.ext
  · change y.1 = 0
    apply (mul_eq_zero.mp (show (a*d-b*c)*y.1 = 0 from ?_)).resolve_left hne
    linear_combination d*h₁ - b*h₂
  · change y.2 = 0
    apply (mul_eq_zero.mp (show (a*d-b*c)*y.2 = 0 from ?_)).resolve_left hne
    linear_combination a*h₂ - c*h₁

theorem cyclic {a b c d r q : ℝ} (htr : a+d = r+q) (hdet : a*d-b*c = r*q)
    (hlt : q < r) :
    ∃ i j : ℝ, i*(i*b+j*d)-j*(i*a+j*c) ≠ 0 := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · refine ⟨1,1,?_⟩
      rw [hb,hc]
      rw [hb] at hdet
      simp only [one_mul,zero_add,add_zero]
      intro eq
      have hd := sub_eq_zero.mp eq
      have hn : 0 < (r-q)^2 := sq_pos_of_pos (sub_pos.mpr hlt)
      have hz : (r-q)^2 = 0 := by
        linear_combination -(a+d+r+q)*htr + 4*hdet + (d-a)*hd
      exact hn.ne' hz
    · exact ⟨0,1,by simpa using hc⟩
  · exact ⟨1,0,by simpa using hb⟩

theorem diagonalize {a b c d r q : ℝ} (htr : a+d = r+q)
    (hdet : a*d-b*c = r*q) (hlt : q < r) :
    ∃ e : Section ≃L[ℝ] Section, ∀ y : Section,
      e (block a b c d y) = (r * (e y).1,q * (e y).2) := by
  obtain ⟨i,j,hn⟩ := cyclic htr hdet hlt
  let A := i*a + j*c
  let B := i*b + j*d
  have hn' : (A-i*q)*(B-j*r) - (B-j*q)*(A-i*r) ≠ 0 := by
    have he : (A-i*q)*(B-j*r) - (B-j*q)*(A-i*r) = (r-q)*(i*B-j*A) := by ring
    rw [he]
    exact mul_ne_zero (sub_pos.mpr hlt).ne' hn
  let e := (LinearEquiv.ofInjectiveEndo _ (invertible hn')).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  intro y
  let M := block (A-i*q) (B-j*q) (A-i*r) (B-j*r)
  change M (block a b c d y) = (r*(M y).1,q*(M y).2)
  apply Prod.ext
  · simp only [M,A,B,block]
    linear_combination ((i*a+j*c)*y.1+(i*b+j*d)*y.2)*htr - (i*y.1+j*y.2)*hdet
  · simp only [M,A,B,block]
    linear_combination ((i*a+j*c)*y.1+(i*b+j*d)*y.2)*htr - (i*y.1+j*y.2)*hdet

end Transverse

/-- A positive, simple larger root r of the transverse characteristic
polynomial in any coordinates whose last vector is the tangent. -/
structure SpectralJet {m b : ℝ} (c : Cycle m b) (r : ℝ) where
  T : ℝ
  posT : 0 < T
  period : c.state T = c.state 0
  φ : State × ℝ → State
  solves : ∀ᶠ p in 𝓝 (c.state 0),
    Forward m b (fun t => φ (p,t)) ∧ φ (p,0) = p
  D : State × ℝ →L[ℝ] State
  deriv : HasStrictFDerivAt φ D (c.state 0, T)
  e : State ≃L[ℝ] Section × ℝ
  tangent : e (field m b (c.state 0)) = (0,1)
  A : ℝ
  B : ℝ
  C : ℝ
  D₀ : ℝ
  transverse : ∀ y : Section, (e (D (e.symm (y,0),0))).1 = Transverse.block A B C D₀ y
  hr : 0 < r
  determinant : 0 < A*D₀ - B*C
  root : r^2 - (A+D₀)*r + (A*D₀ - B*C) = 0
  larger : A + D₀ < 2*r

namespace SpectralJet

theorem toFlowJet {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) : Nonempty (FlowJet c r) := by
  let q := s.A + s.D₀ - r
  have hq : q < r := by unfold q; linarith only [s.larger]
  have hdet : s.A*s.D₀ - s.B*s.C = r*q := by
    unfold q
    linear_combination s.root
  obtain ⟨e,he⟩ := Transverse.diagonalize (show s.A + s.D₀ = r+q by unfold q; ring)
    hdet hq
  let E := s.e.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  refine ⟨⟨s.T,s.posT,s.period,s.φ,s.solves,s.D,s.deriv,E,?_,q,s.hr,hq.le,?_,?_⟩⟩
  · simp [E,s.tangent]
  · rw [mul_comm,← hdet]
    exact s.determinant
  · intro y
    have hy : E.symm (y,0) = s.e.symm (e.symm y,0) := by
      apply E.injective
      simp [E]
    rw [hy]
    change e (s.e (s.D (s.e.symm (e.symm y,0),0))).1 = _
    rw [s.transverse,he,e.apply_symm_apply]

end SpectralJet

/-- The section flow argument also works without supplied eigenvectors. -/
structure SpectralData (m b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  smith : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
    Forward m b w ∧ w 0 = start p ∧ Tends w c
  jets : ∀ c : Cycle m b, ∃ r : ℝ, C m r ∧ Nonempty (SpectralJet c r)

theorem SpectralData.toFlowData {m b : ℝ} {C : ℝ → ℝ → Prop} (h : SpectralData m b C) : FlowData m b C := by
  refine ⟨h.smith,?_⟩
  intro c
  obtain ⟨r,hr,⟨H⟩⟩ := h.jets c
  exact ⟨r,hr,H.toFlowJet⟩

theorem SpectralData.toData {m b : ℝ} {C : ℝ → ℝ → Prop} (h : SpectralData m b C) : Data m b C :=
  h.toFlowData.toData

#print axioms Transverse.diagonalize
#print axioms SpectralJet.toFlowJet
#print axioms SpectralData.toData

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
