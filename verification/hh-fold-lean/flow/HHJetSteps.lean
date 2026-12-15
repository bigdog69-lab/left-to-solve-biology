import HHJetFlow
import HHBundle

/-!
# Synchronized Taylor steps for fixed-time jets

The trajectory already exists by the variational theorem. We use continuous
induction to show it lies in the proposed tube. All component certificates
refer to one and the same time, step, initial vector and autonomous field.
-/
noncomputable section
open Set Filter Topology HHMesh HHBundle HHEnclose HHShooting
open scoped ContDiff
namespace HHVar

def pairRead : Bool → Pair →L[ℝ] Phase
  | false => .fst ℝ Phase Phase
  | true => .snd ℝ Phase Phase

def quadRead : Bool × Bool → Quad →L[ℝ] Phase
  | (false,b) => (pairRead b).comp (.fst ℝ Pair Pair)
  | (true,b) => (pairRead b).comp (.snd ℝ Pair Pair)

def front (xs : List Raw) : Raw := xs.headD ⟨0,0,0,0⟩
def back (xs : List Raw) : Raw := xs.getLast?.getD ⟨0,0,0,0⟩

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Starts (P : ℕ) (L : ι → E →L[ℝ] Phase) (a : ι → Raw) (x : E) :=
  ∀ i, ((a i).start P).InP P (L i x)

def Tube (P : ℕ) (L : ι → E →L[ℝ] Phase) (a : ι → Raw) : Set E :=
  {x | ∀ i, ((a i).tube P).InP P (L i x)}

def StepCert (P : ℕ) (G : E → E) (L : ι → E →L[ℝ] Phase) (a : ι → Raw) : Prop :=
  ∀ x, Starts P L a x → ∀ i, ((a i).tube P).CertP P (degree P) ((a i).coeffs P)
    ((a i).time P) G (Tube P L a) x (L i)

/-- At index n the whole tuple of packet inputs is varied simultaneously. -/
def CertList (P : ℕ) (G : E → E) (L : ι → E →L[ℝ] Phase) (xs : ι → List Raw) : Prop :=
  ∀ n : ℕ, (∀ i, n < (xs i).length) →
    StepCert P G L (fun i => front ((xs i).drop n))

variable {P : ℕ} {G : E → E} {L : ι → E →L[ℝ] Phase}
    {a : ι → Raw} {γ : ℝ → E} {T : ℝ}

theorem closed_tube : IsClosed (Tube P L a) := by
  have e : Tube P L a = ⋂ i, L i ⁻¹' {z | ((a i).tube P).InP P z} := by
    ext x
    simp only [Tube,mem_iInter,mem_preimage,mem_ofPred_eq]
  rw [e]
  exact isClosed_iInter fun i =>
    (((a i).tube P).compactP P).isClosed.preimage (L i).continuous

variable [Finite ι]

theorem step (arith : ∀ i, (a i).arith P = true) (cert : StepCert P G L a)
    (smooth : ContDiff ℝ ∞ G) (init : Starts P L a (γ 0))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t)
    (short : ∀ i, T ≤ (a i).time P) :
    ∀ t ∈ Icc 0 T, γ t ∈ Tube P L a ∧
      enclosure G (degree P) (Tube P L a) (γ 0) t (γ t) ∧
      ∀ i, t = (a i).time P → ((a i).finish P).InP P (L i (γ t)) := by
  have all := cert _ init
  have c : ContinuousOn γ (Icc 0 T) :=
    fun t ht => (run t ht).continuousAt.continuousWithinAt
  have cl : IsClosed (γ ⁻¹' Tube P L a ∩ Icc 0 T) := by
    rw [inter_comm]
    exact c.preimage_isClosed_of_isClosed isClosed_Icc closed_tube
  have enc (t) (ht : t ∈ Icc 0 T) (stay : Icc 0 t ⊆ γ ⁻¹' Tube P L a) :
      enclosure G (degree P) (Tube P L a) (γ 0) t (γ t) :=
    taylor smooth _ ht.1 (fun s hs => run s ⟨hs.1,hs.2.trans ht.2⟩) (fun _ hs => stay hs)
  have stay : Icc 0 T ⊆ γ ⁻¹' Tube P L a := by
    apply cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · intro i
      have h := interior_subset (Box.initP (all i) (arith i))
      exact h
    intro t ht hs
    have ht' := Ico_subset_Icc_self ht
    have e := enc t ht' hs
    apply mem_nhdsWithin_of_mem_nhds
    change ∀ᶠ s in 𝓝 t, ∀ i, ((a i).tube P).InP P (L i (γ s))
    apply eventually_all.mpr
    intro i
    have ok := (Box.sound (all i) (arith i) ⟨ht.1,ht.2.le.trans (short i)⟩ e).1
    exact ((L i).continuous.continuousAt.comp (run t ht').continuousAt).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp ok)
  intro t ht
  have e := enc t ht ((Icc_subset_Icc_right ht.2).trans stay)
  exact ⟨stay ht,e,fun i =>
    (Box.sound (all i) (arith i) ⟨ht.1,ht.2.trans (short i)⟩ e).2⟩

#print axioms HHVar.step
end HHVar
