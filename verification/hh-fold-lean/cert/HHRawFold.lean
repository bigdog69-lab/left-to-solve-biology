import HHSparse
import HHFoldArcSmooth

/-!
# A reduction to the unpreconditioned 48-arc dyadic enclosures

Integer sparse columns contain the derivatives of the block shooting equations,
including the exact linking rows and tangent normalization. This implication
separates the finite matrix multiplications from every estimate on actual HH flow.
-/
noncomputable section
namespace HHRaw
open Metric Filter Topology
open HHBound (V I radius Linear e)
open HHShooting

theorem cells_size : cells.length = 383 := by decide +kernel

def column (j : I) : Sparse := cells.get (Fin.cast cells_size.symm j)

def pre (rows : I → Nat) : Linear :=
  ContinuousLinearMap.pi (fun i ↦ (1 / (2:ℝ)^128) • rowMap (rows i))

theorem center_bound {i : I} {r : Nat} (h : pass i.val r = true) {x : V}
    (hx : Covers ((2:ℝ)^192 • x) f0) :
    |(1/(2:ℝ)^128) * rowMap r x| ≤ HHBound.residual i := by
  unfold pass at h
  rw [dif_pos i.isLt, Bool.and_eq_true] at h
  have t := check_sound (enclosure r hx) h.1
  simp only [map_smul,smul_eq_mul,Nat.cast_zero,zero_sub,abs_neg,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,abs_mul,abs_of_pos (show (0:ℝ) < 2^192 by norm_num)] at t
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2^128)]
  unfold HHBound.residual
  linarith only [t]

theorem column_bound {i j : I} {r : Nat} (h : pass i.val r = true) {x : V}
    (hx : Covers ((2:ℝ)^128 • x) (column j)) :
    |e j i - (1/(2:ℝ)^128) * rowMap r x| ≤ HHBound.g i j := by
  unfold pass at h
  rw [dif_pos i.isLt,Bool.and_eq_true] at h
  have hc := matrixEntry h.2 j.val (cells_size.symm ▸ j.isLt)
  have t := check_sound (enclosure r hx) hc
  have he : ((if i.val+1 = j.val+1 then (2:Nat)^256 else 0 : Nat) : ℝ) =
      2^256 * e j i := by
    simp [e,Pi.single_apply,Fin.ext_iff]
    split <;> norm_num
  rw [he,map_smul,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,abs_le] at t
  unfold HHBound.g
  rw [abs_le]
  constructor <;> linarith only [t.1,t.2]

/-- `Covers` uses exact sparse sums. The numerical proof obligations are
for the original residual at the center and the columns of its differential,
before applying any approximate inverse. -/
structure RawBounds (A : Arcs) : Prop where
  smooth : ∀ z ∈ closedBall trial radius, ArcSmooth A z
  centerError : Covers ((2:ℝ)^192 • residual A trial) f0
  matrixError : ∀ z ∈ closedBall trial radius, ∀ j,
    Covers ((2:ℝ)^128 • fderiv ℝ (residual A) z (e j)) (column j)
  spectrum : ∀ z ∈ closedBall trial radius, residual A z = 0 →
    HHFold.Enclosed (returnMap A) (start z) (tangent z)
  domain : ∀ z ∈ closedBall trial radius, residual A z = 0 → ∀ᶠ p in 𝓝 (start z), HHFold.ArcPhysical A p

theorem raw_fold {A : Arcs} (b : RawBounds A) (rows : I → Nat)
    (ok : ∀ i : I, pass i.val (rows i) = true) : HHFold.Target := by
  apply HHShooting.classify_arcs (A:=A) (R:=pre rows)
  refine ⟨b.smooth,?_,?_,b.spectrum,b.domain⟩
  · exact fun i ↦ center_bound (ok i) b.centerError
  · exact fun z hz i j ↦ column_bound (ok i) (b.matrixError z hz j)

#print axioms HHRaw.raw_fold
end HHRaw
