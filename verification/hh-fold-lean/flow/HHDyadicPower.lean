import HHDyadicAlg
import HHEncloseMixed

/-!
## Explicit checking of mixed voltage powers

At degree zero the scalar coordinate of the increment cancels exactly.
The two first derivatives and the mixed derivative are retained. The
final coefficient is a sum at double precision with one rounding.
-/
namespace HHQ
open HHAlg

namespace D

def delta (u : ℕ → D) (k : ℕ) : D :=
  let v := scale (u k) 1 16
  if k = 0 then ((B.zero,v.1.2),v.2) else v

def powers (p : ℕ) (b : ℕ → D) : ℕ → ℕ → D
  | 0 => fun k => if k = 0 then scalar (rat p 1 1) else zero
  | i+1 => conv p b (powers p b i)

def evaluate (p : ℕ) (r : ℕ → B) (u : ℕ → D) (k : ℕ) : D :=
  rnd (accum (fun i => raw (scalar (r i)) (powers p (delta u) i k)) (k+3)) p

end D
namespace Covers
variable {p k : ℕ} {u : ℕ → D} {U : ℕ → W}

theorem delta (hu : Covers (u k) p (U k)) :
    Covers (D.delta u k) p (HHAlg.delta U k) := by
  have h := hu.scale 1 (by decide : (0:ℤ)<16)
  push_cast at h
  unfold D.delta HHAlg.delta
  dsimp only
  split
  · subst k
    refine ⟨?_,?_,?_,?_⟩
    · change B.zero.In p ((1/16:ℝ) * ((U 0).1.1 - (U 0).1.1))
      rw [sub_self,mul_zero]; exact B.In.zero _
    · change B.In _ p ((1/16:ℝ) * ((U 0).1.2 - 0))
      rw [sub_zero]; exact h.2.1
    · change B.In _ p ((1/16:ℝ) * ((U 0).2.1 - 0))
      rw [sub_zero]; exact h.2.2.1
    · change B.In _ p ((1/16:ℝ) * ((U 0).2.2 - 0))
      rw [sub_zero]; exact h.2.2.2
  · rw [sub_zero]
    exact h

theorem powers (hu : ∀ j ≤ k, Covers (u j) p (U j)) (i : ℕ) :
    Covers (D.powers p u i k) p (HHAlg.powers U i k) := by
  induction i generalizing k with
  | zero =>
    rw [D.powers,HHAlg.powers]
    dsimp only
    split
    · have h := rat_in p 1 (by decide : (0:ℤ)<1)
      rw [Int.cast_one,div_one] at h
      exact scalar h
    · exact zero _
  | succ i ih =>
    rw [D.powers,HHAlg.powers]
    exact conv hu (fun j hj => ih (fun l hl => hu l (hl.trans hj)))

theorem evaluate {r : ℕ → B} {R : ℕ → ℝ}
    (hr : ∀ i ≤ k+2, (r i).In p (R i))
    (hu : ∀ i ≤ k, Covers (u i) p (U i)) :
    Covers (D.evaluate p r u k) p (HHAlg.evaluate R U k) := by
  apply rnd
  apply accum
  intro i hi
  have h := (scalar (hr i (by omega))).raw
    (powers (u:=D.delta u) (U:=HHAlg.delta U) (k:=k) (fun j hj => delta (hu j hj)) i)
  have hs (s : ℝ) (x : W) : HHAlg.mul (HHAlg.scalar s) x = s • x := by
    ext <;> simp [HHAlg.scalar,HHAlg.mul]
  rwa [hs] at h

#print axioms evaluate
end Covers
end HHQ
