import HHMixedFastSound
import HHDyadicSplit
import HHFactorProof

namespace HHMixed
open HHQ

theorem factored_sound : EvalSound D.factored := by
  intro p k r u R U hr hu
  rw [HHAlg.evaluate_split]
  exact Covers.factored hr hu

theorem tracks_of_fast {A : Table} {p hn den N : ℕ} {j : D}
    {rs : Rates} {J a : ℝ} (hd : 0 < den) (hN : N ≤ 25)
    (hj : Covers j p ((J,a),(0,0))) (hr : A.Rates p N rs)
    (checked : ∀ k < N, A.passesF p hn den j rs k = true) :
    A.Tracks p N ((hn:ℝ)/den) J a := by
  apply tracks_of_passes factored_sound hd hj hr
  intro k hk
  rw [← passes_eq _ _ _ _ _ _ (hk.trans_le hN)]
  exact checked _ hk

#print axioms tracks_of_fast
end HHMixed
