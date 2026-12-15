import HHFactorSum

/-! Exactness of the factored scalar computation used for all 12 columns. -/
noncomputable section
namespace HHAlg
open Series PowerSeries

theorem evaluate_split (r : ℕ → ℝ) (u : ℕ → W) (k : ℕ) :
    evaluate r u k = factored r u k := by
  have h : (delta u 0).1.1 = 0 := by simp [delta,scalar]
  let z := fun i => (delta u i).1.1
  let e := fun i => (delta u i).1.2
  let n := fun i => (delta u i).2.1
  let m := fun i => (delta u i).2.2
  have hz : z 0 = 0 := h
  have hg : ∀ j < k+1, coeff j (poly (dr r) (mk z) (k+2)) = sev (dr r) z j :=
    fun _ hj => read_poly _ hz (by omega)
  have hh : ∀ j < k+1, coeff j (poly (dr (dr r)) (mk z) (k+1)) = sev (dr (dr r)) z j :=
    fun _ hj => read_poly _ hz hj
  have hhe : ∀ j < k+1, coeff j (poly (dr (dr r)) (mk z) (k+1) * mk n) =
      HHRate.prod (sev (dr (dr r)) z) n j := fun _ hj => read_prod n hh hj
  rw [unpack_eval,expand]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact read_poly r hz (by omega : k < k+3)
  · exact read_prod e hg (Nat.lt_succ_self k)
  · exact read_prod n hg (Nat.lt_succ_self k)
  · simp only [unpack,map_add]
    exact congrArg₂ (· + ·) (read_prod m hg (Nat.lt_succ_self k))
      (read_prod e hhe (Nat.lt_succ_self k))

#print axioms evaluate_split
end HHAlg
