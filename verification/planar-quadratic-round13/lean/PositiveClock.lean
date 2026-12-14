import Trace
import Matched
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A positive continuous periodic speed factor can be removed without changing
the orbit image. The new period is the integral of the speed over a period.
-/

namespace Chemical.Positive
open QuadraticODE Set Function Filter
noncomputable section

private theorem ontoClock {φ : ℝ → ℝ} {T S : ℝ}
    (hc : Continuous φ) (hs : 0 < S) (hφ : ∀ x, φ (x + T) = φ x + S) :
    Surjective φ := by
  have hn : ∀ (n : ℕ) (x : ℝ), φ (x+n*T) = φ x+n*S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hφ,ih]
      ring
  intro y
  obtain ⟨m,hm⟩ := exists_nat_gt ((φ 0-y)/S)
  obtain ⟨n,hn'⟩ := exists_nat_gt ((y-φ 0)/S)
  have h₁ := hn m (-(m*T))
  have h₂ := hn n 0
  rw [neg_add_cancel] at h₁
  rw [zero_add] at h₂
  exact intermediate_value_univ (-(m*T)) (n*T) hc
    ⟨by linarith only [h₁,(div_lt_iff₀ hs).mp hm],
      by linarith only [h₂,(div_lt_iff₀ hs).mp hn']⟩

theorem removeClock {z : ℝ → Point} {V : Point → Point} {A : ℝ → ℝ} {T : ℝ}
    (hc : Continuous A) (ha : ∀ t, 0 < A t)
    (hz : ∀ t, HasDerivAt z (A t • V (z t)) t)
    (hn : ∃ s t, z s ≠ z t) (hT : 0 < T) (hzp : Periodic z T) (hap : Periodic A T) :
    closedOrbit V (range z) := by
  let φ := fun t : ℝ => ∫ x in (0:ℝ)..t, A x
  have hφ : ∀ t, HasStrictDerivAt φ (A t) t := hc.integral_hasStrictDerivAt 0
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hφ t).hasDerivAt.deriv]
    exact ha t
  have hco : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t => (hφ t).hasDerivAt.continuousAt
  let S := φ T - φ 0
  have hS : 0 < S := sub_pos.mpr (hmono hT)
  have hshift (t : ℝ) : φ (t+T) = φ t + S := by
    let H := fun x => φ (x+T) - φ x
    have hD (x : ℝ) : HasDerivAt H 0 x := by
      have h := ((hφ (x+T)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const T)).fun_sub
        (hφ x).hasDerivAt
      simpa only [hap x, mul_one, sub_self, Function.comp_def, H] using h
    have hh := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
      (fun x => (hD x).deriv) t 0
    dsimp only [H] at hh
    rw [zero_add] at hh
    dsimp only [S]
    linarith only [hh]
  have he := ontoClock hco hS hshift
  let ψ := invFun φ
  have hi : LeftInverse ψ φ := Function.leftInverse_invFun hmono.injective
  refine ⟨z ∘ ψ,?_,?_,⟨S,hS,?_⟩,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := he y
    have hi' := (hφ x).to_local_left_inverse (ha x).ne' (g := ψ) (Eventually.of_forall hi)
    have hd := (hz x).scomp_of_eq (φ x) hi'.hasDerivAt (hi x).symm
    rw [inv_smul_smul₀ (ha x).ne'] at hd
    simpa only [Function.comp_apply, hi x] using hd
  · obtain ⟨s,t,hst⟩ := hn
    exact ⟨φ s,φ t,by simpa only [Function.comp_apply,hi s,hi t] using hst⟩
  · intro y
    obtain ⟨x,rfl⟩ := he y
    rw [← hshift x,Function.comp_apply,hi (x+T),hzp x,Function.comp_apply,hi x]
  · ext w
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨ψ s,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨φ s,by rw [Function.comp_apply,hi s]⟩

end
#print axioms removeClock
end Chemical.Positive
