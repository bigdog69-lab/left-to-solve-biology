import Chart
import Realize

/-! # Rational rates and bounded products for the modified Shi chart

The reaction list is the same one used in the field-realization theorem.
For each coefficient the rational expression is supplied explicitly.
-/

namespace Chemical
open FourCycles
noncomputable section

private def validChannels (L : List Reaction) : Prop :=
  ∀ r ∈ L, (∃ q : ℚ, (q : ℝ) = r.rate) ∧ r.dst.1 + r.dst.2 ≤ 3

private theorem validAppend {L M : List Reaction}
    (h₁ : validChannels L) (h₂ : validChannels M) : validChannels (L ++ M) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h₁ r h
  · exact h₂ r h

private theorem validChannel {s : Source} {up down : ℕ × ℕ} {k : ℝ}
    (q : ℚ) (eq : (q : ℝ) = k) (hu : up.1 + up.2 ≤ 3) (hd : down.1 + down.2 ≤ 3) :
    validChannels (channel s up down k) := by
  intro r hr
  unfold channel at hr
  split at hr
  · rw [List.mem_singleton] at hr
    subst r
    exact ⟨⟨q, eq⟩, hu⟩
  · split at hr
    · rw [List.mem_singleton] at hr
      subst r
      refine ⟨⟨-q, ?_⟩, hd⟩
      change ((-q : ℚ) : ℝ) = -k
      rw [Rat.cast_neg, eq]
    · simp at hr

set_option maxHeartbeats 4000000 in
private theorem validChart : validChannels (realize chartField) := by
  let k : ℚ := 1/25
  let m : ℚ := 1/10000
  let v : ℚ := -(1/(10^28)^12)
  let a : ℚ := 5-1/10^56
  let b : ℚ := 25-9*(1/10^56)+8*(1/10^168)
  let q₀ := m*(1+m-b*k) - v*k*(k-1)
  let q₁ := 1+2*m-b*k
  let q₂ := -20*q₁ + b*m + v*(2*k-1)
  let q₃ := 400-20*b-v
  let p₀ := k*(k-1)+(v+a*k)*m-10*m^2
  let p₁ := v+a*k-20*m
  unfold realize
  repeat' apply validAppend
  · apply validChannel 30 <;> norm_num [chartField]
  · apply validChannel (a-400+20*(b-40)) <;>
      norm_num [chartField, Shi.a, Shi.b, Shi.δ, Shi.ε, a, b]
  · apply validChannel (3999-20*a+20*q₃) <;>
      norm_num [chartField, Shi.a, Shi.b, Shi.ν, Shi.δ, Shi.ε, a, b, v, q₃]
  · apply validChannel (-p₁+20*q₁) <;>
      norm_num [chartField, chartK, chartM, Shi.a, Shi.b, Shi.ν, Shi.δ, Shi.ε, k,m,a,b,v,p₁,q₁]
  · apply validChannel (20*p₁+2*k-1+a*m+20*q₂) <;>
      norm_num [chartField, chartK, chartM, Shi.a, Shi.b, Shi.ν, Shi.δ, Shi.ε, k,m,a,b,v,p₁,q₁,q₂]
  · apply validChannel (-p₀+20*q₀) <;>
      norm_num [chartField, chartK, chartM, Shi.a, Shi.b, Shi.ν, Shi.δ, Shi.ε, k,m,a,b,v,p₀,q₀]
  · apply validChannel 1 <;> norm_num [chartField]
  · apply validChannel (b-40) <;> norm_num [chartField, Shi.b, Shi.δ, Shi.ε,b]
  · apply validChannel q₃ <;> norm_num [chartField, Shi.b, Shi.ν, Shi.δ, Shi.ε,b,v,q₃]
  · apply validChannel q₁ <;>
      norm_num [chartField, chartK, chartM, Shi.b, Shi.δ, Shi.ε, k,m,b,q₁]
  · apply validChannel q₂ <;>
      norm_num [chartField, chartK, chartM, Shi.b, Shi.ν, Shi.δ, Shi.ε, k,m,b,v,q₁,q₂]
  · apply validChannel q₀ <;>
      norm_num [chartField, chartK, chartM, Shi.b, Shi.ν, Shi.δ, Shi.ε, k,m,b,v,q₀]

theorem rationalRates : ∀ r ∈ realize chartField, ∃ q : ℚ, (q : ℝ) = r.rate :=
  fun r hr => (validChart r hr).1

theorem boundedProducts : ∀ r ∈ realize chartField, r.dst.1 + r.dst.2 ≤ 3 :=
  fun r hr => (validChart r hr).2

end
end Chemical
