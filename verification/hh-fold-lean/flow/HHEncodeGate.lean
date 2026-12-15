import HHEncodeGateDefs
import HHEncloseScaleCheck

/-! Soundness of the parallel gate update, including both tangent
columns and their mixed derivative. -/
namespace HHQ.Pack

variable {N p hn den k : ℕ}

theorem gateLane_eq {v a b : Pack} {V A B : ℕ → B}
    (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ den < 2^64)
    (hv : v.Is V (N+1)) (ha : a.Is A N) (hb : b.Is B N)
    (ok : gateLane N hn den v a b = true) (hk : k < N) :
    ((A k).sub (B k)).scale hn (((k:ℤ)+1)*den) = V (k+1) := by
  have h := stepOut_is hv
  obtain ⟨l,e⟩ := difference_ok ha hb
  have z := scaleCheck_ok hN hh hd l h.toLight ok k hk
  rw [e k hk,is_atB h hk] at z
  exact z

private theorem gateFour_eq {v a q : HHAlg.Four Pack} {V A Q : ℕ → D}
    (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ den < 2^64)
    (z : Is4 v V (N+1)) (t : Is4 a A N) (u : Is4 q Q N)
    (q₁ : gateLane N hn den v.1.1 a.1.1 q.1.1 = true)
    (q₂ : gateLane N hn den v.1.2 a.1.2 q.1.2 = true)
    (q₃ : gateLane N hn den v.2.1 a.2.1 q.2.1 = true)
    (q₄ : gateLane N hn den v.2.2 a.2.2 q.2.2 = true)
    (hk : k < N) :
    D.scale (D.sub (A k) (Q k)) hn (((k:ℤ)+1)*den) = V (k+1) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact gateLane_eq hN hh hd z.1 t.1 u.1 q₁ hk
  · exact gateLane_eq hN hh hd z.2.1 t.2.1 u.2.1 q₂ hk
  · exact gateLane_eq hN hh hd z.2.2.1 t.2.2.1 u.2.2.1 q₃ hk
  · exact gateLane_eq hN hh hd z.2.2.2 t.2.2.2 u.2.2.2 q₄ hk

theorem Vec4.gate_eq {v a b : Vec4} {V A B : ℕ → D}
    (hp : p ≤ 192) (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ den < 2^64)
    (hv : v.Is V (N+1)) (ha : a.Is A N) (hb : b.Is B N)
    (ok : gate N p hn den v a b = true) (hk : k < N) :
    D.nextGate p hn den V A B k = V (k+1) := by
  simp only [gate,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨oa,oq⟩,q₁⟩,q₂⟩,q₃⟩,q₄⟩ := ok
  have q := mul_is hp (show N ≤ 1024 by omega) hb (restrict hv) oq
  have z := hv (by
    simp only [mul,Bool.and_eq_true] at oq
    exact oq.1.2)
  have t := ha oa
  exact gateFour_eq hN hh hd z t q q₁ q₂ q₃ q₄ hk

#print axioms Vec4.gate_eq
end HHQ.Pack
