import FiniteStrip
import PositivePair

/-! The right-hand unboundedness and the interior damping zero. -/
namespace Chemical.Matching
open Set

theorem Well.rightEnd {r scale : ℝ} {F f g q : ℝ → ℝ}
    (w : Well r scale F f g q) (hF : F 1 = 0) (m : ℝ) :
    ∃ x : ℝ, 1 < x ∧ F x < m := by
  let x := 1 + (1+max 0 (m/f 1))
  have hx : 1 < x := by unfold x; linarith [le_max_left (0:ℝ) (m/f 1)]
  have hm : f 1 * (x-1) < m := by
    rw [mul_comm, ← div_lt_iff_of_neg w.trace]
    unfold x
    linarith [le_max_right (0:ℝ) (m/f 1)]
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope F f hx
    (fun z hz => (w.primitive z (w.domain.trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt)
    (fun z hz => (w.primitive z (w.domain.trans hz.1)).hasDerivAt)
  rw [hF, sub_zero] at ht'
  have hf := w.falling (mem_Ioi.mpr w.domain) (mem_Ioi.mpr (w.domain.trans ht.1)) ht.1
  rw [ht'] at hf
  exact ⟨x,hx,((div_lt_iff₀ (sub_pos.mpr hx)).mp hf).trans hm⟩

theorem Ready.turn {r : ℝ} {f g : ℝ → ℝ} (h : Ready r f g) (hr : r < 1) :
    ∃ a : ℝ, r < a ∧ a < 1 ∧ f a = 0 := by
  obtain ⟨_, strips⟩ := h
  obtain ⟨L,U,hL,_,_,_,_,_,_,_,_,_,_,_,_,⟨a,ha,he,_⟩,_⟩ :=
    strips 1 2 hr (by norm_num)
  exact ⟨a,hL.trans ha.1,ha.2,he⟩

end Chemical.Matching

namespace Chemical.Positive
variable {c d e : ℝ}

theorem Nine.turn (h : Nine c d e) :
    ∃ a : ℝ, c/(1+c) < a ∧ a < 1 ∧ f9 c d e a = 0 :=
  h.ready.turn h.strip

theorem Ten.turn (h : Ten c d e) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ f10 c e a = 0 :=
  h.ready.turn zero_lt_one

theorem Nine.rightEnd (h : Nine c d e) (m : ℝ) :
    ∃ x : ℝ, 1 < x ∧ F9 c d e x < m :=
  (h.well h.primitive).rightEnd (by simp [F9]) m

theorem Ten.rightEnd (h : Ten c d e) (m : ℝ) :
    ∃ x : ℝ, 1 < x ∧ F10 c e x < m :=
  (h.well (fun x hx => tenPrimitive _ _ _ h.hc hx)).rightEnd (by simp [F10]) m

#print axioms Nine.turn
#print axioms Ten.turn
#print axioms Nine.rightEnd
#print axioms Ten.rightEnd
end Chemical.Positive

namespace Chemical.Positive
variable {c d e A : ℝ}

theorem Nine.comparison (h : Nine c d e) (ha : c/(1+c) < A) (hb : A < 1) (hf : f9 c d e A = 0) :
    Comparison (c/(1+c)) A ((1+c)*d+e) (F9 c d e) (f9 c d e) (g9 c d e) (Q9 c d e) :=
  ⟨h.well h.primitive,ha,hb,hf,by simp [g9,restoring],by simp [F9],h.slopes,h.derivPos,
    (test9 h).2,h.rightEnd⟩

theorem Ten.comparison (h : Ten c d e) (ha : 0 < A) (hb : A < 1) (hf : f10 c e A = 0) :
    Comparison 0 A (((1+c)*d-e)/(1+c)) (F10 c e) (f10 c e) (g10 c d e) (Q10 c e) :=
  ⟨h.well (fun x hx => tenPrimitive _ _ _ h.hc hx),ha,hb,hf,by simp [g10],by simp [F10],
    h.slopes,fun _ hx => Ten.derivPos h.hc h.trace (zero_lt_one.trans hx) hx.ne',
    (test10 h).2,h.rightEnd⟩
end Chemical.Positive
