import InitialLow
import InitialCrest
import InitialResponse
import InitialMass
import Residual
import SmallInterval

/-!
The depth bound for U3. First locate an initial crest by the fast-time
growth identity and a quadratic barrier. Then cut off the forcing and
use the retained mass and the two endpoint estimates to bound the
difference between the actual and truncated filters.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Set MeasureTheory

/-- Any fast cycle with the larger normalized rate at most 1/11 reaches
a level strictly below one twentieth. -/
theorem depth {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w)
    (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11) : ∃ t, w t < 5/100 := by
  let s := (125/100)/h
  have hs : 3 ≤ s := by
    unfold s
    rw [le_div_iff₀ hh]
    linarith only [ha,hal]
  have hs0 : 0 ≤ s := by linarith only [hs]
  obtain ⟨hr,hc⟩ := z.initial_crest hh ha hal (z.initial_low hh ha hal)
  obtain ⟨after,ws,start⟩ := initial_response hh ha hal (show s = (125/100)/h by rfl)
    (fun t => ⟨z.du t,z.dv t,z.dw t⟩)
    (fun t => ⟨(z.pos t).1.le,(z.pos t).2.1.le,(z.pos t).2.2.le⟩) hr z.w0
  let M := 1+(v 0+(∫ x in (0:ℝ)..s, u x))/a
  let t := (M-9/10)/h
  obtain ⟨hc',hm⟩ := z.initial_mass hh ha hal hs hr hc after
  have mass : w s + v s/a + h*(∫ x in (0:ℝ)..s, w x) = M :=
    z.initial_balance (hh.trans_le ha) s
  have hn : w s + v s/a ≤ M := (le_add_of_nonneg_right (mul_nonneg hh.le
    (intervalIntegral.integral_nonneg hs0 (fun x _ => (z.pos x).2.2.le)))).trans_eq mass
  obtain ⟨g⟩ := z.residual (s := s) (t := t) hh ha hm rfl rfl hn
  have left : 864/1000 ≤ h*(∫ x in (0:ℝ)..s, w x - 1) := by
    rw [mul_comm h]
    exact (div_le_iff₀ hh).mp start
  have right := z.final_balance g rfl hh mass
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (z.dw x).continuousAt
  refine ⟨t, g.finish ?_⟩
  exact small_interval hh ha hal hs0 (ws.le.trans_eq g.left.symm)
    hc' (fun x => (z.pos x).1) z.du cw g.dW g.mono g.lower left right

#print axioms depth
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
