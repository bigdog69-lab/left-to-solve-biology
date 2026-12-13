import PulseNorm
import Volterra
import Moments
import High

/-! U6, from the pulse estimates and the system on minors. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

theorem PulseData.stable {L μ ρ : ℝ} (z : PulseData L μ ρ) (hL : 11 ≤ L)
    (hl : 0 < μ) (hu : μ ≤ 1) : ρ < 1 := by
  obtain ⟨hh,_,hhd,hda⟩ := z.rates hL hl hu
  have hd : 0 < z.d := by linarith
  have lc : Continuous z.l := continuous_iff_continuousAt.mpr fun t => (z.eqs t).1.continuousAt
  have step := weighted_growth z.hu lc (fun t => (z.pos t).1) z.hsr z.area z.wm z.wp
    (fun t ht => volterra_exp hd hda hh.le z.hu z.pos z.eqs z.init ht.1)
  exact High.raw hL hl.le hu z.lower z.ha z.hh z.hd (z.growth hL hl hu step)

#print axioms PulseData.stable
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
