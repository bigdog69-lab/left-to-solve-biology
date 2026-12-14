import PositiveSwitch

/-!
# Strict damping of a matched pair

The right inverse of F exists for every negative level, including
levels beyond the right-hand turn. This lets us dilate the left
force using the right monotonicity test, despite the fact that
the left force itself need not be monotone.
-/
namespace Chemical.Positive.Comparison
open Chemical.Matching Set Function Filter FourCycles.Excursion
open scoped Topology
noncomputable section
variable {r A s : ℝ} {F f g q : ℝ → ℝ} (h : Comparison r A s F f g q)
include h

theorem below {x : ℝ} (hx : 1 < x) : F x < 0 := by
  rw [← h.eqF]
  exact h.dec (mem_Ioi.mpr h.root_lt) (mem_Ioi.mpr (h.root_lt.trans hx)) hx

theorem findRight {u : ℝ} (hu : u < 0) : ∃ y : ℝ, 1 < y ∧ F y = u := by
  obtain ⟨v,hv,he⟩ := h.far u
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hv.le (f := F)
    (fun x hx => (h.primitive x (h.domain.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt)
    (show u ∈ Icc (F v) (F 1) from ⟨he.le, by rw [h.eqF]; exact hu.le⟩)
  exact ⟨y,hy.1.lt_of_ne (by rintro rfl; rw [h.eqF] at hy'; exact hu.ne hy'.symm),hy'⟩

theorem shorter {b x y k : ℝ} (hb : 1 < b) (hx : b < x) (hy : x < y) (_hk : 0 < k)
    (he : F b - F y = k*(F b - F x)) :
    push f g y / k < push f g x := by
  have hx' := hb.trans hx
  have hy' := hx'.trans hy
  obtain ⟨hnx,heX⟩ := h.asInverse (h.domain.trans hx') hx'.ne' (h.posRight hx')
  obtain ⟨_,heY⟩ := h.asInverse (h.domain.trans hy') hy'.ne' (h.posRight hy')
  rw [heX,heY,div_div]
  have hq : q x < q y := by
    refine rises hy ?_ (fun t ht => h.q_inc _ (hx'.trans ht.1))
    exact fun t ht => (h.smooth t (h.domain.trans (hx'.trans_le ht.1))
      (hx'.trans_le ht.1).ne').continuousAt.continuousWithinAt
  have hqF : q x*F x < q y*F y := by
    refine rises (f := fun t => q t*F t) hy ?_ (fun t ht => h.prod_inc _ (hx'.trans ht.1))
    intro z hz
    exact (differentiableAt_of_deriv_ne_zero
      (h.prod_inc z (hx'.trans_le hz.1)).ne').continuousAt.continuousWithinAt
  have hdiff := h.rightAnti (mem_Ioi.mpr hb) (mem_Ioi.mpr hx') hx
  have hcmp : -q x < -q y*k := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hdiff.le)
    linarith only [mul_lt_mul_of_neg_right hq (h.below hb),hqF,
      congrArg (fun z : ℝ => q y*z) he]
  exact div_lt_div_of_pos_left h.positive (neg_pos.mpr hnx) hcmp

/-- At a crossing both positions must be on opposite sides of 1. -/
theorem atMatch {x y : ℝ} (hx : r < x) (hx' : x < A) (hy : A < y)
    (he : push f g x = push f g y) : 1 < y ∧ q x = q y := by
  have hp := h.posLeft hx hx'
  have hb : 1 < y := lt_of_not_ge fun hle =>
    hp.not_ge (he ▸ h.negRight hy hle)
  obtain ⟨hl,hl'⟩ := h.asInverse hx (hx'.trans h.root_lt).ne hp
  obtain ⟨hr,hr'⟩ := h.asInverse (h.domain.trans hb) hb.ne' (h.posRight hb)
  rw [hl',hr'] at he
  have he' := (div_eq_div_iff (neg_ne_zero.mpr hl.ne) (neg_ne_zero.mpr hr.ne)).mp he
  exact ⟨hb, (neg_inj.mp (mul_left_cancel₀ h.positive.ne' he')).symm⟩

theorem longer (p : Paired r A F f g) : p.e.duration < p.i.duration := by
  obtain ⟨c, hc, he⟩ := p.common.equal_force
  have hci := hc.2.trans_le (min_le_left _ _)
  have hce := hc.2.trans_le (min_le_right _ _)
  obtain ⟨ha,ha',hfa⟩ := p.left c ⟨hc.1,hci.le⟩
  obtain ⟨hb,hfb⟩ := p.right c ⟨hc.1,hce.le⟩
  obtain ⟨hb',hq⟩ := h.atMatch ha ha' hb he
  have hab := hfa.trans hfb.symm
  have hs : Nonempty (p.i.Switch p.e) := by
    refine ⟨⟨c,hc.1,hci,hce,?_,?_⟩⟩
    · intro t ht
      obtain ⟨hx,hx',hfx⟩ := p.left t ⟨ht.1, (ht.2.trans hci).le⟩
      obtain ⟨hy,hfy⟩ := p.right t ⟨ht.1, (ht.2.trans hce).le⟩
      exact h.before ha ha' hb' hab hq hx hx' hy (hfx.trans hfy.symm) (by linarith only [ht.2,hfa,hfx])
    · intro t ht
      have ht0 := hc.1.trans ht.1
      obtain ⟨hx,hx',hfx⟩ := p.left t ⟨ht0, ht.2.trans (min_le_left _ _)⟩
      obtain ⟨hy,hfy⟩ := p.right t ⟨ht0, ht.2.trans (min_le_right _ _)⟩
      exact h.after ha ha' hb' hab hq hx hx' hy (hfx.trans hfy.symm) (by linarith only [ht.1,hfa,hfx])
  obtain ⟨sw⟩ := hs
  have hbound : p.e.h < p.i.h := sw.higher p.common
  have hsw : sw.c = c := by
    rcases lt_trichotomy sw.c c with hl|heq|hr
    · exact ((sw.after c ⟨hl,hc.2.le⟩).ne he).elim
    · exact heq
    · exact ((sw.before c ⟨hc.1,hr⟩).ne he.symm).elim
  apply sw.weak.dilation p.common
  change ∀ x ∈ Ioo sw.c p.e.h, scaledForce sw.c ((p.i.h-sw.c)/(p.e.h-sw.c))
    (fun t => push f g (p.l t)) x < push f g (p.n x)
  rw [hsw]
  intro x hx
  let k := (p.i.h-c)/(p.e.h-c)
  let y := stretch c k x
  have hk : 1 < k := (lt_div_iff₀ (sub_pos.mpr hce)).mpr (by linarith)
  have hk' : 0 < k := by linarith
  have hxy : x < y := by
    unfold y stretch
    linarith only [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hx.1)]
  have hyi : y < p.i.h := (stretch_mono (c := c) hk' hx.2).trans_eq (stretch_turn hce)
  obtain ⟨hl,hl',hfl⟩ := p.left y ⟨(hc.1.trans hx.1).trans hxy,hyi.le⟩
  obtain ⟨hn,hfn⟩ := p.right x ⟨hc.1.trans hx.1,hx.2.le⟩
  have hbn : p.n c < p.n x := (h.dec.lt_iff_gt (mem_Ioi.mpr hn) (mem_Ioi.mpr hb)).mp
    (by linarith only [hfb,hfn,hx.1])
  have hfnl : F (p.l y) < F (p.n x) := by linarith only [hfl,hfn,hxy]
  obtain ⟨z,hz,hfz⟩ := h.findRight (hfnl.trans (h.below (hb'.trans hbn)))
  have hnz := (h.dec.lt_iff_gt (mem_Ioi.mpr (h.root_lt.trans hz)) (mem_Ioi.mpr hn)).mp
    (hfz.trans_lt hfnl)
  have hm : push f g (p.l y) < push f g z := h.after ha ha' hb' hab hq hl hl'
    (h.root_lt.trans hz) hfz.symm (by linarith only [hx.1,hfa,hfl,hxy])
  have hei : F (p.n c)-F z = k*(F (p.n c)-F (p.n x)) := by
    rw [hfz,hfl,hfb,hfn]
    unfold y stretch
    ring
  exact (div_lt_div_of_pos_right hm hk').trans (h.shorter hb' hbn hnz hk' hei)

end
#print axioms longer
end Chemical.Positive.Comparison
