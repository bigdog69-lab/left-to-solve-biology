import PositivePair

/-!
At a solution of both matching equations, the sign of the difference
is forced on both sides by the derivative comparison. This statement
also applies beyond the smaller turn.
-/

namespace Chemical.Positive.Comparison
open Chemical.Matching Set Function Filter FourCycles.Excursion
open scoped Topology
noncomputable section
variable {r A s : ℝ} {F f g q : ℝ → ℝ} (h : Comparison r A s F f g q)
include h

theorem fp {x : ℝ} (hx : r < x) (hl : x < A) : 0 < f x := by
  rw [← h.damp]
  exact h.falling (mem_Ioi.mpr hx) (mem_Ioi.mpr h.root) hl

theorem fn {x : ℝ} (hx : A < x) : f x < 0 := by
  rw [← h.damp]
  exact h.falling (mem_Ioi.mpr h.root) (mem_Ioi.mpr (h.root.trans hx)) hx

theorem inc : StrictMonoOn F (Ioo r A) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun x hx => (h.primitive x hx.1).hasDerivAt.continuousAt.continuousWithinAt
  intro x hx
  have ht : x ∈ Ioo r A := interior_subset hx
  rw [(h.primitive x ht.1).hasDerivAt.deriv]
  exact h.fp ht.1 ht.2

theorem dec : StrictAntiOn F (Ioi A) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · exact fun x hx => (h.primitive x (h.root.trans hx)).hasDerivAt.continuousAt.continuousWithinAt
  intro x hx
  have ht : A < x := interior_subset hx
  rw [(h.primitive x (h.root.trans ht)).hasDerivAt.deriv]
  exact h.fn ht

/-- The ordered version of the crossing argument in Matched.lean. -/
theorem ordered {a b c d : ℝ}
    (ha : r < a) (hb : 1 < b) (hc : c < A) (hd : 1 < d)
    (Fab : F a = F b) (Fcd : F c = F d) (hac : a < c) (qab : q b ≤ q a) :
    q d < q c := by
  have hfc := h.fp (ha.trans hac) hc
  have hc' := hc.trans h.root_lt
  have w := h.toWell
  have h14 := h.compare
  have hmono : StrictMonoOn F (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx => (w.primitive x (ha.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt
    intro x hx
    have hxc : x ∈ Icc a c := interior_subset hx
    have hrx := ha.trans_le hxc.1
    rw [(w.primitive x hrx).hasDerivAt.deriv]
    exact hfc.trans_le (w.falling.antitoneOn (mem_Ioi.mpr hrx) (mem_Ioi.mpr (ha.trans hac)) hxc.2)
  have hma : a ∈ Icc a c := left_mem_Icc.mpr hac.le
  have hmc : c ∈ Icc a c := right_mem_Icc.mpr hac.le
  have hdb : d ≤ b := by
    by_contra! h
    have hx := w.rightAnti (mem_Ioi.mpr hb) (mem_Ioi.mpr hd) h
    rw [← Fcd, ← Fab] at hx
    exact (hmono hma hmc hac).not_ge hx.le
  let Y := invFunOn F (Ioi 1) ∘ F
  have hY (x : ℝ) (tx : x ∈ Icc a c) : 1 < Y x ∧ F (Y x) = F x := by
    have hFx : F x ∈ Icc (F b) (F d) := by
      rw [← Fab, ← Fcd]
      exact ⟨hmono.monotoneOn hma tx tx.1, hmono.monotoneOn tx hmc tx.2⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hdb (f := F)
      (fun z hz => (w.primitive z ((w.domain.trans hd).trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt)
      hFx
    exact invFunOn_pos (f := F) (s := Ioi 1) ⟨y, mem_Ioi.mpr (hd.trans_le hy.1), he⟩
  let U := q - q ∘ Y
  have dU (x : ℝ) (tx : x ∈ Icc a c) : HasDerivAt U
      (deriv q x - deriv q (Y x) * ((f (Y x))⁻¹ * f x)) x := by
    obtain ⟨hy, he⟩ := hY x tx
    have hx := ha.trans_le tx.1
    have hq := (w.smooth (Y x) (w.domain.trans hy) hy.ne').hasDerivAt
    have dY : HasDerivAt Y ((f (Y x))⁻¹ * f x) x := w.rightInvDeriv hx hy he
    exact ((w.smooth x hx (tx.2.trans_lt hc').ne).hasDerivAt).sub (hq.comp x dY)
  have cr (x : ℝ) (tx : x ∈ Icc a c) (hz : U x = 0) : 0 < deriv U x := by
    have he : q x = q (Y x) := sub_eq_zero.mp hz
    have hr := ha.trans_le tx.1
    have hl := tx.2.trans_lt hc'
    have hy := (hY x tx).1
    rw [(dU x tx).deriv]
    exact w.crossing hr hl hy he (h14 x (Y x) hr hl hy he)
  have hu : 0 < U c := by
    refine FourCycles.Excursion.upcross hac (fun x hx => (dU x hx).differentiableAt) cr ?_
    have he : Y a = b := w.rightAnti.injOn (mem_Ioi.mpr (hY a hma).1) (mem_Ioi.mpr hb)
      ((hY a hma).2.trans Fab)
    change 0 ≤ q a - q (Y a)
    rw [he]
    exact sub_nonneg.mpr qab
  have he : Y c = d := w.rightAnti.injOn (mem_Ioi.mpr (hY c hmc).1) (mem_Ioi.mpr hd)
    ((hY c hmc).2.trans Fcd)
  change 0 < q c - q (Y c) at hu
  rw [he] at hu
  exact sub_pos.mp hu

theorem posLeft {x : ℝ} (hx : r < x) (ha : x < A) : 0 < push f g x :=
  div_pos (neg_pos.mpr (h.left x hx (ha.trans h.root_lt))) (h.fp hx ha)

theorem negRight {x : ℝ} (ha : A < x) (hx : x ≤ 1) : push f g x ≤ 0 := by
  have hg : g x ≤ 0 := hx.lt_or_eq.elim
    (fun he => (h.left x (h.root.trans ha) he).le) (by rintro rfl; exact h.eqG.le)
  exact div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hg) (h.fn ha).le

theorem asInverse {x : ℝ} (hx : r < x) (hx' : x ≠ 1) (hp : 0 < push f g x) :
    q x < 0 ∧ push f g x = s / (-q x) := by
  have hf : f x ≠ 0 := fun hz => by rw [push,hz,div_zero] at hp; exact lt_irrefl _ hp
  have he : push f g x * (-q x) = s := by
    unfold push
    field_simp
    linarith only [h.ratio x hx hx']
  have hn := pos_of_mul_pos_right (he.symm ▸ h.positive) hp.le
  exact ⟨neg_pos.mp hn,(eq_div_iff hn.ne').mpr he⟩

theorem posRight {x : ℝ} (hx : 1 < x) : 0 < push f g x :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (h.right x hx)) (h.rightNeg hx)

theorem before {a b x y : ℝ} (ha : r < a) (ha' : a < A) (hb : 1 < b)
    (ht : F a = F b) (hq : q a = q b)
    (hx : r < x) (hx' : x < A) (hy : A < y)
    (he : F x = F y) (hlt : F a < F x) : push f g y < push f g x := by
  have hp := h.posLeft hx hx'
  rcases le_or_gt y 1 with he' | he'
  · exact (h.negRight hy he').trans_lt hp
  have hax := (h.inc.lt_iff_lt ⟨ha,ha'⟩ ⟨hx,hx'⟩).mp hlt
  have hqy := h.ordered ha hb hx' he' ht he hax hq.ge
  obtain ⟨hl,hl'⟩ := h.asInverse hx (hx'.trans h.root_lt).ne hp
  obtain ⟨_,hr'⟩ := h.asInverse (h.domain.trans he') he'.ne' (h.posRight he')
  rw [hl',hr']
  exact div_lt_div_of_pos_left h.positive (neg_pos.mpr hl) (neg_lt_neg hqy)

theorem after {a b x y : ℝ} (ha : r < a) (ha' : a < A) (hb : 1 < b)
    (ht : F a = F b) (hq : q a = q b)
    (hx : r < x) (hx' : x < A) (hy : A < y)
    (he : F x = F y) (hlt : F x < F a) : push f g x < push f g y := by
  have hxa := (h.inc.lt_iff_lt ⟨hx,hx'⟩ ⟨ha,ha'⟩).mp hlt
  have hby := (h.dec.lt_iff_gt (mem_Ioi.mpr hy) (mem_Ioi.mpr (h.root_lt.trans hb))).mp
    (by linarith only [he,ht,hlt])
  have he' := hb.trans hby
  have hqy : q x < q y := lt_of_not_ge fun hn =>
    hq.not_gt (h.ordered hx he' ha' hb he ht hxa hn)
  obtain ⟨_,hl'⟩ := h.asInverse hx (hx'.trans h.root_lt).ne (h.posLeft hx hx')
  obtain ⟨hr,hr'⟩ := h.asInverse (h.domain.trans he') he'.ne' (h.posRight he')
  rw [hl',hr']
  exact div_lt_div_of_pos_left h.positive (neg_pos.mpr hr) (neg_lt_neg hqy)

end
end Chemical.Positive.Comparison
