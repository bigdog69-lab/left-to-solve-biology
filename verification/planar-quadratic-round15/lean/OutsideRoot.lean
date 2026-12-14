import MatchShift

/-! # An extra real equilibrium outside one matched pair

We use the paired flights in the positive chart of the registered
quadratic proof. The extra root need not be simple. The force vanishes
there, hence the primitive is positive. At a match, the corrected root
must be strictly between the two positions. This puts the extra root
on the appropriate branch of the profile in either case.
-/

namespace FourCycles.Positive
open Set
variable {p : Params} {b : Profile}

lemma Profile.left_H_pos {x : ℝ} (hx : 0 < x) (ha : x < b.A) (hr : x < b.ρ) :
    0 < b.H x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (mul_pos (b.R_pos hx)
    (div_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr ha)))

lemma Profile.right_H_pos {x : ℝ} (ha : b.A < x) (hr : b.ρ < x) :
    0 < b.H x :=
  mul_pos (Real.rpow_pos_of_pos (b.A_pos.trans ha) _) (mul_pos (b.R_pos (b.A_pos.trans ha))
    (div_pos (sub_pos.mpr hr) (sub_pos.mpr ha)))

theorem Profile.root_between {l n : ℝ} (hl : 0 < l) (hla : l < b.A) (han : b.A < n)
    (hh : b.H l = b.H n) : l < b.ρ ∧ b.ρ < n := by
  constructor
  · by_contra! h
    have hn := Profile.right_H_pos han (h.trans_lt (hla.trans han))
    have hm : b.H l ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hl _).le
        (mul_nonpos_of_nonneg_of_nonpos (b.R_pos hl).le
          (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_neg.mpr hla).le))
    exact hn.not_ge (hh ▸ hm)
  · by_contra! h
    have hp := Profile.left_H_pos hl hla ((hla.trans han).trans_le h)
    exact hp.not_ge (hh.symm ▸ b.H_right_nonpos han h)

theorem Represents.outside_low (h : Represents p b) (z : Saddle.Flights p)
    {t w : ℝ} (ht : t ∈ Ioo 0 (min z.i.h z.e.h))
    (he : Saddle.W p (z.l t) = Saddle.W p (z.n t))
    (hw : 0 < w) (hwe : p.R w = 0) (hwout : w ≤ z.l t ∨ z.n t ≤ w) :
    0 < b.d ∧ w < p.A := by
  have hti : t ∈ Ioc 0 z.i.h := ⟨ht.1,ht.2.le.trans (min_le_left _ _)⟩
  have hte : t ∈ Ioc 0 z.e.h := ⟨ht.1,ht.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hl,hla,hlt⟩ := z.left t hti
  obtain ⟨han,hnt⟩ := z.right t hte
  have hn := h.range.1.trans han
  have hla' : z.l t < b.A := h.A.symm ▸ hla
  have han' : b.A < z.n t := h.A.symm ▸ han
  let a := (Flights.of_saddle z).wings h
  have heH : b.H (z.l t) = b.H (z.n t) := a.equal_H (x := t) ⟨ht.1,ht.2.le⟩ he
  obtain ⟨hρ,hρ'⟩ := Profile.root_between hl hla' han' heH
  have hwne : w ≠ p.A := by
    rcases hwout with h₁|h₁
    · exact (h₁.trans_lt hla).ne
    · exact (han.trans_le h₁).ne'
  have hwH : 0 < b.H w := by
    rcases hwout with h₁|h₁
    · exact Profile.left_H_pos hw (h₁.trans_lt hla') (h₁.trans_lt hρ)
    · exact Profile.right_H_pos (han'.trans_le h₁) (hρ'.trans_le h₁)
  have hw0 := h.force hw hwne
  rw [Saddle.W, hwe, mul_zero, zero_div] at hw0
  have hwF : 0 < b.F w := by
    rw [Profile.W] at hw0
    apply pos_of_mul_pos_right _ (gamma_bounds b.q_pos).1.le
    linarith only [hw0, mul_pos b.u_pos hwH]
  have hFt : b.height (z.l t) = b.height (z.n t) := by
    rw [h.height hl, h.height hn, hlt, hnt]
  have hFh : b.height (z.n t) ≤ b.height w := by
    rcases hwout with h₁|h₁
    · rw [← hFt]
      exact b.height_left.antitoneOn ⟨hw,h₁.trans_lt hla'⟩ ⟨hl,hla'⟩ h₁
    · exact b.height_right.monotoneOn han' (han'.trans_le h₁) h₁
  have hFle : b.F w ≤ b.F (z.n t) := by
    unfold Profile.height at hFh
    linarith only [hFh]
  have hd := Chemical.shift_of_match b hl hla' han' (hwF.trans_le hFle) heH
  refine ⟨hd,?_⟩
  rcases hwout with h₁|h₁
  · exact h₁.trans_lt hla
  have hh : b.H (z.n t) ≤ b.H w := by
    rcases h₁.lt_or_eq with ht'|ht'
    · exact (b.high_inc hρ' ht' hd (b.below_turn hw hwF)).le
    · exact le_of_eq (congrArg b.H ht')
  have hf := z.restoring_left (h.alpha_nonpos hd) _ hti
  rw [he,h.force hn han.ne',Profile.W] at hf
  rw [Profile.W] at hw0
  exfalso
  linarith only [hf,hw0,mul_le_mul_of_nonneg_left hh b.u_pos.le,
    mul_le_mul_of_nonneg_left hFle (gamma_bounds b.q_pos).1.le]

theorem Represents.extraRoot_pair_of_outside (h : Represents p b) (z : Saddle.Flights p)
    {t w : ℝ} (ht : t ∈ Ioo 0 (min z.i.h z.e.h))
    (he : Saddle.W p (z.l t) = Saddle.W p (z.n t))
    (hw : 0 < w) (hwe : p.R w = 0) (hwout : w ≤ z.l t ∨ z.n t ≤ w)
    {m n : Plane} (hm : 0 < m.2) (hn : n.2 < 0)
    (hu : m ∈ p.field.marks) (hl : n ∈ p.field.marks) :
    (p.field.nest m).encard = 1 ∧ (p.field.nest n).encard = 1 := by
  obtain ⟨hd, hwa⟩ := h.outside_low z ht he hw hwe hwout
  exact h.extraRoot_pair hd hw hwa hwe hm hn hu hl

end FourCycles.Positive
