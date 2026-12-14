import ExtraRoot

/-! # The root displacement at a match with positive primitive

When the primitive is positive on the right wing, the base factor in
the force is strictly increasing between the two matched positions.
A nonpositive displacement would strictly separate the two forces.
-/
namespace Chemical
open FourCycles.Positive
noncomputable section

theorem shift_of_match (p : Profile) {l n : ℝ} (hl : 0 < l) (hla : l < p.A)
    (han : p.A < n) (hn : 0 < p.F n) (hh : p.H l = p.H n) : 0 < p.d := by
  have hlp := mul_pos (Real.rpow_pos_of_pos hl p.k) (p.R_pos hl)
  have hnp := p.A_pos.trans han
  have hrp := mul_pos (Real.rpow_pos_of_pos hnp p.k) (p.R_pos hnp)
  have hb := p.product_inc hl (hla.trans han) (p.below_turn hnp hn)
  by_contra! hd
  have hq : p.Q l ≤ 1 := by
    rw [p.Q_left hla]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr hla).le)
  have hq' : 1 ≤ p.Q n := by
    rw [p.Q_right han]
    linarith only [div_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr han).le]
  rw [Profile.H, Profile.H, Profile.Ψ, Profile.Ψ, ← mul_assoc, ← mul_assoc] at hh
  exact hh.not_lt ((mul_le_of_le_one_right hlp.le hq).trans_lt
    (hb.trans_le (le_mul_of_one_le_right hrp.le hq')))

end
end Chemical
