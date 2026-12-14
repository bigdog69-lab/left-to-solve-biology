import SixLower

/-!
# Five channels require a product with at least five molecules

A single 2X channel with both increments positive and product size at
most four must have equal increments. A single 2Y channel with positive
X increment has Y increment at most its X increment. Together with a
single negative mixed channel these inequalities forbid opposite
rotations in the direction (1,1) at the two ordered equilibria.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three

theorem Ordered.diagonal {F : FourCycles.Field} {p q : Plane} (h : Ordered F p q)
    (hm : F.X.xy = F.Y.xy) : F.X.xx < F.Y.xx ∨ F.X.yy < F.Y.yy := by
  have hn : ((1,1) : Plane) ≠ 0 := by simp
  have hp := neg_of_mul_pos_right (good_rotation h.hp hn) h.px.le
  have hq := pos_of_mul_pos_right (good_rotation h.hq hn) h.qx.le
  by_contra! hh
  simp only [Field.rotation,Poly.tangent,Poly.dx,Poly.dy,hm] at hp hq
  linarith only [hp,hq,mul_nonneg (sub_nonneg.mpr hh.1) (sub_pos.mpr h.hx).le,
    mul_nonneg (sub_nonneg.mpr hh.2) (sub_pos.mpr h.hy).le]

private theorem cap_xx {rs : List Reaction} (hm : mult rs .xx = 1)
    (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 4)
    (hx : 0 < (network rs).X.xx) : (network rs).Y.xx ≤ (network rs).X.xx := by
  obtain ⟨r,l,hr,he,hp,hl⟩ := single hm
  have ha : (network l).X.xx = 0 := (absent hl).1
  have hb : (network l).Y.xx = 0 := (absent hl).2
  rw [network_perm hp] at hx ⊢
  simp [network,plus,one,he,counts,ha,hb] at hx ⊢
  have hu : (2:ℝ) < r.dst.1 := by
    by_contra! hn
    exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos r.pos.le (sub_nonpos.mpr hn))
  have hv : 2 < r.dst.1 := by exact_mod_cast hu
  have hw := hs r hr
  apply mul_le_mul_of_nonneg_left _ r.pos.le
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (show r.dst.2 + 2 ≤ r.dst.1 by omega)

private theorem cap_yy {rs : List Reaction} (hm : mult rs .yy = 1)
    (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 4)
    (hx : 0 < (network rs).X.yy) : (network rs).Y.yy ≤ (network rs).X.yy := by
  obtain ⟨r,l,hr,he,hp,hl⟩ := single hm
  have ha : (network l).X.yy = 0 := (absent hl).1
  have hb : (network l).Y.yy = 0 := (absent hl).2
  rw [network_perm hp] at hx ⊢
  simp [network,plus,one,he,counts,ha,hb] at hx ⊢
  have hu : 0 < (r.dst.1:ℝ) := by
    by_contra! hn
    exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos r.pos.le hn)
  have hv : 0 < r.dst.1 := by exact_mod_cast hu
  have hw := hs r hr
  apply mul_le_mul_of_nonneg_left _ r.pos.le
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show r.dst.2 ≤ r.dst.1 + 2 by omega)

private theorem cap_count {rs : List Reaction} {p q : Plane}
    (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 4) (h : Ordered (network rs) p q) :
    6 ≤ rs.length := by
  by_contra! hl
  have hu : mult rs .xx ≠ 0 := fun hz => h.first_square.ne' (absent (zero_mult hz)).1
  have hv : mult rs .xy ≠ 0 := fun hz => h.xy.ne (absent (zero_mult hz)).1
  have hw : mult rs .empty ≠ 0 := fun hz => h.c.ne' (absent (zero_mult hz)).2
  have hsum := total rs
  have h₁ : mult rs .x + mult rs .y ≠ 0 := by
    intro he
    have hx := absent (zero_mult (show mult rs .x = 0 by omega))
    have hy := absent (zero_mult (show mult rs .y = 0 by omega))
    exact h.need_linear ⟨hx.1,hy.1,hx.2,hy.2⟩
  have h₂ : 2 ≤ mult rs .x + mult rs .y + mult rs .yy := by
    by_cases hy : mult rs .yy = 0
    · have ht := missing_yy h.first_square h.xy h.py h.hp.1 h.mp (absent (zero_mult hy)).1
      have hx : mult rs .x ≠ 0 := fun hz => ht.1.ne (absent (zero_mult hz)).1
      have he : mult rs .y ≠ 0 := fun hz => ht.2.ne' (absent (zero_mult hz)).1
      omega
    omega
  have h₃ := h.diagonal (mixed_eq (by omega) h.xy h.yx)
  have h₄ := h₃.resolve_left (cap_xx (by omega) hs h.first_square).not_gt
  rcases h.signs.yy.eq_or_lt with hz|hc
  · have ht := missing_yy h.first_square h.xy h.py h.hp.1 h.mp hz.symm
    have hx : mult rs .x ≠ 0 := fun he => ht.1.ne (absent (zero_mult he)).1
    have hy : mult rs .y ≠ 0 := fun he => ht.2.ne' (absent (zero_mult he)).1
    have hn := absent (zero_mult (show mult rs .yy = 0 by omega))
    exact h₄.ne (hn.1.trans hn.2.symm)
  have hy : mult rs .yy ≠ 0 := fun hz => hc.ne' (absent (zero_mult hz)).1
  exact h₄.not_ge (cap_yy (by omega) hs hc)

theorem four_cap_foci {rs : List Reaction} (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 4)
    {a b : Plane} (ha : a ∈ (network rs).good) (hb : b ∈ (network rs).good)
    (hpa : Pos a) (hpb : Pos b) (hne : a ≠ b) : 6 ≤ rs.length := by
  obtain ⟨e,p,q,h⟩ := occupy ha hb hpa hpb hne
  have hs : ∀ r ∈ ordered e rs, r.dst.1+r.dst.2 ≤ 4 := by
    cases e
    · exact hsize
    simp only [ordered,ite_true]
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    simpa [Three.flip,add_comm] using hsize a ha
  exact (cap_count hs h).trans_eq (ordered_len rs e)

theorem four_cap (rs : List Reaction) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 4)
    (h : Separated (flow rs)) : 6 ≤ rs.length := by
  obtain ⟨_,_,ha,hb,hpa,hpb,hne⟩ := marked_pair rs h
  exact four_cap_foci hsize ((disk_marks _).subset_good ha) ((disk_marks _).subset_good hb)
    hpa hpb hne

#print axioms Chemical.Nests.four_cap_foci
#print axioms Chemical.Nests.four_cap
end Chemical.Nests
