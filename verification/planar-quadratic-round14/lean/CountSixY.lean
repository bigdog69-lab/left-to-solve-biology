import CountSix

/-!
# The last linear channel cannot yield more y than x

A positive net y output from y can exceed the x output only when
the product is pure y. The corresponding radial signs would be reversed.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three

theorem single_y {rs : List Reaction} (hm : mult rs .y = 1)
    (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hy : (network rs).X.y < (network rs).Y.y) : (network rs).X.y = 0 := by
  obtain ⟨r,l,hr,he,hp,hl⟩ := single hm
  have hx : (network l).X.y = 0 := (absent hl).1
  have hY : (network l).Y.y = 0 := (absent hl).2
  rw [network_perm hp] at hy ⊢
  simp [network,plus,one,he,counts,hx,hY] at hy ⊢
  have hu : (r.dst.1 : ℝ) + 1 < (r.dst.2 : ℝ) :=
    lt_sub_iff_add_lt.mp ((mul_lt_mul_iff_right₀ r.pos).mp hy)
  have hv : r.dst.1 + 1 < r.dst.2 := by exact_mod_cast hu
  have hs := hsize r hr
  simp [show r.dst.1 = 0 by omega]

theorem sparse6_y {rs : List Reaction} {p q : Plane}
    (hlen : rs.length ≤ 6) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hxx : 0 < (network rs).X.xx) (hg : 0 < (network rs).Y.xx)
    (h : Ordered (network rs) p q)
    (hc : 0 < (network rs).X.yy) :
    (network rs).Y.y ≤ (network rs).X.y := by
  by_contra! hn
  have hu := two_xx hsize hxx hg
  have hv : mult rs .xy ≠ 0 := fun hz => h.xy.ne (absent (zero_mult hz)).1
  have hw : mult rs .empty ≠ 0 := fun hz => h.c.ne' (absent (zero_mult hz)).2
  have h0 : mult rs .yy ≠ 0 := fun hz => hc.ne' (absent (zero_mult hz)).1
  have hsum := total rs
  have hz : mult rs .y ≠ 0 := by
    intro he
    have ha := absent (zero_mult he)
    rw [ha.1,ha.2] at hn
    exact lt_irrefl _ hn
  have he := single_y (show mult rs .y = 1 by omega) hsize hn
  have hx := absent (zero_mult (show mult rs .x = 0 by omega))
  have hp := h.rp
  have hq := h.rq
  rw [radial h.hp,he,hx.1,hx.2] at hp
  rw [radial h.hq,he,hx.1,hx.2] at hq
  rw [he] at hn
  have hd := mul_nonneg hn.le (sub_nonneg.mpr h.hy.le)
  have hf := mul_nonneg (show 0 ≤ 2 * (network rs).X.c from
    mul_nonneg (by norm_num) h.signs.Y) (sub_nonneg.mpr h.rot.le)
  have hpos := mul_pos h.mp.1 h.mq.1
  linarith only [hf, mul_nonneg hpos.le hd, mul_neg_of_neg_of_pos hp h.mq.1, mul_pos hq h.mp.1]

#print axioms Chemical.Nests.sparse6_y
end Chemical.Nests
