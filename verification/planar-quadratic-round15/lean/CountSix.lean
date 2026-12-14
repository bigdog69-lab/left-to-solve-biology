import Counts14
import Ordered14

/-!
# At most six reactions leave a single linear source

In the case with a y² term in the first equation, the two positive
x² coefficients, the mixed term, the constant and the y² term use at
least five channels. If x or y occurs, the last three of those sources
must each have just one reaction. In the other case two linear sources
are needed, so there is no y² reaction.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three

theorem mixed_eq {rs : List Reaction} (h : mult rs .xy = 1)
    (h1 : (network rs).X.xy < 0) (h2 : (network rs).Y.xy < 0) :
    (network rs).X.xy = (network rs).Y.xy := by
  obtain ⟨r,l,_,he,hp,hl⟩ := single h
  have hx : (network l).X.xy = 0 := (absent hl).1
  have hy : (network l).Y.xy = 0 := (absent hl).2
  rw [network_perm hp] at h1 h2 ⊢
  simp only [network,plus,one,he,counts,hx,hy,add_zero,Nat.cast_one] at h1 h2 ⊢
  have hu : (r.dst.1 : ℝ) < 1 := by
    by_contra! hn
    exact h1.not_ge (mul_nonneg r.pos.le (sub_nonneg.mpr hn))
  have hv : (r.dst.2 : ℝ) < 1 := by
    by_contra! hn
    exact h2.not_ge (mul_nonneg r.pos.le (sub_nonneg.mpr hn))
  have h3 : r.dst.1 < 1 := by exact_mod_cast hu
  have h4 : r.dst.2 < 1 := by exact_mod_cast hv
  rw [show r.dst.1 = r.dst.2 by omega]

theorem no_two_y {rs : List Reaction} (hm : mult rs .yy ≤ 1)
    (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hy : 0 < (network rs).X.yy) : (network rs).Y.yy ≤ 0 := by
  have h0 : mult rs .yy ≠ 0 := fun hn => hy.ne' (absent (zero_mult hn)).1
  obtain ⟨r,l,hr,he,hp,hl⟩ := single (show mult rs .yy = 1 by omega)
  have hx : (network l).X.yy = 0 := (absent hl).1
  have hY : (network l).Y.yy = 0 := (absent hl).2
  rw [network_perm hp] at hy ⊢
  simp [network,plus,one,he,counts,hx,hY] at hy ⊢
  have hu : 0 < (r.dst.1 : ℝ) := by
    by_contra! hn
    exact hy.not_ge (mul_nonpos_of_nonneg_of_nonpos r.pos.le hn)
  have hv : 0 < r.dst.1 := by exact_mod_cast hu
  have hs := hsize r hr
  exact mul_nonpos_of_nonneg_of_nonpos r.pos.le
    (sub_nonpos.mpr (by exact_mod_cast (show r.dst.2 ≤ 2 by omega)))

theorem sparse6 {rs : List Reaction} {p q : Plane}
    (hlen : rs.length ≤ 6) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hxx : 0 < (network rs).X.xx) (hg : 0 < (network rs).Y.xx)
    (h : Ordered (network rs) p q)
    (hl : ¬ ((network rs).X.x = 0 ∧ (network rs).X.y = 0 ∧ (network rs).Y.x = 0 ∧
      (network rs).Y.y = 0)) :
    let F := network rs
    F.Y.yy ≤ 0 ∧ (0 < F.X.yy →
      ((F.X.x = 0 ∧ F.Y.x = 0) ∨ (F.X.y = 0 ∧ F.Y.y = 0)) ∧ F.X.xy = F.Y.xy) := by
  have hu := two_xx hsize hxx hg
  have hv : mult rs .xy ≠ 0 := fun hz => h.xy.ne (absent (zero_mult hz)).1
  have hw : mult rs .empty ≠ 0 := fun hz => h.c.ne' (absent (zero_mult hz)).2
  have hsum := total rs
  have hz : mult rs .x + mult rs .y ≠ 0 := by
    intro hn
    have h1 := absent (zero_mult (show mult rs .x = 0 by omega))
    have h2 := absent (zero_mult (show mult rs .y = 0 by omega))
    exact hl ⟨h1.1,h2.1,h1.2,h2.2⟩
  by_cases hy : (network rs).X.yy = 0
  · have hw' := missing_yy hxx h.xy h.py h.hp.1 h.mp hy
    have h1 : mult rs .x ≠ 0 := fun ht => hw'.1.ne (absent (zero_mult ht)).1
    have h2 : mult rs .y ≠ 0 := fun ht => hw'.2.ne' (absent (zero_mult ht)).1
    have h3 := absent (zero_mult (show mult rs .yy = 0 by omega))
    exact ⟨h3.2.le,fun hh => (hh.ne' hy).elim⟩
  have h0 : mult rs .yy ≠ 0 := fun he => hy (absent (zero_mult he)).1
  refine ⟨no_two_y (by omega) hsize (lt_of_le_of_ne h.signs.yy (Ne.symm hy)),fun _ =>
    ⟨?_,mixed_eq (by omega) h.xy h.yx⟩⟩
  by_cases hx : mult rs .x = 0
  · exact Or.inl (absent (zero_mult hx))
  · exact Or.inr (absent (zero_mult (show mult rs .y = 0 by omega)))

/-- If there is no linear y term, a positive linear x term is forced
in the first equation. This follows just from the two radial signs. -/
theorem Ordered.x_linear {F : FourCycles.Field} {p q : Plane}
    (h : Ordered F p q) (h1 : F.X.y = 0) (h2 : F.Y.y = 0) : 0 < F.X.x := by
  by_contra! hn
  have hp := h.rp
  have hq := h.rq
  rw [radial h.hp,h1,h2] at hp
  rw [radial h.hq,h1,h2] at hq
  have hd := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr h.hy.le)
  have hj := mul_nonneg h.signs.x (sub_nonneg.mpr h.hx.le)
  have hf := mul_nonneg (show 0 ≤ 2 * F.X.c from mul_nonneg (by norm_num) h.signs.Y)
    (sub_nonneg.mpr h.rot.le)
  have hpos := mul_pos h.mp.1 h.mq.1
  linarith only [hf, mul_nonpos_of_nonneg_of_nonpos hpos.le hd, mul_nonneg hpos.le hj,
    mul_neg_of_neg_of_pos hp h.mq.1, mul_pos hq h.mp.1]

#print axioms Chemical.Nests.sparse6
#print axioms Chemical.Nests.Ordered.x_linear
end Chemical.Nests
