import Fast

/-!
On a pre-crest interval the forcing derivative is positive. The weighted
first derivatives of the two filters consequently have a simple sign
pattern. Two applications of the mean value theorem locate a point of
strictly positive first-filter derivative before the minimum.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Set Real Function Filter

private def weighted (k : ℝ) (f g : Path) (t : ℝ) := exp (k*t) * (f t-k*g t)

private theorem dweight {k : ℝ} {f g F : Path}
    (df : ∀ t, HasDerivAt f (F t) t)
    (dg : ∀ t, HasDerivAt g (f t-k*g t) t) (t : ℝ) :
    HasDerivAt (weighted k f g) (exp (k*t)*F t) t := by
  apply ((((hasDerivAt_id' t).const_mul k).exp).mul
    ((df t).sub ((dg t).const_mul k))).congr_deriv
  simp only [Pi.sub_apply]
  ring

private theorem mvt {x y : ℝ} {f g : Path} (df : ∀ t, HasDerivAt f (g t) t)
    (lt : x < y) : ∃ c ∈ Ioo x y, g c = (f y-f x)/(y-x) := by
  have cf := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  exact exists_hasDerivAt_eq_slope f g lt cf.continuousOn fun t _ => df t

private theorem increase {x y : ℝ} {f g : Path} (df : ∀ t, HasDerivAt f (g t) t)
    (lt : x < y) (pos : ∀ t ∈ Ioo x y, 0 < g t) : f x < f y := by
  obtain ⟨c,hc,eq⟩ := mvt df lt
  have h := (pos c hc).trans_eq eq
  rw [lt_div_iff₀ (sub_pos.mpr lt),zero_mul] at h
  exact sub_pos.mp h

/-- Locate a low minimum before the crest at time zero. -/
private theorem bottom {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) {B : ℝ} (hb : B < 1) (low : ∃ t, w t < B) :
    ∃ k l, k < l ∧ l < 0 ∧ w l < B ∧ w k = 1 ∧ v l - h*w l = 0 ∧
      ∀ t ∈ Ioo k 0, w t < 1 := by
  obtain ⟨k,hk,_,wk,left,right⟩ := z.swing
  obtain ⟨t,ht⟩ := low
  obtain ⟨x,hx,e⟩ := z.pw.exists_mem_Ioc z.posT t k
  have wx : w x < B := e.symm.trans_lt ht
  have xn : x ≤ 0 := by
    by_contra! he
    rcases hx.2.eq_or_lt with eq|lt
    · rw [eq,z.pw k,wk] at wx
      exact hb.asymm wx
    · linarith only [right x ⟨he,lt⟩,wx,hb]
  have cw := continuous_iff_continuousAt.mpr fun t => (z.dw t).continuousAt
  obtain ⟨l,hl,mn⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hk.le) cw.continuousOn
  have wl := (mn (show x ∈ Icc k 0 from ⟨hx.1.le,xn⟩)).trans_lt wx
  have kl : k < l := hl.1.lt_of_ne (by
    intro eq
    rw [← eq,wk] at wl
    exact hb.asymm wl)
  have ln : l < 0 := hl.2.lt_of_ne (by
    intro eq
    rw [eq,z.w0] at wl
    exact hb.asymm wl)
  exact ⟨k,l,kl,ln,wl,wk,(mn.isLocalMin (Icc_mem_nhds kl ln)).hasDerivAt_eq_zero (z.dw l),left⟩

/-- The last minimum of w before the crest is strict. Its right-hand
branch is strictly increasing. The proof works for any real rates. -/
theorem rise_low {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (_hh : 0 < h) (_ha : h ≤ a) {B : ℝ} (hb : B < 1) (low : ∃ t, w t < B) :
    ∃ l, l ≤ 0 ∧ w l < B ∧ v l - h*w l = 0 ∧
      (∀ t ∈ Ioo l 0, 0 < v t - h*w t) ∧ a*h*w l < u l := by
  obtain ⟨k,l,kl,ln,wl,wk,r0,left⟩ := z.bottom hb low
  obtain ⟨s,hs,es⟩ := mvt z.dw kl
  have ns : v s-h*w s < 0 := by
    rw [es]
    exact div_neg_of_neg_of_pos (by linarith only [wl,wk,hb]) (sub_pos.mpr kl)
  have ws : weighted h v w s < 0 := mul_neg_of_pos_of_neg (exp_pos _) ns
  have zl : weighted h v w l = 0 := by rw [weighted,r0,mul_zero]
  have dW := dweight z.dv z.dw
  have dV := dweight z.du z.dv
  obtain ⟨q,hq,eq⟩ := mvt dW hs.2
  have qpos : 0 < u q - a*v q := by
    exact pos_of_mul_pos_right (eq.trans_gt
      (div_pos (sub_pos.mpr (ws.trans_eq zl.symm)) (sub_pos.mpr hs.2))) (exp_pos _).le
  have power (x : ℝ) (hx : x ∈ Ico l 0) : 0 < u x - a*v x := by
    have qq := hq.2.trans_le hx.1
    have i : weighted a u v q < weighted a u v x := by
      apply increase dV qq
      intro y hy
      exact mul_pos (exp_pos _) (mul_pos (sub_pos.mpr (left y
        ⟨hs.1.trans (hq.1.trans hy.1),hy.2.trans hx.2⟩)) (z.pos y).1)
    have positive : 0 < weighted a u v q := mul_pos (exp_pos _) qpos
    exact pos_of_mul_pos_right (positive.trans i) (exp_pos _).le
  refine ⟨l,ln.le,wl,r0,?_,?_⟩
  · intro t ht
    have i : weighted h v w l < weighted h v w t := by
      apply increase dW ht.1
      intro y hy
      exact mul_pos (exp_pos _) (power y ⟨hy.1.le,hy.2.trans ht.2⟩)
    exact pos_of_mul_pos_right (zl.symm.trans_lt i) (exp_pos _).le
  · have p := power l ⟨le_rfl,ln⟩
    rw [sub_eq_zero.mp r0] at p
    rw [mul_assoc]
    exact sub_pos.mp p

theorem rise {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (low : ∃ t, w t < 5/100) :
    ∃ l, l ≤ 0 ∧ w l < 5/100 ∧ v l - h*w l = 0 ∧
      (∀ t ∈ Ioo l 0, 0 < v t - h*w t) ∧ a*h*w l < u l :=
  z.rise_low hh ha (by norm_num : (5:ℝ)/100 < 1) low

theorem initial_rise {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (low : ∃ t, w t < 2/11) :
    ∃ l, l ≤ 0 ∧ w l < 2/11 ∧ v l - h*w l = 0 ∧
      (∀ t ∈ Ioo l 0, 0 < v t - h*w t) ∧ a*h*w l < u l :=
  z.rise_low hh ha (by norm_num : (2:ℝ)/11 < 1) low

#print axioms rise_low
#print axioms initial_rise
#print axioms rise
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
