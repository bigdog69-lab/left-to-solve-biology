import Fast

/-! U3. Recover the crest and rising-arc estimates directly in fast time.
Two increasing functions replace a change of variable through the point
where w' vanishes. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Real Set

private theorem mono {f d : ℝ → ℝ} {l r : ℝ}
    (df : ∀ x, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Icc l r, 0 ≤ d x) : MonotoneOn f (Icc l r) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d)
    (convex_Icc l r) cf.continuousOn
    (fun x _ => (df x).hasDerivWithinAt) (fun x hx => hp x (interior_subset hx))

/-- The last rising-branch barrier gives a lower bound for the height
and the upward velocity at the crest, as well as the linear barrier
starting at the crossing of one tenth used in U4 and U5. -/
theorem crest_bound {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) {l : ℝ}
    (hl : l ≤ 0) (hlw : w l ≤ 5/100) (hlr : v l-h*w l = 0)
    (hr : ∀ t ∈ Icc l 0, 0 ≤ v t-h*w t)
    (bar : ∀ t ∈ Icc l 0, 5/100 ≤ w t →
      95/100*(w t-5/100)-274/1000*(w t-5/100)^2 ≤ v t-h*w t) :
    35/100 ≤ u 0 ∧ 655/1000 ≤ v 0-h*w 0 ∧
      ∃ σ ∈ Icc l 0, w σ = 1/10 ∧ ∀ t ∈ Icc σ 0,
        w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ v t-h*w t := by
  let r := fun t => v t-h*w t
  let F := fun t => u t-(1-w t)*r t
  let J := fun t => w t-5/100
  let B := fun t => 95/100*J t-274/1000*J t^2
  let G := fun t => F t-95/100*J t^2/2+274/1000*J t^3/3
  have hw := mono z.dw hr
  have hzero : (0:ℝ) ∈ Icc l 0 := ⟨hl,le_rfl⟩
  have upper (x : ℝ) (hx : x ∈ Icc l 0) : w x ≤ 1 :=
    (hw hx hzero hx.2).trans_eq z.w0
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (z.dw t).continuousAt
  obtain ⟨b,hb,wb⟩ := intermediate_value_Icc hl cw.continuousOn
    (show (5:ℝ)/100 ∈ Icc (w l) (w 0) from ⟨hlw,by rw [z.w0]; norm_num⟩)
  have dr (x : ℝ) : HasDerivAt r (u x-(a+h)*r x-a*h*w x) x := by
    apply ((z.dv x).sub ((z.dw x).const_mul h)).congr_deriv
    unfold r
    ring
  let D := fun x => (1-w x)*((a+h)*r x+a*h*w x)
  have hd (x : ℝ) (hx : x ∈ Icc l 0) : 0 ≤ D x := by
    have pw := (z.pos x).2.2
    have pr : 0 ≤ r x := hr _ hx
    have pa := hh.trans_le ha
    exact mul_nonneg (sub_nonneg.mpr (upper x hx)) (by positivity)
  have dF (x : ℝ) : HasDerivAt F (r x^2 + D x) x := by
    apply ((z.du x).sub (((z.dw x).const_sub 1).mul (dr x))).congr_deriv
    unfold D r
    ring
  have dG (x : ℝ) : HasDerivAt G (r x*(r x-B x)+D x) x := by
    have dJ : HasDerivAt J (r x) x := (z.dw x).sub_const (5/100)
    apply (((dF x).sub (((dJ.pow 2).const_mul (95/100)).div_const 2)).add
      (((dJ.pow 3).const_mul (274/1000)).div_const 3)).congr_deriv
    unfold B
    ring
  have mF := mono dF (fun x hx => add_nonneg (sq_nonneg _) (hd x hx))
  have mG : MonotoneOn G (Icc b 0) := by
    apply mono dG
    intro x hx
    have hy : x ∈ Icc l 0 := ⟨hb.1.trans hx.1,hx.2⟩
    have hx' : 5/100 ≤ w x := wb.ge.trans (hw hb hy hx.1)
    exact add_nonneg (mul_nonneg (hr x hy) (sub_nonneg.mpr (bar x hy hx'))) (hd x hy)
  have first := mF (show l ∈ Icc l 0 from ⟨le_rfl,hl⟩) hb hb.1
  have second := mG (show b ∈ Icc b 0 from ⟨le_rfl,hb.2⟩)
    (show (0:ℝ) ∈ Icc b 0 from ⟨hb.2,le_rfl⟩) hb.2
  have low : 35/100 ≤ u 0 := by
    dsimp only [G,J] at second
    unfold F at first second
    rw [show r l = 0 from hlr,wb] at first
    rw [wb,z.w0] at second
    linarith only [first,second,(z.pos l).1]
  have rc : 655/1000 ≤ v 0-h*w 0 := by
    apply le_trans _ (bar 0 hzero (by rw [z.w0]; norm_num))
    rw [z.w0]
    norm_num
  obtain ⟨σ,hσ,eσ⟩ := intermediate_value_Icc hl cw.continuousOn
    (show (1:ℝ)/10 ∈ Icc (w l) (w 0) from ⟨by linarith,by rw [z.w0]; norm_num⟩)
  refine ⟨low,rc,σ,hσ,eσ,?_⟩
  intro x hx
  have hy : x ∈ Icc l 0 := ⟨hσ.1.trans hx.1,hx.2⟩
  have he : 1/10 ≤ w x := eσ.ge.trans (hw hσ hy hx.1)
  have hu := upper x hy
  have hp : 5/100 ≤ w x := by linarith only [he]
  refine ⟨⟨he,hu⟩, le_trans ?_ (bar x hy hp)⟩
  have h' : 0 ≤ 95/100-274/1000*(w x-5/100)-68/100 := by linarith only [hu]
  linarith only [mul_nonneg h' (sub_nonneg.mpr hp)]

#print axioms crest_bound
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
