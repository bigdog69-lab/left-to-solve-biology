import Bridge

/-!
The reversed cone comparison in C1. A single exponential factor reduces
preservation of all three inequalities to a test at a negative minimum.
Periodicity then forces equality of the trajectories throughout.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Cone
open Set Filter Topology Function

def Z (b m : ℝ) (v a : Path) (t : ℝ) := m - v t - a t / b

private def weight (K : ℝ) (f : Path) (t : ℝ) := Real.exp (K*t)*f t

private theorem min_right {T : ℝ} {f : Path} {t d : ℝ} (h : IsMinOn f (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) (ht' : t < T) (hd : HasDerivAt f d t) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr ht'))] with r hr hrt
  change 0 < r at hr
  change r < T - t at hrt
  simp only [smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr hr).le (sub_nonneg.mpr
    (isMinOn_iff.mp h (t+r) ⟨add_nonneg ht.1 hr.le, by linarith only [hrt]⟩))

private theorem minimum {T : ℝ} {f : Path} (hf : Continuous f) (hT : 0 < T) (K : ℝ) :
    ∃ t ∈ Icc 0 T, IsMinOn (weight K f) (Icc 0 T) t := by
  have hc : Continuous (weight K f) := (continuous_const.mul continuous_id).rexp.mul hf
  exact isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn

private theorem lower {T : ℝ} {K : ℝ} {f g A B : Path} {t s : ℝ}
    (df : ∀ x, HasDerivAt f (A x*f x - B x*g x) x)
    (hB : ∀ x, 0 ≤ B x) (hK : ∀ x ∈ Icc 0 T, B x < K + A x)
    (pos : 0 ≤ f T) (ht : t ∈ Icc 0 T)
    (hmin : IsMinOn (weight K f) (Icc 0 T) t)
    (hmin' : IsMinOn (weight K g) (Icc 0 T) s)
    (hn : weight K f t < 0) : weight K g s < weight K f t := by
  have ht' : t < T := ht.2.lt_of_ne fun e => by
    rw [e] at hn
    exact hn.not_ge (mul_nonneg (Real.exp_pos _).le pos)
  have der : HasDerivAt (weight K f)
      ((K+A t)*weight K f t - B t*weight K g t) t := by
    apply (((((hasDerivAt_id' t).const_mul K).exp)).mul (df t)).congr_deriv
    simp only [weight]
    ring
  have nn := min_right hmin ht ht' der
  by_contra! bad
  have he := mul_le_mul_of_nonneg_left (bad.trans (isMinOn_iff.mp hmin' t ht)) (hB t)
  exact (mul_lt_mul_of_neg_right (hK t ht) hn).not_ge
    (he.trans (sub_nonneg.mp nn))

/-- Forward derivatives have negative cross-terms. Preserving order is
therefore a comparison from the final time to earlier times. -/
theorem interval {T b : ℝ} {P Q R A B : Path}
    (hT : 0 < T) (hb : 0 < b) (hb' : b < 1)
    (hP : 0 ≤ P T) (hQ : 0 ≤ Q T) (hR : 0 ≤ R T)
    (cA : Continuous A) (cB : Continuous B) (posB : ∀ t, 0 ≤ B t)
    (dP : ∀ t, HasDerivAt P (A t*P t - B t*R t) t)
    (dQ : ∀ t, HasDerivAt Q ((b-1)*Q t - (1-b)*P t) t)
    (dR : ∀ t, HasDerivAt R (-b*R t - b*Q t) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ P t ∧ 0 ≤ Q t ∧ 0 ≤ R t := by
  obtain ⟨t,_,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hT.le) (cB.sub cA).continuousOn
  let K := max 3 (B t - A t + 1)
  have hK : ∀ x ∈ Icc 0 T, B x < K + A x := by
    intro x hx
    have h1 : B x - A x ≤ B t - A t := isMaxOn_iff.mp hm x hx
    have h2 : B t - A t + 1 ≤ K := le_max_right _ _
    linarith only [h1,h2]
  have hk : 3 ≤ K := le_max_left _ _
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun x => (dP x).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr fun x => (dQ x).continuousAt
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun x => (dR x).continuousAt
  obtain ⟨x,hx,mx⟩ := minimum cP hT K
  obtain ⟨y,hy,my⟩ := minimum cQ hT K
  obtain ⟨z,hz,mz⟩ := minimum cR hT K
  have lp := lower dP posB hK hP hx mx mz
  have lq := lower (A := fun _ => b-1) (B := fun _ => 1-b) dQ
    (fun _ => (sub_pos.mpr hb').le) (fun _ _ => by linarith only [hb,hk])
    hQ hy my mx
  have lr := lower (A := fun _ => -b) (B := fun _ => b) dR
    (fun _ => hb.le) (fun _ _ => by linarith only [hb',hk])
    hR hz mz my
  have nx : 0 ≤ weight K P x := by
    by_contra! hn
    have zlt := lp hn
    have ylt := lr (zlt.trans hn)
    have xlt := lq (ylt.trans (zlt.trans hn))
    exact (xlt.trans ylt).not_ge zlt.le
  have ny : 0 ≤ weight K Q y := le_of_not_gt (fun h => nx.not_gt ((lq h).trans h))
  have nz : 0 ≤ weight K R z := le_of_not_gt (fun h => ny.not_gt ((lr h).trans h))
  intro t ht
  have nn {f : Path} {u : ℝ} (hu : 0 ≤ weight K f u)
      (h : IsMinOn (weight K f) (Icc 0 T) u) : 0 ≤ f t :=
    nonneg_of_mul_nonneg_right (hu.trans (isMinOn_iff.mp h t ht)) (Real.exp_pos _)
  exact ⟨nn nx mx,nn ny my,nn nz mz⟩

private theorem preserve {T b : ℝ} {P Q R A B : Path}
    (hT : 0 < T) (hb : 0 < b) (hb' : b < 1)
    (pP : Periodic P T) (pQ : Periodic Q T) (pR : Periodic R T)
    (hP : 0 ≤ P 0) (hQ : 0 ≤ Q 0) (hR : 0 ≤ R 0)
    (cA : Continuous A) (cB : Continuous B) (posB : ∀ t, 0 ≤ B t)
    (dP : ∀ t, HasDerivAt P (A t*P t - B t*R t) t)
    (dQ : ∀ t, HasDerivAt Q ((b-1)*Q t - (1-b)*P t) t)
    (dR : ∀ t, HasDerivAt R (-b*R t - b*Q t) t) :
    (∀ t, 0 ≤ P t) ∧ (∀ t, 0 ≤ Q t) ∧ (∀ t, 0 ≤ R t) := by
  have atT {f : Path} (p : Periodic f T) (h : 0 ≤ f 0) : 0 ≤ f T := by
    have e : f T = f 0 := by simpa using p 0
    exact h.trans_eq e.symm
  have h := interval hT hb hb' (atT pP hP) (atT pQ hQ) (atT pR hR) cA cB posB dP dQ dR
  have nn {f : Path} (p : Periodic f T) (hf : ∀ t ∈ Icc 0 T, 0 ≤ f t) (x : ℝ) : 0 ≤ f x := by
    obtain ⟨y,hy,he⟩ := p.exists_mem_Ioc hT x 0
    rw [he]
    exact hf y ⟨hy.1.le,by simpa using hy.2⟩
  exact ⟨nn pP (fun t ht => (h t ht).1), nn pQ (fun t ht => (h t ht).2.1),
    nn pR (fun t ht => (h t ht).2.2)⟩

private theorem vanishes {T : ℝ} {f g : Path} (hT : 0 < T) (pf : Periodic f T)
    (df : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, g t ≤ 0) (t : ℝ) : g t = 0 := by
  have dec := antitone_of_hasDerivAt_nonpos df hg
  have mn : IsLocalMin f t := by
    apply Eventually.of_forall
    intro y
    obtain ⟨z,hz,he⟩ := pf.exists_mem_Ioc hT y (t-T)
    have ht : z ≤ t := by simpa using hz.2
    exact (dec ht).trans_eq he.symm
  exact mn.hasDerivAt_eq_zero (df t)

private theorem force {T b : ℝ} {P Q R A B : Path}
    (hT : 0 < T) (hb : 0 < b) (hb' : b < 1)
    (pP : Periodic P T) (pQ : Periodic Q T) (pR : Periodic R T)
    (hP : 0 ≤ P 0) (hQ : 0 ≤ Q 0) (hR : 0 ≤ R 0)
    (cA : Continuous A) (cB : Continuous B) (posB : ∀ t, 0 ≤ B t)
    (dP : ∀ t, HasDerivAt P (A t*P t - B t*R t) t)
    (dQ : ∀ t, HasDerivAt Q ((b-1)*Q t - (1-b)*P t) t)
    (dR : ∀ t, HasDerivAt R (-b*R t - b*Q t) t) (t : ℝ) :
    P t = 0 ∧ Q t = 0 ∧ R t = 0 := by
  obtain ⟨p,q,r⟩ := preserve hT hb hb' pP pQ pR hP hQ hR cA cB posB dP dQ dR
  have eq := vanishes hT pQ dQ (fun x => sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb'.le) (q x)).trans
      (mul_nonneg (sub_nonneg.mpr hb'.le) (p x)))) t
  have er := vanishes hT pR dR (fun x => sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (r x)).trans
      (mul_nonneg hb.le (q x)))) t
  have eq' : (1-b)*(P t + Q t) = 0 := by linear_combination -eq
  have er' : b*(R t + Q t) = 0 := by linear_combination -er
  have pq := (mul_eq_zero.mp eq').resolve_left (sub_pos.mpr hb').ne'
  have rq := (mul_eq_zero.mp er').resolve_left hb.ne'
  exact ⟨by linarith only [pq,q t,p t],by linarith only [pq,q t,p t],
    by linarith only [rq,r t,q t]⟩

private structure Solution (b m T : ℝ) (X v z : Path) : Prop where
  x : ∀ t, 0 < X t
  pX : Periodic X T
  pv : Periodic v T
  pz : Periodic z T
  dX : ∀ t, HasDerivAt X (v t*X t) t
  dv : ∀ t, HasDerivAt v (b*(m-v t-z t)) t
  dz : ∀ t, HasDerivAt z ((1-b)*(X t-z t)) t

private theorem compare_sol {T b m : ℝ} {X₁ v₁ z₁ X₂ v₂ z₂ : Path}
    (hT : 0 < T) (hb : 0 < b) (hb' : b < 1)
    (d : Solution b m T X₁ v₁ z₁) (e : Solution b m T X₂ v₂ z₂)
    (hx : X₁ 0 ≤ X₂ 0) (hv : v₂ 0 ≤ v₁ 0) (hz : z₂ 0 ≤ z₁ 0)
    (t : ℝ) : X₁ t = X₂ t ∧ v₁ t = v₂ t ∧ z₁ t = z₂ t := by
  let P := X₂ - X₁
  let Q := z₁ - z₂
  let R := v₁ - v₂
  have dP (x : ℝ) : HasDerivAt P (v₂ x*P x - X₁ x*R x) x := by
    apply ((e.dX x).sub (d.dX x)).congr_deriv
    simp only [P,R,Pi.sub_apply]
    ring
  have dQ (x : ℝ) : HasDerivAt Q ((b-1)*Q x - (1-b)*P x) x := by
    apply ((d.dz x).sub (e.dz x)).congr_deriv
    simp only [P,Q,Pi.sub_apply]
    ring
  have dR (x : ℝ) : HasDerivAt R (-b*R x - b*Q x) x := by
    apply ((d.dv x).sub (e.dv x)).congr_deriv
    simp only [Q,R,Pi.sub_apply]
    ring
  obtain ⟨p,q,r⟩ := force hT hb hb' (e.pX.sub d.pX) (d.pz.sub e.pz) (d.pv.sub e.pv)
    (sub_nonneg.mpr hx) (sub_nonneg.mpr hz) (sub_nonneg.mpr hv)
    (continuous_iff_continuousAt.mpr fun x => (e.dv x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (d.dX x).continuousAt)
    (fun x => (d.x x).le) dP dQ dR t
  exact ⟨(sub_eq_zero.mp p).symm,sub_eq_zero.mp r,sub_eq_zero.mp q⟩

private theorem solution {X v a : Path} {T b m : ℝ} (hb : 0 < b) (c : ScalarCycle m b b 1 (1-b) X v a)
    (pp : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t) :
    Solution b m T X v (Z b m v a) where
  x := fun t => (c.1 t).1
  pX := fun t => (pp t).1
  pv := fun t => (pp t).2.1
  pz := by intro t; rw [Z,Z,(pp t).2.1,(pp t).2.2]
  dX := fun t => (c.2.1 t).1
  dv := by
    intro t
    apply (c.2.1 t).2.1.congr_deriv
    unfold Z
    field_simp
    ring
  dz := by
    intro t
    apply (((c.2.1 t).2.1.const_sub m).sub ((c.2.1 t).2.2.div_const b)).congr_deriv
    unfold Z
    field_simp
    ring

private theorem shift {X v : Path} {T b m : ℝ} {z : Path} (d : Solution b m T X v z) (s : ℝ) :
    Solution b m T (fun t => X (s+t)) (fun t => v (s+t)) (fun t => z (s+t)) where
  x := fun t => d.x (s+t)
  pX := by intro t; simp only [← add_assoc, d.pX (s+t)]
  pv := by intro t; simp only [← add_assoc, d.pv (s+t)]
  pz := by intro t; simp only [← add_assoc, d.pz (s+t)]
  dX := by
    intro t
    apply ((d.dX (s+t)).comp t ((hasDerivAt_id' t).const_add s)).congr_deriv
    exact mul_one _
  dv := by
    intro t
    apply ((d.dv (s+t)).comp t ((hasDerivAt_id' t).const_add s)).congr_deriv
    exact mul_one _
  dz := by
    intro t
    apply ((d.dz (s+t)).comp t ((hasDerivAt_id' t).const_add s)).congr_deriv
    exact mul_one _

/-- At two phases the reversed weak order implies identity of all
concentrations throughout. In particular the projection onto X,v is
injective modulo a common period. -/
theorem phases {X v a : Path} {b m : ℝ} (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) {s t : ℝ} (hx : X s ≤ X t)
    (hv : v t ≤ v s) (hz : Z b m v a t ≤ Z b m v a s) :
    ∀ r, X (s+r) = X (t+r) ∧ v (s+r) = v (t+r) ∧ a (s+r) = a (t+r) := by
  obtain ⟨T,hT,pp⟩ := c.2.2.1
  have d := solution hb c pp
  intro r
  obtain ⟨x,y,z⟩ := compare_sol hT hb hb' (shift d s) (shift d t)
    (by simpa using hx) (by simpa using hv) (by simpa using hz) r
  refine ⟨x,y,?_⟩
  unfold Z at z
  have h : a (s+r)/b = a (t+r)/b := by linarith only [z,y]
  field_simp at h
  exact h

theorem projection {X v a : Path} {b m : ℝ} (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) {s t : ℝ} (hx : X s = X t)
    (hv : v t = v s) :
    ∀ r, X (s+r) = X (t+r) ∧ v (s+r) = v (t+r) ∧ a (s+r) = a (t+r) := by
  rcases le_total (Z b m v a t) (Z b m v a s) with h|h
  · exact phases hb hb' c hx.le hv.le h
  · intro r
    obtain ⟨x,y,z⟩ := phases hb hb' c hx.ge hv.ge h r
    exact ⟨x.symm,y.symm,z.symm⟩

private theorem equilibrium {T b m : ℝ} (hm : 1 < m) :
    Solution b m T (fun _ => m) (fun _ => 0) (fun _ => m) where
  x := fun _ => zero_lt_one.trans hm
  pX := fun _ => rfl
  pv := fun _ => rfl
  pz := fun _ => rfl
  dX := by intro t; simpa using hasDerivAt_const t m
  dv := by intro t; simpa using hasDerivAt_const t (0:ℝ)
  dz := by intro t; simpa using hasDerivAt_const t m

/-- A nonconstant cycle avoids both weak order cones at equilibrium. -/
theorem excludes {X v a : Path} {b m : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (s : ℝ) :
    ¬ ((X s ≤ m ∧ 0 ≤ v s ∧ m ≤ Z b m v a s) ∨ (m ≤ X s ∧ v s ≤ 0 ∧ Z b m v a s ≤ m)) := by
  obtain ⟨T,hT,pp⟩ := c.2.2.1
  have d := shift (solution hb c pp) s
  have hn (h : ∀ r, X (s+r) = m ∧ v (s+r) = 0 ∧ Z b m v a (s+r) = m) : False := by
    have e (t : ℝ) : X t = m ∧ v t = 0 ∧ a t = 0 := by
      have ht := h (t-s)
      rw [show s+(t-s) = t by ring] at ht
      obtain ⟨x,y,z⟩ := ht
      refine ⟨x,y,?_⟩
      unfold Z at z
      have hd : a t / b = 0 := by linarith only [z,y]
      exact (div_eq_zero_iff.mp hd).resolve_right hb.ne'
    obtain ⟨i,j,ne⟩ := c.2.2.2
    simp only [(e i).1,(e j).1,(e i).2.1,(e j).2.1,(e i).2.2,(e j).2.2,
      ne_eq,not_true_eq_false,or_self] at ne
  rintro (⟨hx,hv,hz⟩|⟨hx,hv,hz⟩)
  · exact hn (compare_sol hT hb hb' d (equilibrium hm) (by simpa using hx)
      (by simpa using hv) (by simpa using hz))
  · apply hn
    intro r
    obtain ⟨x,y,z⟩ := compare_sol hT hb hb' (equilibrium hm) d (by simpa using hx)
      (by simpa using hv) (by simpa using hz) r
    exact ⟨x.symm,y.symm,z.symm⟩

/-- A zero of v is transverse and on the indicated side of equilibrium. -/
theorem crest {X v a : Path} {b m : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) {s : ℝ} (hv : v s = 0) :
    (X s < m ∧ 0 < a s) ∨ (m < X s ∧ a s < 0) := by
  have h := excludes hm hb hb' c s
  have pos (hx : X s ≤ m) : 0 < a s := by
    by_contra! ha
    have hz : m ≤ Z b m v a s := by
      rw [Z,hv,sub_zero]
      linarith only [div_nonpos_of_nonpos_of_nonneg ha hb.le]
    exact h (.inl ⟨hx,hv.ge,hz⟩)
  have neg (hx : m ≤ X s) : a s < 0 := by
    by_contra! ha
    have hz : Z b m v a s ≤ m := by
      rw [Z,hv,sub_zero]
      exact sub_le_self _ (div_nonneg ha hb.le)
    exact h (.inr ⟨hx,hv.le,hz⟩)
  rcases lt_trichotomy (X s) m with h|h|h
  · exact .inl ⟨h,pos h.le⟩
  · exact ((pos h.le).not_ge (neg h.ge).le).elim
  · exact .inr ⟨h,neg h.le⟩

#print axioms phases
#print axioms projection
#print axioms excludes
#print axioms crest

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Cone
