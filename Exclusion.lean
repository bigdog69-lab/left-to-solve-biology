import Basins

/-!
# Separation from the equilibrium on the section

The reversed order excludes two open cones for every positive forward
trajectory starting at v = 0. An explicit quadratic form on the unstable
projection is coercive off the cones. Its derivative is positive near the
equilibrium, so even subsequential approach to that equilibrium is excluded.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric
namespace Exclusion

/-- A last crossing argument with a comparison on the final interval. -/
private theorem barrier {g : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (h0 : g 0 ≤ c)
    (dec : ∀ s ∈ Icc 0 T, (∀ t ∈ Ioo s T, c < g t) → g T ≤ g s) : g T ≤ c := by
  have hc : IsCompact (Icc 0 T ∩ g ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,⟨hs,hs'⟩,hmax⟩ := hc.exists_isMaxOn
    ⟨0,⟨le_rfl,hT⟩,h0⟩ continuous_id.continuousOn
  refine (dec s hs ?_).trans hs'
  intro t ht
  exact lt_of_not_ge fun h => ht.1.not_ge (isMaxOn_iff.mp hmax t
    ⟨⟨hs.1.trans ht.1.le,ht.2.le⟩,h⟩)

private theorem dec {g d : ℝ → ℝ} {s T : ℝ} (hs : s ∈ Icc 0 T)
    (hd : ∀ t, 0 ≤ t → HasDerivAt g (d t) t) (hn : ∀ t ∈ Ioo s T, d t ≤ 0) :
    g T ≤ g s := by
  have hc : ContinuousOn g (Icc s T) := fun t ht =>
    (hd t (hs.1.trans ht.1)).continuousAt.continuousWithinAt
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc s T) hc
    (fun t ht => (hd t (hs.1.trans (interior_subset ht).1)).hasDerivWithinAt)
    (fun t ht => hn t (by rwa [interior_Icc] at ht))
  exact h ⟨le_rfl,hs.2⟩ ⟨hs.2,le_rfl⟩ hs.2

private theorem components {m b : ℝ} {f : ℝ → State} (h : Forward m b f)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (f s).1-m) ((f t).2.1*(f t).1) t ∧
    HasDerivAt (fun s => (f s).2.1) (f t).2.2 t ∧
    HasDerivAt (fun s => (f s).2.2) (b*(1-b)*(m-(f t).2.1-(f t).1)-(f t).2.2) t := by
  have d := (h t ht).hasFDerivAt
  refine ⟨?_,?_,?_⟩
  · apply (d.fst.hasDerivAt.sub_const m).congr_deriv
    simp [field]
  · apply d.snd.fst.hasDerivAt.congr_deriv
    simp [field]
  · apply d.snd.snd.hasDerivAt.congr_deriv
    simp [field]

/-- Opposite signs of X−m and v force v and a+bv to have the same weak sign.
All three reversed-order coordinates decrease in the open cone, so a path
starting on the v=0 plane cannot enter either open cone. -/
private theorem reverse_order {m b : ℝ} {f : ℝ → State} (h : Forward m b f)
    (hb : 0 < b) (hb' : b < 1) (hv : (f 0).2.1 = 0)
    (hp : ∀ t, 0 ≤ t → 0 < (f t).1) (T : ℝ) (hT : 0 ≤ T) (l : ℝ) :
    min (l*((f T).1-m)) (min (l*((f T).2.2+b*(f T).2.1)) (-l*(f T).2.1)) ≤ 0 := by
  let P := fun t => l*((f t).1-m)
  let Q := fun t => l*((f t).2.2+b*(f t).2.1)
  let R := fun t => -l*(f t).2.1
  have dP (t : ℝ) (ht : 0 ≤ t) : HasDerivAt P (-(f t).1*R t) t := by
    apply ((components h t ht).1.const_mul l).congr_deriv
    unfold R
    ring
  have dQ (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Q (-(1-b)*(b*P t+Q t)) t := by
    obtain ⟨_,dv,da⟩ := components h t ht
    apply ((da.add (dv.const_mul b)).const_mul l).congr_deriv
    unfold Q P
    ring
  have dR (t : ℝ) (ht : 0 ≤ t) : HasDerivAt R (-(b*R t+Q t)) t := by
    apply ((components h t ht).2.1.const_mul (-l)).congr_deriv
    unfold Q R
    ring
  let g := fun t => min (P t) (min (Q t) (R t))
  have hc : ContinuousOn g (Icc 0 T) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (dP t ht.1).continuousAt.min
      ((dQ t ht.1).continuousAt.min (dR t ht.1).continuousAt)
  refine barrier (g := g) (T := T) hT hc ((min_le_of_right_le (min_le_right _ _)).trans
    (show R 0 ≤ 0 by simp [R,hv])) ?_
  intro s hs hl
  have pos (t : ℝ) (ht : t ∈ Ioo s T) : 0 < P t ∧ 0 < Q t ∧ 0 < R t := by
    simpa only [g,lt_min_iff] using hl t ht
  apply min_le_min
  · exact dec hs dP fun t ht => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hp t (hs.1.trans ht.1.le)).le) (pos t ht).2.2.le
  apply min_le_min
  · exact dec hs dQ fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hb'.le))
      (add_nonneg (mul_nonneg hb.le (pos t ht).1.le) (pos t ht).2.1.le)
  · exact dec hs dR fun t ht => neg_nonpos.mpr
      (add_nonneg (mul_nonneg hb.le (pos t ht).2.2.le) (pos t ht).2.1.le)

def outside (b : ℝ) (z : State) : Prop :=
  0 ≤ z.1*z.2.1 ∨ 0 ≤ (z.2.2+b*z.2.1)*z.2.1

private theorem outside_path {m b : ℝ} {f : ℝ → State} (h : Forward m b f)
    (hb : 0 < b) (hb' : b < 1) (hv : (f 0).2.1 = 0)
    (hp : ∀ t, 0 ≤ t → 0 < (f t).1) (T : ℝ) (hT : 0 ≤ T) :
    outside b (f T - (m,0,0)) := by
  simp only [outside,Prod.fst_sub,Prod.snd_sub,sub_zero]
  by_contra! bad
  have hlt := reverse_order h hb hb' hv hp T hT (-(f T).2.1)
  apply hlt.not_gt
  rw [neg_neg,neg_mul,neg_mul,mul_comm (f T).2.1 ((f T).1-m),
    mul_comm (f T).2.1 ((f T).2.2+b*(f T).2.1)]
  have hv' : (f T).2.1 ≠ 0 := fun he => by simpa [he] using bad.1
  exact lt_min (neg_pos.mpr bad.1) (lt_min (neg_pos.mpr bad.2) (mul_self_pos.mpr hv'))

/-- The stable root is −k where 1 < k < m. Write d=k−1 and A=m/k. -/
structure Root (m b : ℝ) where
  k : ℝ
  A : ℝ
  hk : 1 < k
  hA : 0 < A
  eqm : k*A = m
  eqk : k*(k-1) = b*(1-b)*(A-1)

theorem root {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) :
    Nonempty (Root m b) := by
  let P := fun u : ℝ => u^2*(u-1)-b*(1-b)*(m-u)
  have cP : Continuous P := by unfold P; fun_prop
  have h1 : P 1 < 0 := by
    simpa [P] using mul_pos (mul_pos hb (sub_pos.mpr hb')) (sub_pos.mpr hm)
  have h0 : 0 < m := one_pos.trans hm
  have h2 : 0 < P m := by
    simpa [P] using mul_pos (pow_pos h0 2) (sub_pos.mpr hm)
  obtain ⟨k,hk,h⟩ := intermediate_value_Icc hm.le cP.continuousOn
    (show (0:ℝ) ∈ Icc (P 1) (P m) from ⟨h1.le,h2.le⟩)
  have ht : 1 < k := hk.1.lt_of_ne (fun he => h1.ne (he.symm ▸ h))
  have hk0 : 0 < k := one_pos.trans ht
  refine ⟨k,m/k,ht,div_pos h0 hk0,mul_div_cancel₀ m hk0.ne',?_⟩
  unfold P at h
  field_simp
  linarith only [h]

namespace Root
def D {m b : ℝ} (r : Root m b) := 4*(b*(1-b))*r.A-(r.k-1)^2

def F {m b : ℝ} (r : Root m b) (z : State) := z.1+r.A*z.2.1
def G {m b : ℝ} (r : Root m b) (z : State) := r.k*z.2.1+z.2.2
def Q {m b : ℝ} (r : Root m b) (z : State) := 2*(b*(1-b))*r.F z-(r.k-1)*r.G z
def E {m b : ℝ} (r : Root m b) (z : State) := (r.Q z)^2+r.D*(r.G z)^2
def N {m b : ℝ} (r : Root m b) (z : State) := 4*(b*(1-b))*r.Q z*z.1*z.2.1

theorem posD {m b : ℝ} (r : Root m b) (hb : 0 < b) (hb' : b < 1) :
    0 < r.D := by
  have h : 0 < (r.k-1)*(3*r.k+1) :=
    mul_pos (sub_pos.mpr r.hk) (by linarith only [r.hk])
  unfold D
  linarith only [h,r.eqk,mul_pos hb (sub_pos.mpr hb')]

theorem coercive {m b : ℝ} (r : Root m b) (hb : 0 < b) (hb' : b < 1)
    {z : State} (hz : outside b z) (hn : z ≠ 0) : 0 < r.E z := by
  by_contra! bad
  have hd := r.posD hb hb'
  unfold E at bad
  have hg : r.G z = 0 := by
    by_contra ne
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero ne))).not_ge bad
  simp only [hg,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at bad
  have hq : r.Q z = 0 := by nlinarith only [bad]
  unfold Q at hq
  rw [hg,mul_zero,sub_zero] at hq
  have hf := (mul_eq_zero.mp hq).resolve_left (mul_pos (by norm_num : (0:ℝ)<2)
    (mul_pos hb (sub_pos.mpr hb'))).ne'
  unfold F at hf
  unfold G at hg
  have hx : z.1 = -r.A*z.2.1 := by linarith only [hf]
  have ha : z.2.2 = -r.k*z.2.1 := by linarith only [hg]
  have hv : z.2.1 = 0 := by
    by_contra ne
    rcases hz with h|h
    · rw [hx] at h
      linarith only [h,mul_pos r.hA (sq_pos_of_ne_zero ne)]
    · rw [ha] at h
      linarith only [h,mul_pos (sub_pos.mpr (hb'.trans r.hk)) (sq_pos_of_ne_zero ne)]
  exact hn (Prod.ext (by simp [hx,hv]) (Prod.ext hv (by simp [ha,hv])))

theorem cE {m b : ℝ} (r : Root m b) : Continuous r.E := by unfold E Q F G; fun_prop
theorem cN {m b : ℝ} (r : Root m b) : Continuous r.N := by unfold N Q F G; fun_prop

theorem smulE {m b : ℝ} (r : Root m b) (u : ℝ) (z : State) :
    r.E (u • z) = u^2*r.E z := by
  have hg : r.G (u • z) = u*r.G z := by
    simp only [G,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hq : r.Q (u • z) = u*r.Q z := by
    simp only [Q,hg,F,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [E,E,hg,hq]
  ring

theorem smulN {m b : ℝ} (r : Root m b) (u : ℝ) (z : State) :
    r.N (u • z) = u^3*r.N z := by
  simp only [N,Q,G,F,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- The two scalar coordinates F,G obey F' = A G + x v and
G' = (k−1) G − p F. Thus the nonlinearity in E' is purely cubic. -/
theorem rate {m b : ℝ} (r : Root m b) {f : ℝ → State}
    (h : Forward m b f) (t : ℝ) (ht : 0 ≤ t) :
    let z := fun s => f s - (m,0,0)
    HasDerivAt (fun s => r.E (z s)) ((r.k-1)*r.E (z t)+r.N (z t)) t := by
  let z := fun s => f s - (m,0,0)
  obtain ⟨dx,dv,da⟩ := components h t ht
  have df : HasDerivAt (fun s => r.F (z s))
      (r.A*r.G (z t)+(z t).1*(z t).2.1) t := by
    simp only [z,F,G,Prod.fst_sub,Prod.snd_sub,sub_zero]
    apply (dx.add (dv.const_mul r.A)).congr_deriv
    linear_combination -(f t).2.1*r.eqm
  have dg : HasDerivAt (fun s => r.G (z s))
      ((r.k-1)*r.G (z t)-b*(1-b)*r.F (z t)) t := by
    simp only [z,F,G,Prod.fst_sub,Prod.snd_sub,sub_zero]
    apply ((dv.const_mul r.k).add da).congr_deriv
    linear_combination -(f t).2.1*r.eqk
  have dq := (df.const_mul (2*(b*(1-b)))).sub (dg.const_mul (r.k-1))
  apply ((dq.pow 2).add ((dg.pow 2).const_mul r.D)).congr_deriv
  change _ = (r.k-1)*r.E (z t)+r.N (z t)
  simp only [E,N,D,Q,Pi.sub_apply]
  norm_num
  ring

private theorem sphere_bounds {m b : ℝ} (r : Root m b) (hb : 0 < b) (hb' : b < 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ z : State, outside b z → ‖z‖ = 1 → c ≤ r.E z ∧ -K ≤ r.N z := by
  have hc : IsClosed {z : State | outside b z} := by
    apply IsClosed.union
    · exact isClosed_le continuous_const (continuous_fst.mul continuous_snd.fst)
    · exact isClosed_le continuous_const
        ((continuous_snd.snd.add (continuous_const.mul continuous_snd.fst)).mul continuous_snd.fst)
  let S := sphere (0 : State) 1 ∩ {z : State | outside b z}
  have hs : IsCompact S := (isCompact_sphere (0 : State) 1).inter_right hc
  have hn : S.Nonempty := by
    refine ⟨(1,0,0),?_,Or.inl ?_⟩
    · simp [Prod.norm_def]
    · simp
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := hs.exists_isMinOn hn r.cE.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn r.cN.continuousOn
  refine ⟨r.E z,max 1 B,r.coercive hb hb' hz' ?_,lt_max_of_lt_left one_pos,?_⟩
  · intro e
    simp [e] at hz
  intro u hu hu'
  have h : u ∈ S := ⟨by simpa [mem_sphere] using hu',hu⟩
  have he : |r.N u| ≤ max 1 B := (hB u h).trans (le_max_right _ _)
  exact ⟨isMinOn_iff.mp hm u h,(abs_le.mp he).1⟩

theorem threshold {m b : ℝ} (r : Root m b) (hb : 0 < b) (hb' : b < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : State, outside b z → r.E z < a →
      0 ≤ (r.k-1)*r.E z + r.N z := by
  obtain ⟨c,K,hc,hK,bounds⟩ := r.sphere_bounds hb hb'
  let δ := (r.k-1)*c/K
  have hd : 0 < r.k-1 := sub_pos.mpr r.hk
  have hδ : 0 < δ := div_pos (mul_pos hd hc) hK
  refine ⟨δ^2*c,by positivity,?_⟩
  intro z hz hs
  by_cases h : z = 0
  · simp [E,N,Q,G,F,h]
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr h)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have ho : outside b u := by
    simp only [u,outside,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rcases hz with h₁|h₂
    · left
      linarith only [mul_nonneg (sq_nonneg ‖z‖⁻¹) h₁]
    · right
      linarith only [mul_nonneg (sq_nonneg ‖z‖⁻¹) h₂]
  obtain ⟨he,hn⟩ := bounds u ho hu
  have heq : ‖z‖ • u = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z
  have hE := r.smulE ‖z‖ u
  have hN := r.smulN ‖z‖ u
  rw [heq] at hE hN
  rw [hE] at hs
  have hlt : ‖z‖ < δ := by
    by_contra! ge
    exact hs.not_ge (mul_le_mul (pow_le_pow_left₀ hδ.le ge 2) he hc.le (sq_nonneg _))
  have upper := (lt_div_iff₀ hK).mp hlt
  have hl : 0 ≤ (r.k-1)*r.E u+‖z‖*r.N u := by
    linarith only [upper,mul_le_mul_of_nonneg_left he hd.le,
      mul_le_mul_of_nonneg_left hn (norm_nonneg z)]
  rw [hE,hN]
  linarith only [mul_nonneg (sq_nonneg ‖z‖) hl]

end Root

end Exclusion

open Exclusion in
/-- The positive forward path from the section misses a whole ball about
the interior equilibrium, with radius allowed to depend on the path. -/
theorem Forward.separated {m b : ℝ} {f : ℝ → State} (h : Forward m b f)
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (hv : (f 0).2.1 = 0)
    (hx : m < (f 0).1) (hp : ∀ t, 0 ≤ t → 0 < (f t).1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → δ ≤ dist (f t) (m,0,0) := by
  obtain ⟨r⟩ := root hm hb hb'
  obtain ⟨a,ha,hs⟩ := r.threshold hb hb'
  let z := fun t => f t - (m,0,0)
  have out (t : ℝ) (ht : 0 ≤ t) : outside b (z t) := outside_path h hb hb' hv hp t ht
  have hz : z 0 ≠ 0 := fun e => hx.ne ((congrArg Prod.fst (sub_eq_zero.mp e)).symm)
  let d := min a (r.E (z 0))
  have hd : 0 < d := lt_min ha (r.coercive hb hb' (out 0 le_rfl) hz)
  let g := fun t => -r.E (z t)
  have dg (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt g (-((r.k-1)*r.E (z t)+r.N (z t))) t := (r.rate h t ht).neg
  have bound (T : ℝ) (hT : 0 ≤ T) : d ≤ r.E (z T) := by
    have hc : ContinuousOn g (Icc 0 T) := fun t ht =>
      (dg t ht.1).continuousAt.continuousWithinAt
    apply le_of_neg_le_neg
    refine barrier (g := g) (T := T) hT hc (neg_le_neg (min_le_right _ _)) ?_
    intro s hst hl
    apply dec hst dg
    intro t ht
    exact neg_nonpos.mpr (hs (z t) (out t (hst.1.trans ht.1.le))
      ((neg_lt_neg_iff.mp (hl t ht)).trans_le (min_le_left _ _)))
  have hzero : r.E 0 = 0 := by simp [Root.E,Root.Q,Root.G,Root.F]
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (r.cE.continuousAt (x := 0)) d hd
  refine ⟨δ,hδ,fun t ht => le_of_not_gt fun small => ?_⟩
  rw [dist_eq_norm] at small
  have he := hsmall (x := z t) (by rwa [dist_zero_right])
  rw [hzero,Real.dist_eq,sub_zero] at he
  exact (bound t ht).not_gt ((le_abs_self _).trans_lt he)

#print axioms Forward.separated
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
