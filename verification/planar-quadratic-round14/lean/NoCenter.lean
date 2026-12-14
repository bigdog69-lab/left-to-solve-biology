import FourCycles.DistributionProof
import FourCycles.PuncturedDisk
import FourCycles.Transit
import FourCycles.CycleIsolation
import FourCycles.Multiplier

namespace FourCycles.Positive
open Set Filter Confinement
open scoped Topology
noncomputable section

namespace Degenerate

variable (p : Params)

def U (z : Plane) := z.1*z.2 + p.A*p.t
def D (y : ℝ) := y^2/p.k + (p.A-1)*y/p.q + p.A/(1+p.q)
def L (r : ℝ) (z : Plane) := U p z - r*D p z.2

lemma dy (z : Plane) : (p.field.eval z).2 = U p z := by
  rw [p.field_eval]
  simp [U,Params.t,div_eq_mul_inv]

lemma force_zero (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A)
    (hθ : p.θ = 0) (ha : p.α = 0) (hb : p.β = 0) {y : ℝ} (hy : 0 < y) :
    y*p.R y = -p.γ * p.h y * D p y := by
  by_cases hne : y = p.A
  · have hr : p.R p.A = 0 := by
      unfold Params.α at ha
      have := (div_eq_zero_iff.mp ha).resolve_right (by linarith)
      simpa using this
    simp [hne,hr,Params.h]
  have hk' : p.k ≠ 0 := (sub_pos.mpr hk).ne'
  have hq' : 1+p.q ≠ 0 := by linarith
  have hf := Saddle.force_regular p hA hk' hq.ne' hq' (by linarith) hy hne
  simp only [hθ,ha,hb,zero_mul,sub_zero,add_zero,Saddle.W,Saddle.F] at hf
  have hr : p.R y = p.γ * (y-p.A)*(1+y)*Saddle.K p y := by
    apply mul_left_cancel₀ (Saddle.S_pos p hy).ne'
    linear_combination - (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hne)
      (show 1+y ≠ 0 by linarith))).mp hf
  rw [hr]
  unfold Params.h Saddle.K D
  field_simp
  ring

lemma speed (hq : 0 < p.q) {z : Plane} (hy : 0 < z.2) :
    (p.field.eval z).1*z.2 + z.1*U p z =
    (1+p.q)*(U p z/z.2)*U p z + p.h z.2 * U p z + z.2*p.R z.2 := by
  rw [p.field_eval, Params.R, p.xNull_eq]
  dsimp only [U, Params.h]
  have ht := p.t_mul (by linarith)
  field_simp
  linear_combination -p.A*(z.1*z.2+p.A*p.t)*ht

lemma auxD (hq : 0 < p.q) (hk : p.q < 1) {y : ℝ} (hy : 0 < y) :
    2*y/p.k + (p.A-1)/p.q = (1+p.q)/y * D p y + p.h y := by
  have hk' : p.k ≠ 0 := (sub_pos.mpr hk).ne'
  have hq' : 1+p.q ≠ 0 := by linarith
  unfold D Params.h
  field_simp
  unfold Params.k
  ring

lemma derivative (hq : 0 < p.q) (hk : p.q < 1) {r s : ℝ} (hrs : r+s=1) (hγ : r*s=p.γ)
    {z : ℝ → Plane} {t : ℝ} (hd : HasDerivAt z (p.field.eval (z t)) t)
    (hy : 0 < (z t).2) (hf : (z t).2*p.R (z t).2 = -p.γ * p.h (z t).2 * D p (z t).2) :
    HasDerivAt (fun t => L p r (z t))
      (- (-(1+p.q)*(U p (z t)/(z t).2) + (-s)*p.h (z t).2) * L p r (z t)) t := by
  have dx : HasDerivAt (fun t => (z t).1) (p.field.eval (z t)).1 t := hd.fst
  have dy' : HasDerivAt (fun t => (z t).2) (U p (z t)) t := (dy p _ ▸ hd.snd)
  have du := ((dx.mul dy').add_const (p.A*p.t))
  have dd := (((dy'.pow 2).div_const p.k).add
    ((dy'.const_mul (p.A-1)).div_const p.q)).add_const (p.A/(1+p.q))
  apply (du.sub (dd.const_mul r)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [speed p hq hy,hf,← hγ]
  unfold L
  linear_combination -r*U p (z t)*auxD p hq hk hy - p.h (z t).2*U p (z t)*hrs

lemma transport (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A)
    (hθ : p.θ = 0) (ha : p.α = 0) (hb : p.β = 0)
    {r s : ℝ} (hrs : r+s=1) (hγ : r*s=p.γ)
    {z : ℝ → Plane} {T : ℝ} (hT : 0 < T) (hd : p.field.ArcODE z 0 T)
    (hp : ∀ t ∈ Icc 0 T, 0 < (z t).2) (he : (z 0).2 = (z T).2) :
    L p r (z T) = Real.exp (s * ∫ t in 0..T, p.h (z t).2) * L p r (z 0) := by
  rw [← uIcc_of_le hT.le] at hp
  unfold Field.ArcODE at hd
  rw [← uIcc_of_le hT.le] at hd
  have hc : ContinuousOn z (uIcc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have cu : ContinuousOn (fun t => U p (z t)/(z t).2) (uIcc 0 T) :=
    ((hc.fst.mul hc.snd).add continuousOn_const).div hc.snd (fun t ht => (hp t ht).ne')
  have ch : ContinuousOn (fun t => p.h (z t).2) (uIcc 0 T) :=
    ((hc.snd.sub continuousOn_const).mul (continuousOn_const.add hc.snd)).div hc.snd
      (fun t ht => (hp t ht).ne')
  have cl : ContinuousOn (fun t => L p r (z t)) (uIcc 0 T) :=
    (show Continuous (L p r) by unfold L D U; fun_prop).comp_continuousOn hc
  have hu : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => Real.log (z t).2) (U p (z t)/(z t).2) t := by
    intro t ht
    have hy : HasDerivAt (fun t => (z t).2) (U p (z t)) t := dy p _ ▸ (hd t ht).snd
    exact hy.log (hp t ht).ne'
  have hi : (∫ t in 0..T, U p (z t)/(z t).2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hu cu.intervalIntegrable,he,sub_self]
  have cf := (cu.const_mul (-(1+p.q))).add (ch.const_mul (-s))
  have eq := Flight.linear_damping countable_empty cf cl (by
    intro t ht
    have ht' : t ∈ uIcc 0 T := Ioo_subset_Icc_self ht.1
    exact derivative p hq hk hrs hγ (hd t ht') (hp t ht')
      (force_zero p hq hk hA hθ ha hb (hp t ht')))
  simp only [Pi.add_apply] at eq
  rw [intervalIntegral.integral_add (cu.const_mul (-(1+p.q))).intervalIntegrable
    (ch.const_mul (-s)).intervalIntegrable,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hi,mul_zero,zero_add,neg_mul,neg_neg] at eq
  exact eq

/-- The difference of two exponentials cannot take the same value twice
where both derivatives are positive. -/
private lemma no_pos {X Y d a b I : ℝ} (hX : 0 < X) (hY : 0 < Y) (hab : a < b)
    (ha : Y-a*d = Real.exp (b*I) * (X-a*d)) (hb : Y-b*d = Real.exp (a*I) * (X-b*d))
    (hI : 0 < I) : False := by
  let f := fun t => Real.exp (b*t)*(X-a*d) - Real.exp (a*t)*(X-b*d)
  let M := b*(X-a*d)
  let N := a*(X-b*d)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f 0 = f I := by
    simp only [f,mul_zero,Real.exp_zero,one_mul,← ha,← hb]
    ring
  have hd : ∀ t ∈ Ioo 0 I, HasDerivAt f (M*Real.exp (b*t) - N*Real.exp (a*t)) t := by
    intro t _
    apply ((((hasDerivAt_id' t).const_mul b).exp.mul_const (X-a*d)).sub
      (((hasDerivAt_id' t).const_mul a).exp.mul_const (X-b*d))).congr_deriv
    unfold M N
    ring
  obtain ⟨c,hc',hz⟩ := exists_hasDerivAt_eq_zero hI hc.continuousOn hf hd
  have h0 : N < M := by
    unfold M N
    linarith only [mul_pos (sub_pos.mpr hab) hX]
  have he : N < M*Real.exp ((b-a)*I) := by
    rw [sub_mul,Real.exp_sub,← mul_div_assoc,lt_div_iff₀ (Real.exp_pos _)]
    unfold M N
    linear_combination b*ha - a*hb + mul_pos (sub_pos.mpr hab) hY
  have hmid : M*Real.exp ((b-a)*c) = N := by
    rw [sub_mul,Real.exp_sub,← mul_div_assoc,div_eq_iff (Real.exp_ne_zero _)]
    exact sub_eq_zero.mp hz
  rcases le_total 0 M with h|h
  · have hge := Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hab.le) hc'.1.le)
    exact h0.not_ge ((mul_le_mul_of_nonneg_left hge h).trans_eq hmid |>.trans' (mul_one M).symm.le)
  · have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc'.2.le (sub_nonneg.mpr hab.le))
    exact he.not_ge ((mul_le_mul_of_nonpos_left hle h).trans_eq hmid)

lemma same {X Y d a b I : ℝ} (hX : 0 < X) (hY : 0 < Y) (hab : a < b)
    (ha : Y-a*d = Real.exp (b*I) * (X-a*d)) (hb : Y-b*d = Real.exp (a*I) * (X-b*d)) :
    Y = X := by
  rcases lt_trichotomy 0 I with h|h|h
  · exact (no_pos hX hY hab ha hb h).elim
  · simpa [← h] using ha
  · exfalso
    apply no_pos (I := -I) (d := d) hY hX hab _ _ (neg_pos.mpr h)
    · rw [ha,mul_neg,Real.exp_neg,inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
    · rw [hb,mul_neg,Real.exp_neg,inv_mul_cancel_left₀ (Real.exp_ne_zero _)]

lemma return_eq (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A)
    (hθ : p.θ = 0) (ha : p.α = 0) (hb : p.β = 0)
    {m : Plane} (hm : 0 < m.2) (he : p.field.eval m = 0)
    {z : ℝ → Plane} {T x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hT : 0 < T)
    (hd : p.field.ArcODE z 0 T) (hp : ∀ t ∈ Icc 0 T, 0 < (z t).2)
    (hs : z 0 = launch m x) (ht : z T = launch m y) : y = x := by
  let a := p.q*p.t
  let b := (1+p.q)*p.t
  have hab : a < b := by
    have ht' : 0 < p.t := inv_pos.mpr (by linarith)
    exact mul_lt_mul_of_pos_right (by linarith) ht'
  have hsum : a+b=1 := by
    dsimp only [a,b]
    linear_combination p.t_mul (by linarith)
  have hprod : a*b = p.γ := by dsimp only [a,b,Params.γ]; ring
  have heq : (z 0).2 = (z T).2 := by rw [hs,ht]; rfl
  have haa := transport p hq hk hA hθ ha hb hsum hprod hT hd hp heq
  have hbb := transport p hq hk hA hθ ha hb (show b+a=1 by rw [add_comm,hsum])
    (show b*a=p.γ by rw [mul_comm,hprod]) hT hd hp heq
  have hu : U p m = 0 := by rw [← dy,he]; rfl
  have hr (r v : ℝ) : L p r (launch m v) = v*m.2-r*D p m.2 := by
    simp only [L,U,NestAnnulus.launch_x,NestAnnulus.launch_y]
    unfold U at hu
    linear_combination hu
  rw [hs,ht,hr,hr] at haa hbb
  exact mul_right_cancel₀ hm.ne' (same (mul_pos hx hm) (mul_pos hy hm) hab haa hbb)

end Degenerate

/-- When all three correction coefficients vanish, the two invariant factors
of the speed force the return map on the punctured disk to be the identity.
Thus no isolated periodic orbit surrounds a mark with positive ordinate. -/
theorem noCenterMark (p : Params) (hq : 0 < p.q) (hk : p.q < 1) (hA : 1 ≤ p.A)
    (hθ : p.θ = 0) (ha : p.α = 0) (hb : p.β = 0)
    {m : Plane} (hm : 0 < m.2) (hu : m ∈ p.field.marks) : False := by
  obtain ⟨Γ,hΓ,he,hs⟩ := hu
  obtain ⟨⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩,U,hU,hsub,hiso⟩ :=
    (p.field.mem_cycles_iff_pointIsolated Γ).mp hΓ
  let L : Loop p.field := ⟨z,hz,hne,T,hT,hp⟩
  have ho : p.field.PeriodicOrbit (range L.z) := ⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩
  have ht : p.field.T (1,0) = 0 := Saddle.hor_T p
  change Surrounds (range L.z) m at hs
  have hpos : ∀ u, 0 < (L.z u).2 := by
    rcases Perko.Chart.half_plane (c := Saddle.chart p) L with h | h
    · exact h
    obtain ⟨t, ht'⟩ := (Saddle.hor.surrounds_level hs).2
    simp only [Perko.Chart.height] at ht'
    exact ((h t).not_gt (hm.trans ht')).elim
  obtain ⟨r⟩ := NestAnnulus.radius L ht he hs
  have hits := disk_return ho hs he ht r.pos r.hit
  have near : ∀ᶠ x in 𝓝[<] r.r, launch m x ∈ U :=
    ((launch_analytic m).continuous.continuousAt.eventually
      (hU.mem_nhds (hsub r.hit))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hxu,hx⟩ := (near.and (Ioo_mem_nhdsLT r.pos)).exists
  have hx' : x ∈ Ioc 0 r.r := ⟨hx.1,hx.2.le⟩
  have h := hits x hx'
  have hfix : rayReturn p.field m x = x := by
    obtain ⟨S,hS,g,hstart,hstop,hd,_⟩ := h.hit
    have hch : g 0 ∈ Perko.Chart.frame.chords L := hstart ▸ (r.interval x hx.1.le).mpr hx.2.le
    refine Degenerate.return_eq p hq hk (by linarith) hθ ha hb hm he hx.1 h.pos' hS hd ?_ hstart hstop
    intro t ht'
    obtain ⟨u,_,eq,_⟩ := (Perko.Chart.frame.arc_chords_iff ht L hd ht').mpr hch
    rw [Perko.Chart.height,Perko.Chart.height] at eq
    exact eq ▸ hpos u
  have hh := h.hit
  rw [hfix] at hh
  obtain ⟨Λ,hΛ,hi⟩ := hh.periodic ⟨x,hx.1,rfl⟩
  have hmem : launch m x ∈ Λ := (show launch m x ∈ Λ ∩ markRay m by rw [hi]; rfl).1
  have heq : Λ = range L.z := hiso Λ hΛ ⟨_,hmem,hxu⟩
  exact hx.2.ne (NestAnnulus.unique_hit L ht he hs hx.1 r.pos (heq ▸ hmem) r.hit)

end
end FourCycles.Positive
