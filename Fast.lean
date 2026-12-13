import PulseNorm
import Arcs

/-!
Conjugacy of the signed-minor equations to the positive system in fast
time. Rescaling the last two coordinates by powers of the gain preserves
the multiplier. The tilted mass is normalized at the entrance to the pulse.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

/-- A positive Floquet solution of the signed-minor equations in physical
time. The sign of the exponent is unrestricted. -/
structure Minors (b T ρ : ℝ) (X : ℝ → ℝ) where
  x : ℝ → ℝ
  n : ℝ → ℝ
  r : ℝ → ℝ
  pos : ∀ t, 0 < x t ∧ 0 ≤ n t ∧ 0 ≤ r t
  eqs : ∀ t, HasDerivAt x (n t - b*x t) t ∧
    HasDerivAt n (r t - (1-b)*n t) t ∧
    HasDerivAt r (b*(1-b)*X t*x t - r t) t
  per : ∀ t, x (t+T) = ρ*x t ∧ n (t+T) = ρ*n t ∧ r (t+T) = ρ*r t

namespace Minors

/-- Normalization at any entrance time s. The exit mass follows directly
from the Floquet relations, including its exponential factor. -/
theorem shift {b m T ρ : ℝ} {X : ℝ → ℝ} (z : Minors b T ρ X) (hm : 0 < m) (hb : 0 < b) (ho : b ≤ 1-b) (hx : ∀ t, 0 < X t) (s : ℝ) :
    let a := (1-b)/m
    let h := b/m
    let d := a-9/10*h
    let u := fun t => b*(1-b)*X (t/m)/m^3
    ∃ l n p : ℝ → ℝ, (∀ t, 0 ≤ u t ∧ 0 < l t ∧ 0 ≤ n t ∧ 0 ≤ p t) ∧
      (∀ t, HasDerivAt l (n t - h/10*l t) t ∧ HasDerivAt n (p t-d*n t) t ∧
        HasDerivAt p (u t*l t-(a+h/10)*p t) t) ∧
      mass a d l n p s = 1 ∧ mass a d l n p (s+m*T) = ρ*Real.exp (9/10*h*(m*T)) := by
  intro a h d u
  have hc := hb.trans_le ho
  have ha : 0 < a := div_pos hc hm
  have hh : 0 < h := div_pos hb hm
  have hd : 0 < d := by
    have le : h ≤ a := div_le_div_of_nonneg_right ho hm.le
    unfold d
    linarith only [le,hh]
  let K := z.x (s/m) + (z.n (s/m)/m)/d + (z.r (s/m)/m^2)/(a*d)
  have hk : 0 < K := by
    obtain ⟨px,pn,pr⟩ := z.pos (s/m)
    unfold K
    positivity
  let w := fun t : ℝ => Real.exp (9/10*h*(t-s))/K
  have hw (t : ℝ) : 0 < w t := div_pos (Real.exp_pos _) hk
  have dw (t : ℝ) : HasDerivAt w (9/10*h*w t) t := by
    apply ((((hasDerivAt_id' t).sub_const s).const_mul (9/10*h)).exp.div_const K).congr_deriv
    unfold w
    ring
  let l := fun t => w t*z.x (t/m)
  let n := fun t => w t*(z.n (t/m)/m)
  let p := fun t => w t*(z.r (t/m)/m^2)
  refine ⟨l,n,p,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨px,pn,pr⟩ := z.pos (t/m)
    exact ⟨(div_pos (mul_pos (mul_pos hb hc) (hx _)) (pow_pos hm 3)).le,
      mul_pos (hw t) px,mul_nonneg (hw t).le (div_nonneg pn hm.le),
      mul_nonneg (hw t).le (div_nonneg pr (sq_nonneg m))⟩
  · intro t
    obtain ⟨dx,dn,dr⟩ := z.eqs (t/m)
    have dt := (hasDerivAt_id' t).div_const m
    refine ⟨?_,?_,?_⟩
    · apply ((dw t).mul (dx.comp t dt)).congr_deriv
      dsimp only [l,n,h,Function.comp_apply]
      ring
    · apply ((dw t).mul ((dn.comp t dt).div_const m)).congr_deriv
      dsimp only [n,p,d,a,h,Function.comp_apply]
      ring
    · apply ((dw t).mul ((dr.comp t dt).div_const (m^2))).congr_deriv
      dsimp only [p,l,u,a,h,Function.comp_apply]
      ring
  · calc
      mass a d l n p s = w s * K := by
        dsimp only [mass,l,n,p,K]
        ring
      _ = 1 := by
        unfold w
        rw [sub_self,mul_zero,Real.exp_zero,div_mul_cancel₀ _ hk.ne']
  · calc
      mass a d l n p (s+m*T) = ρ*(w (s+m*T)*K) := by
        obtain ⟨ex,en,er⟩ := z.per (s/m)
        dsimp only [mass,l,n,p,K]
        rw [add_div,mul_div_cancel_left₀ _ hm.ne',ex,en,er]
        ring
      _ = _ := by
        unfold w
        rw [add_sub_cancel_left,div_mul_cancel₀ _ hk.ne']

#print axioms shift
end Minors

open Function Set Filter Topology

structure FastCycle (a h T : ℝ) (u v w : Path) : Prop where
  pos : ∀ t, 0 < u t ∧ 0 < v t ∧ 0 < w t
  du : ∀ t, HasDerivAt u ((1-w t)*u t) t
  dv : ∀ t, HasDerivAt v (u t-a*v t) t
  dw : ∀ t, HasDerivAt w (v t-h*w t) t
  pu : Periodic u T
  pv : Periodic v T
  pw : Periodic w T
  posT : 0 < T
  crest : ∀ t, u t ≤ u 0
  w0 : w 0 = 1
  single : ∀ t ∈ Ioo 0 T, ¬ IsLocalMax u t
  area : ∀ s : ℝ, (∫ t in s..(s+T), u t) = h*T*a
  swing : ∃ l, l < 0 ∧ 0 < l+T ∧ w l = 1 ∧
    (∀ t ∈ Ioo l 0, w t < 1) ∧ (∀ t ∈ Ioo 0 (l+T), 1 < w t)

theorem FastCycle.time {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w)
    (ha : 0 < a) : h*T = 1/a*(∫ t in (0:ℝ)..T, u t) := by
  have e := z.area 0
  rw [zero_add] at e
  rw [e]
  field_simp

theorem fast_time {b m T : ℝ} {u v w : Path} (z : FastCycle ((1-b)/m) (b/m) (m*T) u v w)
    (hm : 0 < m) (hb : b < 1) : b/m*(m*T) = m/(1-b)*(∫ t in (0:ℝ)..(m*T), u t) := by
  have t := z.time (div_pos (sub_pos.mpr hb) hm)
  rwa [one_div,inv_div] at t

#print axioms fast_time
private theorem all_area {u v w : Path} {a h T : ℝ} (hu : ∀ t, 0 < u t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dv : ∀ t, HasDerivAt v (u t-a*v t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (pu : Periodic u T) (pv : Periodic v T) (pw : Periodic w T)
    (s : ℝ) : (∫ t in s..(s+T), u t) = h*T*a := by
  let F := fun t => v t + a*w t + (a*h)*(t - Real.log (u t))
  have diff (t : ℝ) : HasDerivAt F (u t) t := by
    have dlog : HasDerivAt (fun t => Real.log (u t)) (1-w t) t := by
      apply ((du t).log (hu t).ne').congr_deriv
      exact mul_div_cancel_right₀ _ (hu t).ne'
    apply (((dv t).add ((dw t).const_mul a)).add
      (((hasDerivAt_id' t).sub dlog).const_mul (a*h))).congr_deriv
    ring
  have cu := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => diff t)
    (cu.intervalIntegrable _ _)]
  unfold F
  rw [pu s,pv s,pw s]
  ring

private theorem no_crest {u v : Path} {m l T : ℝ}
    (hm : 0 < m) (hu : ∀ t, 0 < u t) (pv : Periodic v T)
    (du : ∀ t, HasDerivAt u (v (t/m)/m*u t) t)
    (rise : ∀ t ∈ Ioo l 0, 0 < v t) (fall : ∀ t ∈ Ioo 0 (l+T), v t < 0)
    (t : ℝ) (ht : t ∈ Ioo 0 (m*T)) : ¬ IsLocalMax u t := by
  intro top
  rcases lt_or_ge (t/m) (l+T) with lt|ge
  · have neg := fall (t/m) ⟨div_pos ht.1 hm,lt⟩
    exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos neg hm) (hu t)).ne
      (top.hasDerivAt_eq_zero (du t))
  have mono : StrictMonoOn u (Icc t (m*T)) := by
    have cu := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cu.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(du y).deriv]
    have low := lt_of_le_of_lt ge (div_lt_div_of_pos_right hy.1 hm)
    have high : y/m < T := (div_lt_iff₀ hm).mpr (by rw [mul_comm]; exact hy.2)
    have h := rise (y/m-T) ⟨by linarith only [low],sub_neg.mpr high⟩
    rw [pv.sub_eq] at h
    exact mul_pos (div_pos h hm) (hu y)
  have maxev : ∀ᶠ y in 𝓝[>] t, u y ≤ u t := Eventually.filter_mono nhdsWithin_le_nhds top
  obtain ⟨y,le,hy⟩ := (maxev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.2))).exists
  exact (mono (left_mem_Icc.mpr ht.2.le) (Ioo_subset_Icc_self hy) hy.1).not_ge le

/-- The physical cycle in fast time. The crest lies at the origin. -/
theorem fast {m b T : ℝ} {X v a : Path} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (least : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s)
    (high : ∀ t, X t ≤ X 0) :
    ∃ v' w' : Path, FastCycle ((1-b)/m) (b/m) (m*T) (fun t => b*(1-b)*X (t/m)/m^3) v' w' := by
  have pm : 0 < m := zero_lt_one.trans hm
  have pp := mul_pos hb (sub_pos.mpr hb')
  obtain ⟨l,hl,ht,vl,vz,rise,fall⟩ := Cone.two_at hm hb hb' c hT per least high
  let u := fun t => b*(1-b)*X (t/m)/m^3
  let V := fun t => (b*(m-v (t/m))-a (t/m))/m^2
  let w := fun t => (m-v (t/m))/m
  have pos (t : ℝ) : 0 < u t ∧ 0 < V t ∧ 0 < w t :=
    ⟨div_pos (mul_pos pp (c.1 _).1) (pow_pos pm 3),
      div_pos (sub_pos.mpr (c.1 _).2.2) (pow_pos pm 2),
      div_pos (sub_pos.mpr (c.1 _).2.1) pm⟩
  have du' (t : ℝ) : HasDerivAt u (v (t/m)/m*u t) t := by
    have dx := (c.2.1 (t/m)).1.comp t ((hasDerivAt_id' t).div_const m)
    apply ((dx.const_mul (b*(1-b))).div_const (m^3)).congr_deriv
    unfold u
    ring
  have du (t : ℝ) : HasDerivAt u ((1-w t)*u t) t := by
    apply (du' t).congr_deriv
    have h : v (t/m)/m = 1-w t := by unfold w; field_simp; ring
    rw [h]
  have dv (t : ℝ) : HasDerivAt V (u t-(1-b)/m*V t) t := by
    obtain ⟨_,dy,da⟩ := c.2.1 (t/m)
    have dt := (hasDerivAt_id' t).div_const m
    apply (((((dy.comp t dt).const_sub m).const_mul b).sub (da.comp t dt)).div_const
      (m^2)).congr_deriv
    dsimp only [u,V,Function.comp_apply]
    ring
  have dw (t : ℝ) : HasDerivAt w (V t-b/m*w t) t := by
    have dy := (c.2.1 (t/m)).2.1.comp t ((hasDerivAt_id' t).div_const m)
    apply ((dy.const_sub m).div_const m).congr_deriv
    dsimp only [V,w,Function.comp_apply]
    ring
  have pu : Periodic u (m*T) := by
    intro t
    unfold u
    rw [add_div,mul_div_cancel_left₀ _ pm.ne',(per _).1]
  have pv : Periodic V (m*T) := by
    intro t
    unfold V
    rw [add_div,mul_div_cancel_left₀ _ pm.ne',(per _).2.1,(per _).2.2]
  have pw : Periodic w (m*T) := by
    intro t
    unfold w
    rw [add_div,mul_div_cancel_left₀ _ pm.ne',(per _).2.1]
  refine ⟨V,w,pos,du,dv,dw,pu,pv,pw,mul_pos pm hT,?_,?_,?_,?_,?_⟩
  · intro t
    rw [zero_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (high _) pp.le) (pow_pos pm 3).le
  · unfold w
    rw [zero_div,vz,sub_zero,div_self pm.ne']
  · exact no_crest pm (fun t => (pos t).1) (fun t => (per t).2.1) du' rise fall
  · exact all_area (fun t => (pos t).1) du dv dw pu pv pw
  · refine ⟨m*l,mul_neg_of_pos_of_neg pm hl,?_,?_,?_,?_⟩
    · rw [← mul_add]
      exact mul_pos pm ht
    · unfold w
      rw [mul_div_cancel_left₀ _ pm.ne',vl,sub_zero,div_self pm.ne']
    · intro t h
      have low : l < t/m := (lt_div_iff₀ pm).mpr (by rw [mul_comm]; exact h.1)
      have hpos := rise _ ⟨low,div_neg_of_neg_of_pos h.2 pm⟩
      unfold w
      rw [div_lt_iff₀ pm,one_mul]
      exact sub_lt_self _ hpos
    · intro t h
      have high' : t/m < l+T := (div_lt_iff₀ pm).mpr (by rw [mul_comm,mul_add]; exact h.2)
      have hneg := fall _ ⟨div_pos h.1 pm,high'⟩
      unfold w
      rw [lt_div_iff₀ pm,one_mul]
      linarith only [hneg]

#print axioms fast
open Phase

private theorem shifted {f : Path} {x d t : ℝ} (hf : HasDerivAt f x (t+d)) :
    HasDerivAt (move d f) x t := by
  apply (hf.comp t ((hasDerivAt_id' t).add_const d)).congr_deriv
  exact mul_one _

def Minors.translate {b T : ℝ} {X : Path} {ρ : ℝ} (z : Minors b T ρ X) (d : ℝ) :
    Minors b T ρ (move d X) where
  x := move d z.x
  n := move d z.n
  r := move d z.r
  pos := fun t => z.pos (t+d)
  eqs := fun t => ⟨shifted (z.eqs (t+d)).1,shifted (z.eqs (t+d)).2.1,
    shifted (z.eqs (t+d)).2.2⟩
  per := by
    intro t
    unfold move
    rw [add_right_comm]
    exact z.per (t+d)

/-- Center the orbit and the signed minors at the same crest. -/
theorem Minors.fast {m b T : ℝ} {X v a : Path} {ρ : ℝ} (z : Minors b T ρ X)
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (least : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s) :
    ∃ X' v' w' : Path, Nonempty (Minors b T ρ X') ∧
      FastCycle ((1-b)/m) (b/m) (m*T) (fun t => b*(1-b)*X' (t/m)/m^3) v' w' ∧
      ∀ t, 0 < X' t := by
  have px : Periodic X T := fun t => (per t).1
  obtain ⟨_,d,_,_,he⟩ := extrema (v := fun t => v t * X t) px hT (fun t => (c.2.1 t).1)
  have high (t : ℝ) : move d X t ≤ move d X 0 := by
    unfold move
    rw [zero_add]
    exact (he (t+d)).2
  have pp (t : ℝ) : move d X (t+T) = move d X t ∧ move d v (t+T) = move d v t ∧
      move d a (t+T) = move d a t := by
    unfold move
    rw [add_right_comm]
    exact per (t+d)
  have cc : ScalarCycle m b b 1 (1-b) (move d X) (move d v) (move d a) := by
    refine ⟨fun t => c.1 (t+d),?_,⟨T,hT,pp⟩,?_⟩
    · intro t
      exact ⟨shifted (c.2.1 (t+d)).1,shifted (c.2.1 (t+d)).2.1,shifted (c.2.1 (t+d)).2.2⟩
    obtain ⟨s,t,h⟩ := c.2.2.2
    exact ⟨s-d,t-d,by simpa only [move,sub_add_cancel] using h⟩
  have ll : ∀ s : ℝ, 0 < s →
      (∀ t, move d X (t+s) = move d X t ∧ move d v (t+s) = move d v t ∧
        move d a (t+s) = move d a t) → T ≤ s := by
    intro s hs ps
    apply least s hs
    intro t
    have h := ps (t-d)
    unfold move at h
    rwa [add_right_comm (t-d) s d,sub_add_cancel] at h
  obtain ⟨V,w,cycle⟩ := HighGain.fast hm hb hb' cc hT pp ll high
  exact ⟨move d X,V,w,⟨z.translate d⟩,cycle,fun t => (cc.1 t).1⟩

#print axioms Minors.fast
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
