import FourCycles.DistributionProof

/-! # A further uniqueness criterion in the positive chart

We follow the two-wing comparison of Gerko's PositiveSides and
PositiveChart (revision 01071278). The additional assumption here is
an extra equilibrium on the low side of the damping zero A. This
imposes an upper bound on the entire matched right projection and
eliminates the relative-shift assumption in that case.
-/

namespace FourCycles
open Set Excursion
namespace Positive.Profile
variable (b : Profile)

/-- A positive primitive can only occur below the turnover point of
the common factor x^k/(1+x). -/
theorem below_turn {x : ℝ} (hx : 0 < x) (hf : 0 < b.F x) : b.q*x < b.k := by
  have hk := b.k_pos
  have hq := b.q_pos
  have hA := b.A_pos
  by_contra! hn
  have h₁ : -(b.q*x) < b.k*(b.A-1) := by nlinarith only [hn, mul_pos hk hA]
  have h₂ : -1 < b.k*(b.A-1)/(b.q*x) :=
    (lt_div_iff₀ (mul_pos hq hx)).mpr (by simpa using h₁)
  have h₃ : 0 < b.k*b.A/((1+b.q)*x^2) := by positivity
  have hr : 0 < 1+b.r x := by unfold r; linarith only [h₂,h₃]
  exact hf.not_gt (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hx _)) hr) hk)

/-- The base height factor increases on this interval. -/
theorem base_inc {x y : ℝ} (hx : 0 < x) (hxy : x < y) (ht : b.q*y < b.k) :
    x^b.k / (1+x) < y^b.k / (1+y) := by
  let p : Params := ⟨b.q,0,0,0,0⟩
  have hinc : StrictMonoOn (Saddle.J p) (Ioo 0 (b.k/b.q)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun z hz => (Saddle.J_deriv p hz.1).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro z hz
    rw [(Saddle.J_deriv p hz.1).deriv]
    have hq := (lt_div_iff₀ b.q_pos).mp hz.2
    rw [mul_comm] at hq
    exact div_pos (mul_pos (Saddle.S_pos p hz.1) (sub_pos.mpr hq))
      (mul_pos hz.1 (sq_pos_of_pos (by linarith [hz.1])))
  have hy := (lt_div_iff₀ b.q_pos).mpr (by rwa [mul_comm])
  exact hinc ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy

theorem product_inc {x y : ℝ} (hx : 0 < x) (hxy : x < y) (ht : b.q*y < b.k) :
    x^b.k * b.R x < y^b.k * b.R y := by
  have he (v : ℝ) : v^b.k * b.R v = v^b.k / (1+v) * (v+b.S) := by
    unfold R
    ring
  rw [he,he]
  exact (mul_lt_mul_of_pos_right (b.base_inc hx hxy ht) (add_pos hx b.S_pos)).trans
    (mul_lt_mul_of_pos_left (add_lt_add_left hxy _) (div_pos (Real.rpow_pos_of_pos (hx.trans hxy) _)
      (add_pos zero_lt_one (hx.trans hxy))))

theorem low_inc {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < b.A)
    (hd : 0 < b.d) (ht : b.q*y < b.k) : b.H x < b.H y := by
  have hp := hx.trans hxy
  have hm := b.Q_left_inc hxy hy hd
  have hq := zero_lt_one.trans (b.Q_left_gt (hxy.trans hy) hd)
  simp only [H, Ψ, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right (b.product_inc hx hxy ht) hq).trans
    (mul_lt_mul_of_pos_left hm (mul_pos (Real.rpow_pos_of_pos hp _) (b.R_pos hp)))

theorem high_inc {x y : ℝ} (hx : b.ρ < x) (hxy : x < y)
    (hd : 0 < b.d) (ht : b.q*y < b.k) : b.H x < b.H y := by
  have hp := b.ρ_pos.trans hx
  have hy := hp.trans hxy
  have hax := (sub_pos.mp hd).trans hx
  have hm : b.Q x < b.Q y := by
    rw [b.Q_right hax, b.Q_right (hax.trans hxy)]
    gcongr
  have hq : 0 < b.Q x := div_pos (sub_pos.mpr hx) (sub_pos.mpr hax)
  simp only [H, Ψ, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right (b.product_inc hp hxy ht) hq).trans
    (mul_lt_mul_of_pos_left hm (mul_pos (Real.rpow_pos_of_pos hy _) (b.R_pos hy)))

end Positive.Profile

namespace Positive
variable {p : Params} {b : Profile}

theorem Represents.alpha_nonpos (h : Represents p b) (hd : 0 < b.d) : p.α ≤ 0 := by
  have hA := h.A ▸ b.A_pos
  have he : p.α * (1+p.A) = b.u * (p.A-b.ρ)*(p.A+b.S) := by
    simpa only [correction, sub_self, mul_zero, zero_mul, zero_add] using h.correction_eq p.A
  apply nonpos_of_mul_nonpos_left (b := 1+p.A) _ (by linarith)
  rw [he, ← h.A]
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos
    (sub_neg.mpr (sub_pos.mp hd))) (add_pos b.A_pos b.S_pos)).le

theorem Represents.range (h : Represents p b) : p.saddleRange := by
  exact p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)

theorem Represents.positive_at_root (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0) : 0 < b.F w := by
  have hf := h.force hw hwa.ne
  rw [Saddle.W, he, mul_zero, zero_div, Profile.W] at hf
  have hu := mul_pos b.u_pos (b.H_left_pos hw (by rwa [h.A]) hd)
  apply pos_of_mul_pos_right _ (gamma_bounds b.q_pos).1.le
  linarith only [hf,hu]

theorem Represents.low_projection (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0)
    (z : Saddle.Flights p) : z.i.h < Saddle.height p w := by
  by_contra! hu
  have ht : Saddle.height p w ∈ Ioc 0 z.i.h :=
    ⟨Saddle.height_pos p h.range hw hwa.ne,hu⟩
  obtain ⟨hl,hA,hh⟩ := z.left _ ht
  have hlt := (Saddle.height_anti p h.range).injOn ⟨hl,hA.le⟩ ⟨hw,hwa.le⟩ hh
  have hf := z.restoring_left (h.alpha_nonpos hd) _ ht
  rw [hlt,Saddle.W,he,mul_zero,zero_div] at hf
  exact lt_irrefl _ hf

namespace Wings
variable {W V : ℝ → ℝ} {v : Flight W} {u : Flight V} (a : Wings b v u)

include a

theorem lowBound (hF : v.h < b.F b.A) {x : ℝ} (hx : x ∈ Ioc 0 v.h) :
    b.q*a.l x < b.k := by
  apply b.below_turn (a.left x hx).1
  rw [a.left_F hx]
  exact sub_pos.mpr (hx.2.trans_lt hF)

theorem highBound (hF : v.h < b.F b.A) {x : ℝ} (hx : x ∈ Ioc 0 (min v.h u.h)) :
    b.q*a.r x < b.k := by
  have hr : x ∈ Ioc 0 u.h := ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  apply b.below_turn (b.A_pos.trans (a.right x hr))
  rw [a.right_F hr]
  exact sub_pos.mpr ((hx.2.trans (min_le_left _ _)).trans_lt hF)

theorem extraRoot_secant {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ v.h)
    (hd : 0 < b.d) (hF : v.h < b.F b.A) : W y - W x ≤ (y - x) / 4 := by
  have hl : x ∈ Ioc 0 v.h := ⟨hx, hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 v.h := ⟨hx.trans hxy, hy⟩
  have hm := b.low_inc (a.left y hr).1 (a.l_dec hx hxy hy) (a.left x hl).2 hd (a.lowBound hF hl)
  rw [a.Lforce y hr, a.Lforce x hl, Profile.W, Profile.W, a.left_F hl, a.left_F hr]
  nlinarith only [mul_lt_mul_of_pos_left hm b.u_pos,
    mul_lt_mul_of_pos_right (gamma_bounds b.q_pos).2 (sub_pos.mpr hxy)]

theorem extraRoot_switch {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ min v.h u.h)
    (hd : 0 < b.d) (hF : v.h < b.F b.A) (ho : W x ≤ V x) : W y < V y := by
  have hx' : x ∈ Ioc 0 (min v.h u.h) := ⟨hx, hxy.le.trans hy⟩
  have hy' : y ∈ Ioc 0 (min v.h u.h) := ⟨hx.trans hxy, hy⟩
  have hv := hy.trans (min_le_left _ _)
  have hu := hy.trans (min_le_right _ _)
  have hρ := a.beyond_root hx' hd ho
  have hr := a.r_inc hx hxy hu
  have hl := b.low_inc (a.left y ⟨hx.trans hxy,hv⟩).1 (a.l_dec hx hxy hv)
    (a.left x ⟨hx,hxy.le.trans hv⟩).2 hd (a.lowBound hF ⟨hx,hxy.le.trans hv⟩)
  have hh := b.high_inc hρ hr hd (a.highBound hF hy')
  have h₁ := sub_nonpos.mpr ho
  rw [a.difference hx'] at h₁
  apply sub_neg.mp
  rw [a.difference hy']
  exact mul_neg_of_pos_of_neg b.u_pos (by
    linarith only [hl, hh, nonpos_of_mul_nonpos_right h₁ b.u_pos])

theorem extraRoot_duration (hm : v.Match u)
    (hd : 0 < b.d) (hF : v.h < b.F b.A) : u.duration < v.duration := by
  obtain ⟨c, hc, he⟩ := hm.equal_force
  let sw : v.Switch u := ⟨c, hc.1, hc.2.trans_le (min_le_left _ _),
    hc.2.trans_le (min_le_right _ _), fun x hx => lt_of_not_ge (fun ho =>
      he.not_lt (a.extraRoot_switch hx.1 hx.2 hc.2.le hd hF ho)),
    fun x hx => a.extraRoot_switch hc.1 hx.1 hx.2 hd hF he.le⟩
  obtain ⟨X⟩ := v.has_motion
  obtain ⟨Y⟩ := u.has_motion
  exact sw.secant hm X Y (fun _ _ h₁ h₂ h₃ =>
    a.extraRoot_secant (hc.1.trans h₁) h₂ h₃ hd hF)
end Wings

theorem Represents.extraRoot_attracts (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0)
    (z : Saddle.Flights p) : z.e.duration < z.i.duration := by
  let v := Flights.of_saddle z
  have hF : v.i.h < b.F b.A := by
    have hu := h.low_projection hd hw hwa he z
    rw [← h.height hw, Profile.height] at hu
    exact hu.trans (sub_lt_self _ (h.positive_at_root hd hw hwa he))
  exact (v.wings h).extraRoot_duration v.common hd hF

/-- Any third equilibrium strictly between 0 and A enforces uniqueness
for the positive nest on the source side, without a slope criterion. -/
theorem Represents.extraRoot_unique (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0)
    {m : Plane} (hm : 0 < m.2) : (p.field.nest m).Subsingleton := by
  intro Γ hΓ Γ' hΓ'
  by_contra! hn
  obtain ⟨u⟩ := (Saddle.regular_nest h.range hm).between Γ hΓ Γ' hΓ' hn
  have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : (-u.D) x = 0) : 0 < deriv (-u.D) x := by
    obtain ⟨z, h'⟩ := u.multiplier x hx (neg_eq_zero.mp hz)
    rw [(u.smooth x hx).hasDerivAt.neg.deriv, h', neg_pos, sub_neg,
      ← Real.exp_zero, Real.exp_lt_exp, sub_neg]
    exact h.extraRoot_attracts hd hw hwa he z
  have hh := upcross u.ab (fun t ht => (u.smooth t ht).neg) hc (by simp [u.Da])
  simp [u.Db] at hh

theorem Profile.below_linear {x : ℝ} (hx : 0 < x) (hf : 0 < b.F x) :
    b.q*x < b.k*(1-b.A) := by
  have hk := b.k_pos
  have hq := b.q_pos
  have hA := b.A_pos
  by_contra! hn
  have h₁ : -(b.q*x) ≤ b.k*(b.A-1) := by linarith only [hn]
  have h₂ : -1 ≤ b.k*(b.A-1)/(b.q*x) :=
    (le_div_iff₀ (mul_pos hq hx)).mpr (by simpa using h₁)
  have h₃ : 0 < b.k*b.A/((1+b.q)*x^2) := by positivity
  have hr : 0 < 1+b.r x := by unfold Profile.r; linarith only [h₂,h₃]
  exact hf.not_gt (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hx _)) hr) hk)

/-- Strict slack in the linear slope bound forces a strict ratio
comparison, even in the case where the corrected root has zero shift. -/
theorem Profile.strict_quotient {x y : ℝ} (hA : 1 < b.A) (hx : 0 < x) (hxy : x < y)
    (hs : b.s < b.k*(b.A-1)/b.q) :
    b.R x / (1 + b.r x) < b.R y / (1 + b.r y) := by
  have hy := hx.trans hxy
  have hrx := b.r_pos hA hx
  have hry := b.r_pos hA hy
  have hS := b.S_pos
  have h₁ : b.k*(b.A-1)/b.q ≤ y*b.r y := by
    have hid : y*b.r y = b.k*(b.A-1)/b.q + b.k*b.A/((1+b.q)*y) := by
      have hq := b.q_pos
      unfold Profile.r
      field_simp
    rw [hid]
    have hA' := b.A_pos
    have hk := b.k_pos
    have hq := b.q_pos
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : b.S < 1 + (1 + y) * b.r y := by
    unfold Profile.s at hs
    linarith only [hs,h₁,hry]
  unfold Profile.R
  rw [div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [
    mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hxy),
    mul_le_mul_of_nonneg_left (b.scaled_r_dec hA hx hxy) (by positivity : 0 ≤ y + b.S)]

theorem Wings.shift_of_slope
    {W V : ℝ → ℝ} {v : Flight W} {u : Flight V} (a : Wings b v u) (hm : v.Match u)
    (hA : 1 < b.A) (hs : b.s < b.k*(b.A-1)/b.q) : 0 < b.d := by
  obtain ⟨c, hc, he⟩ := hm.equal_force
  have hc' : c ∈ Ioc 0 (min v.h u.h) := ⟨hc.1,hc.2.le⟩
  obtain ⟨hl,hlA⟩ := a.left c ⟨hc.1,hc.2.le.trans (min_le_left _ _)⟩
  have hr := a.right c ⟨hc.1,hc.2.le.trans (min_le_right _ _)⟩
  have hr' := b.A_pos.trans hr
  by_contra! hd
  have ql : b.Q (a.l c) ≤ 1 := by
    rw [b.Q_left hlA]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr hlA).le)
  have qr : 1 ≤ b.Q (a.r c) := by
    rw [b.Q_right hr]
    linarith only [div_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr hr).le]
  have hh : b.B (a.l c) < b.B (a.r c) := by
    rw [b.B_factor, b.B_factor]
    apply lt_of_le_of_lt (mul_le_of_le_one_right
      (div_pos (b.R_pos hl) (add_pos zero_lt_one (b.r_pos hA hl))).le ql)
    exact (Profile.strict_quotient hA hl (hlA.trans hr) hs).trans_le
      (le_mul_of_one_le_right (div_pos (b.R_pos hr') (add_pos zero_lt_one (b.r_pos hA hr'))).le qr)
  have hneg := mul_neg_of_pos_of_neg (mul_pos (mul_pos b.u_pos b.k_pos)
    (sub_pos.mpr ((b.F_neg hA b.A_pos).trans hc.1))) (sub_neg.mpr hh)
  rw [← a.scaled_difference hc' hA,he,sub_self] at hneg
  exact lt_irrefl _ hneg

theorem Represents.flip_bound (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0)
    (z : Saddle.Flights p) :
    1 < b.flip.A ∧ b.flip.s < b.flip.k*(b.flip.A-1)/b.flip.q := by
  let v := Flights.of_saddle z
  let a := v.wings h
  obtain ⟨c, hc, hW⟩ := v.common.equal_force
  have hc' : c ∈ Ioc 0 (min v.i.h v.e.h) := ⟨hc.1, hc.2.le⟩
  have hρ := a.beyond_root hc' hd hW.le
  have hF : v.i.h < b.F b.A := by
    have hu := h.low_projection hd hw hwa he z
    rw [← h.height hw, Profile.height] at hu
    exact hu.trans (sub_lt_self _ (h.positive_at_root hd hw hwa he))
  have hf : 0 < b.F (a.r c) := by
    rw [a.right_F ⟨hc.1,hc.2.le.trans (min_le_right _ _)⟩]
    exact sub_pos.mpr ((hc.2.trans_le (min_le_left _ _)).trans hF)
  have hu := Profile.below_linear (b.ρ_pos.trans hρ) hf
  have hk := b.k_pos
  have hq := b.q_pos
  have hA := b.A_pos
  have ht : 0 < 1-b.A :=
    pos_of_mul_pos_right ((mul_pos hq (b.ρ_pos.trans hρ)).trans hu) hk.le
  constructor
  · change 1 < 1/b.A
    exact (lt_div_iff₀ hA).mpr (by linarith)
  rw [b.flip_s]
  change b.d/b.A < b.k*(1/b.A-1)/b.q
  field_simp
  unfold Profile.d
  nlinarith only [hu,mul_lt_mul_of_pos_left hρ hq, mul_pos hq hA]

/-- A single additional equilibrium below the positive damping
root gives uniqueness in *both* nests. -/
theorem Represents.extraRoot_pair (h : Represents p b) (hd : 0 < b.d)
    {w : ℝ} (hw : 0 < w) (hwa : w < p.A) (he : p.R w = 0)
    {m n : Plane} (hm : 0 < m.2) (hn : n.2 < 0)
    (hu : m ∈ p.field.marks) (hl : n ∈ p.field.marks) :
    (p.field.nest m).encard = 1 ∧ (p.field.nest n).encard = 1 := by
  have up := Saddle.regular_nest h.range hm
  have dn := Saddle.regular_nest (p.flipped_range h.range)
    (show 0 < (p.flipPoint n).2 from div_pos (neg_pos.mpr hn) h.range.1)
  have s := PositiveChart.of_regular h.range.1 up dn
  obtain ⟨Γ,hΓ⟩ := hu
  obtain ⟨Δ,hΔ⟩ := hl
  obtain ⟨z⟩ := up.flight Γ hΓ
  obtain ⟨hA,hs⟩ := h.flip_bound hd hw hwa he z
  obtain ⟨v⟩ := s.down.flight Δ hΔ
  have hd' := (v.wings h.flip).shift_of_slope v.common hA hs
  have u₁ := h.extraRoot_unique hd hw hwa he hm
  have u₂ := s.down.unique_of_criterion h.flip hd' (hs.le.trans (le_max_right _ _))
  rw [u₁.eq_singleton_of_mem hΓ, u₂.eq_singleton_of_mem hΔ, encard_singleton, encard_singleton]
  exact ⟨rfl,rfl⟩
end Positive
end FourCycles
