import PositiveCompare
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
From the polynomial certificate to the paired derivative comparison.
The functions below are the normalized quotient Q and the restoring term g.
-/
namespace Chemical.Positive
noncomputable section

def raw (τ C B x : ℝ) := -τ/(x-1) - C/x + B/x^2

def restoring (Δ c x : ℝ) := Δ*x^2*(x-1)/((1+c)*x-c)^2

theorem diffRaw {τ C B x : ℝ} (hx : x ≠ 0) (h : x ≠ 1) :
    HasDerivAt (raw τ C B) (τ/(x-1)^2 + (C*x-2*B)/x^3) x := by
  have hi := hasDerivAt_id' x
  have h1 : x-1 ≠ 0 := sub_ne_zero.mpr h
  have ha := (hasDerivAt_const x (-τ)).div (hi.sub_const 1) h1
  have hb := (hasDerivAt_const x C).div hi hx
  have hc := (hasDerivAt_const x B).div (hi.pow 2) (pow_ne_zero 2 hx)
  convert (ha.sub hb).add hc using 1
  · rfl
  simp only [Nat.cast_ofNat, Pi.pow_apply, pow_one, Nat.reduceSub]
  field_simp
  ring

theorem diffRawProduct {τ C B x : ℝ} (hx : x ≠ 0) (h : x ≠ 1) :
    deriv (fun z => (z-1) * raw τ C B z) x = (-(C+B)*x+2*B)/x^3 := by
  have h1 : x-1 ≠ 0 := sub_ne_zero.mpr h
  change deriv ((fun z : ℝ => z - 1) * raw τ C B) x = _
  rw [(((hasDerivAt_id' x).sub_const 1).mul (diffRaw (τ:=τ) (C:=C) (B:=B) hx h)).deriv]
  unfold raw
  field_simp
  ring

private def tq (τ C B t : ℝ) := -τ*(1-t)/t - C*(1-t) + B*(1-t)^2
private def ts (τ C B t : ℝ) := τ/t^2 + C - 2*B*(1-t)

private theorem rawAt {τ C B t : ℝ} (ht : t ≠ 0) (hs : 0 < 1-t) :
    raw τ C B (1/(1-t)) = tq τ C B t := by
  have h : 1/(1-t)-1 = t/(1-t) := by field_simp; ring
  unfold raw tq
  rw [h]
  field_simp

private theorem slopeAt {τ C B Δ c t : ℝ} (ht : t ≠ 0) (hs : 0 < 1-t)
    (hd : 0 < Δ) :
    deriv (raw τ C B) (1/(1-t)) / restoring Δ c (1/(1-t)) =
      ts τ C B t * (1-t)^3 * (1+c*t)^2 / (Δ*t) := by
  have hx : 1/(1-t) ≠ 0 := by positivity
  have h : 1/(1-t)-1 = t/(1-t) := by field_simp; ring
  have hn : 1/(1-t) ≠ 1 := sub_ne_zero.mp (h ▸ div_ne_zero ht hs.ne' : 1/(1-t)-1 ≠ 0)
  have he : (1+c)*(1/(1-t))-c = (1+c*t)/(1-t) := by field_simp; ring
  rw [(diffRaw hx hn).deriv]
  unfold restoring ts
  rw [h, he]
  field_simp
  ring

private theorem eqAt {c d u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : tq (1-c-d) (2*c+d) (c*d) (-u) = tq (1-c-d) (2*c+d) (c*d) v) :
    u*v*(2*c+d-2*c*d+c*d*(v-u)) = 1-c-d := by
  unfold tq at he
  field_simp at he
  apply mul_left_cancel₀ (show u+v ≠ 0 by positivity)
  linarith only [he]

private theorem tsLeft {c d u v m : ℝ} (hu : 0 < u)
    (hm : d*u*v*m = 1-c-d) (hp : d*m = 2*c+d-2*c*d+c*d*(v-u)) :
    ts (1-c-d) (2*c+d) (c*d) (-u) = (u+v)*d*(m-c*u)/u := by
  unfold ts
  field_simp
  linarith only [hm, congrArg (fun z : ℝ => u^2*z) hp]

private theorem tsRight {c d u v m : ℝ} (hv : 0 < v)
    (hm : d*u*v*m = 1-c-d) (hp : d*m = 2*c+d-2*c*d+c*d*(v-u)) :
    ts (1-c-d) (2*c+d) (c*d) v = (u+v)*d*(m+c*v)/v := by
  unfold ts
  field_simp
  linarith only [hm, congrArg (fun z : ℝ => v^2*z) hp]


private theorem inRayCoordinates {c d u v Δ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < Δ)
    (hu : 0 < u) (hv : 0 < v) (hr : c*u < 1) (hv' : v < 1)
    (hτ : 0 < 1-c-d) (hfocus : (1-c-d)^2 < 4*(1+c)*d)
    (he : tq (1-c-d) (2*c+d) (c*d) (-u) = tq (1-c-d) (2*c+d) (c*d) v) :
    ts (1-c-d) (2*c+d) (c*d) (-u) * (1- -u)^3 * (1+c*(-u))^2 / (Δ*(-u)) <
      ts (1-c-d) (2*c+d) (c*d) v * (1-v)^3 * (1+c*v)^2 / (Δ*v) := by
  let m := (2*c+d-2*c*d+c*d*(v-u))/d
  have hp : d*m = 2*c+d-2*c*d+c*d*(v-u) := by unfold m; field_simp
  have hm : d*u*v*m = 1-c-d := by
    rw [show d*u*v*m = u*v*(d*m) by ring, hp]
    exact eqAt hu hv he
  have hcmp := exceptionalComparison hc hd hu hv hr hv' hτ hfocus hm hp
  rw [tsLeft hu hm hp, tsRight hv hm hp]
  calc
    _ = (u+v)*d/Δ * ((1+u)^3*(1-c*u)^2*(c*u-m)/u^2) := by field_simp; ring
    _ < (u+v)*d/Δ * ((1-v)^3*(1+c*v)^2*(m+c*v)/v^2) :=
      mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        (by linarith only [hcmp])) (by positivity)
    _ = _ := by field_simp

/-- Paired comparison for the exceptional case of (9). -/
theorem exceptionalSlopes {c d a b Δ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < Δ)
    (ha : c/(1+c) < a) (ha' : a < 1) (hb : 1 < b)
    (hτ : 0 < 1-c-d) (hfocus : (1-c-d)^2 < 4*(1+c)*d)
    (he : raw (1-c-d) (2*c+d) (c*d) a = raw (1-c-d) (2*c+d) (c*d) b) :
    deriv (raw (1-c-d) (2*c+d) (c*d)) a / restoring Δ c a <
    deriv (raw (1-c-d) (2*c+d) (c*d)) b / restoring Δ c b := by
  have hap : 0 < a := lt_trans (by positivity) ha
  have hbp : 0 < b := by linarith only [hb]
  let u := 1/a-1
  let v := 1-1/b
  have hu : 0 < u := sub_pos.mpr ((lt_div_iff₀ hap).mpr (by linarith))
  have hv : 0 < v := sub_pos.mpr ((div_lt_iff₀ hbp).mpr (by linarith))
  have hr : c*u < 1 := by
    unfold u
    field_simp
    linarith only [(div_lt_iff₀ (by positivity : 0 < 1+c)).mp ha]
  have hv' : v < 1 := sub_lt_self _ (by positivity)
  have haa : a = 1/(1- -u) := by unfold u; field_simp; ring
  have hbb : b = 1/(1-v) := by unfold v; field_simp; ring
  have hsu : 0 < 1- -u := by linarith
  have hsv : 0 < 1-v := by linarith
  rw [haa, hbb, rawAt (neg_ne_zero.mpr hu.ne') hsu, rawAt hv.ne' hsv] at he
  rw [haa, hbb, slopeAt (neg_ne_zero.mpr hu.ne') hsu hΔ, slopeAt hv.ne' hsv hΔ]
  exact inRayCoordinates hc hd hΔ hu hv hr hv' hτ hfocus he

end
end Chemical.Positive
