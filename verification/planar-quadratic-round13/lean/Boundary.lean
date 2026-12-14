import Pencil
import Network
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The two lines in the pencil cannot carry opposite velocities on the
boundary of the positive quadrant. A line avoiding the lower edge must
be shallow, and one avoiding the left edge must be steep.
-/
namespace Chemical
open FourCycles Pencil
noncomputable section

def Left (p d : Plane) : Prop :=
  ∃ t : ℝ, p.1 + t*d.1 = 0 ∧ 0 ≤ p.2 + t*d.2

def Bottom (p d : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ p.1 + t*d.1 ∧ p.2 + t*d.2 = 0

theorem shallow {p d : Plane} (hx : 0 < p.1) (hy : 0 < p.2) (hd : d ≠ 0)
    (hb : ¬ Bottom p d) :
    0 ≤ d.1*d.2 ∧ 0 < d.1 * (p.2*d.1 - p.1*d.2) ∧ Left p d := by
  have h : d.2 ≠ 0 → (p.1*d.2 - p.2*d.1)*d.2 < 0 := by
    intro hn
    have hs : p.1 + (-p.2/d.2)*d.1 < 0 := by
      by_contra! he
      exact hb ⟨_,he,by rw [div_mul_cancel₀ _ hn]; ring⟩
    rw [show (p.1*d.2 - p.2*d.1)*d.2 = (p.1 + (-p.2/d.2)*d.1)*d.2^2 by
      field_simp; ring]
    exact mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero hn)
  have hh : 0 ≤ d.1*d.2 ∧ 0 < d.1 * (p.2*d.1 - p.1*d.2) := by
    by_cases hn : d.2 = 0
    · have h1 : d.1 ≠ 0 := fun e => hd (Prod.ext e hn)
      rw [hn, mul_zero, mul_zero, sub_zero]
      exact ⟨le_rfl, by nlinarith only [mul_pos hy (sq_pos_of_ne_zero h1)]⟩
    have ha : 0 < d.1 * d.2 :=
      pos_of_mul_pos_right (a := p.2) (by nlinarith only [h hn, mul_pos hx (sq_pos_of_ne_zero hn)]) hy.le
    have hc := mul_neg_of_neg_of_pos (h hn) ha
    exact ⟨ha.le, pos_of_mul_pos_left (b := d.2^2) (by nlinarith only [hc]) (sq_nonneg _)⟩
  have h1 : d.1 ≠ 0 := left_ne_zero_of_mul hh.2.ne'
  refine ⟨hh.1,hh.2,-p.1/d.1,by rw [div_mul_cancel₀ _ h1]; ring,?_⟩
  have he : (p.2 + -p.1/d.1*d.2)*d.1^2 = d.1 * (p.2*d.1 - p.1*d.2) := by field_simp; ring
  exact (pos_of_mul_pos_left (he.symm ▸ hh.2 : 0 < (_ + _)*d.1^2) (sq_nonneg d.1)).le

theorem steep {p d : Plane} (hx : 0 < p.1) (hy : 0 < p.2) (hd : d ≠ 0)
    (hl : ¬ Left p d) :
    0 ≤ d.1*d.2 ∧ 0 < d.2 * (p.1*d.2 - p.2*d.1) ∧ Bottom p d := by
  have hn : (d.2,d.1) ≠ (0 : Plane) := by
    intro h
    exact hd (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hb : ¬ Bottom (p.2,p.1) (d.2,d.1) := by
    rintro ⟨t,h,e⟩
    exact hl ⟨t,e,h⟩
  obtain ⟨h₁,h₂,t,e,h⟩ := shallow hy hx hn hb
  exact ⟨by rw [mul_comm]; exact h₁,h₂,t,h,e⟩

theorem ordered_cross {p d v : Plane} (hx : 0 < p.1) (hy : 0 < p.2)
    (hd : d ≠ 0) (hv : v ≠ 0) (hb : ¬ Bottom p d) (hl : ¬ Left p v) :
    0 ≤ d.1*d.2 ∧ 0 ≤ v.1*v.2 ∧ 0 < wedge d v * (d.1*v.2) := by
  obtain ⟨a,b,_⟩ := shallow hx hy hd hb
  obtain ⟨c,e,_⟩ := steep hx hy hv hl
  have h := mul_pos b (sq_pos_of_ne_zero (left_ne_zero_of_mul e.ne'))
  have k := mul_nonneg a e.le
  refine ⟨a,c,pos_of_mul_pos_right (a := p.2) ?_ hy.le⟩
  unfold wedge
  linarith only [h,k]

theorem edgeLeading {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a*t^2+b*t+c) : 0 ≤ a := by
  by_contra! ha
  have hc : 0 ≤ c := by simpa using h 0 le_rfl
  let t := 1 + (|b|+c+1)/(-a)
  have han := ha.ne
  have hna := neg_pos.mpr ha
  have h1 : 1 < t := lt_add_of_pos_right _ (by positivity)
  have h2 : (-a)*(t-1) = |b|+c+1 := by dsimp [t]; field_simp; ring
  have h3 : a*t + b < -c := by linarith [le_abs_self b]
  nlinarith only [h t (by linarith), mul_lt_mul_of_pos_right h3 (show 0 < t by linarith), mul_le_mul_of_nonneg_left h1.le hc]

theorem axisLeading {F : FourCycles.Field} (hi : inward F.eval) : 0 ≤ F.X.yy ∧ 0 ≤ F.Y.xx := by
  constructor
  · apply edgeLeading (b := F.X.y) (c := F.X.c)
    intro t ht
    simpa [Field.eval,Poly.eval] using hi.1 t ht
  · apply edgeLeading (b := F.Y.x) (c := F.Y.c)
    intro t ht
    simpa [Field.eval,Poly.eval] using hi.2 t ht

end
end Chemical
