import Boundary
import AxisCone
import BoundaryZero
import GerkoBridge

/-!
# A third equilibrium forced by the boundary inequalities
No genericity or strictness assumptions are used.
-/
namespace Chemical
open FourCycles Pencil
noncomputable section

def EdgeSign (F : FourCycles.Field) (p d g : Plane) : Prop :=
  ∀ t : ℝ, (p.1+t*d.1 = 0 ∧ 0 ≤ p.2+t*d.2 ∨ 0 ≤ p.1+t*d.1 ∧ p.2+t*d.2 = 0) →
      ∃ k : ℝ, 0 < k ∧ F.eval (p+t • d) = k • g

theorem sign_left {F : FourCycles.Field} {p d g : Plane}
    (hi : inward F.eval) (h : EdgeSign F p d g) (hl : Left p d) : 0 ≤ g.1 := by
  obtain ⟨t,ht,hu⟩ := hl
  obtain ⟨k,hk,e⟩ := h t (.inl ⟨ht,hu⟩)
  have hc := hi.1 _ hu
  rw [show ((0:ℝ),p.2+t*d.2) = p+t • d from Prod.ext ht.symm rfl,e] at hc
  exact nonneg_of_mul_nonneg_right hc hk

theorem sign_bottom {F : FourCycles.Field} {p d g : Plane}
    (hi : inward F.eval) (h : EdgeSign F p d g) (hl : Bottom p d) : 0 ≤ g.2 := by
  obtain ⟨t,ht,hu⟩ := hl
  obtain ⟨k,hk,e⟩ := h t (.inr ⟨ht,hu⟩)
  have hc := hi.2 _ ht
  rw [show (p.1+t*d.1,(0:ℝ)) = p+t • d from Prod.ext rfl hu.symm,e] at hc
  exact nonneg_of_mul_nonneg_right hc hk

theorem strict_edge {F : FourCycles.Field} {p d g : Plane}
    (hi : inward F.eval) (hx : 0 < p.1) (hy : 0 < p.2) (hd : d ≠ 0)
    (h : EdgeSign F p d g) (hg : g ≠ 0)
    (forbid : ∀ z : Plane, ∀ k : ℝ, F.eval z = k • g →
        (z.1 = 0 ∧ 0 < z.2 ∧ g.1 = 0 ∨ 0 < z.1 ∧ z.2 = 0 ∧ g.2 = 0) → False) :
    0 < g.1 ∨ 0 < g.2 := by
  by_contra! hnp
  by_cases hl : Left p d
  · have hz := le_antisymm hnp.1 (sign_left hi h hl)
    obtain ⟨t,ht,hu⟩ := hl
    obtain ⟨k,_,e⟩ := h t (.inl ⟨ht,hu⟩)
    rcases hu.eq_or_lt with he|he
    · exact hg (Prod.ext hz (le_antisymm hnp.2 (sign_bottom hi h ⟨t,ht.ge,he.symm⟩)))
    exact forbid _ k e (.inl ⟨ht,he,hz⟩)
  obtain ⟨_,_,hb⟩ := steep hx hy hd hl
  have hz := le_antisymm hnp.2 (sign_bottom hi h hb)
  obtain ⟨t,ht,hu⟩ := hb
  obtain ⟨k,_,e⟩ := h t (.inr ⟨ht,hu⟩)
  exact forbid _ k e (.inr ⟨lt_of_le_of_ne ht (fun he => hl ⟨t,he.symm,hu.ge⟩),hu,hz⟩)

theorem third {F : FourCycles.Field} (hi : inward F.eval) (definite : F.positiveDefinite)
    {a b : Plane} (ha : a ∈ F.good) (hb : b ∈ F.good) (hne : a ≠ b)
    (ha1 : 0 < a.1) (ha2 : 0 < a.2) (hb1 : 0 < b.1) (hb2 : 0 < b.2) :
    ∃ z, F.eval z = 0 ∧ z ≠ a ∧ z ≠ b := by
  by_contra! hn
  obtain ⟨s,v,hs,h1,hdv,⟨c,hc,hq⟩,hneg⟩ :=
    secondLine definite ha hb hne fun z hz => or_iff_not_imp_left.mpr (hn z hz)
  let d := b-a
  let g := F.quad.eval d
  let p := a + s • d
  change 0 < wedge d v at hdv
  change ∀ t : ℝ, ∃ k : ℝ, k < 0 ∧ F.eval (p+t • v) = k • g at hneg
  have hd := sub_ne_zero.mpr hne.symm
  have hv : v ≠ 0 := by intro hz; simp [hz,wedge] at hdv
  have hcross : 0 < wedge g (J F.quad d v) := by
    have hh := mul_pos (definite d hd) hdv
    rw [← cross_mix] at hh
    exact pos_of_mul_pos_right hh (by norm_num)
  have hg : g ≠ 0 := by intro hz; simp [hz,wedge] at hcross
  have hconv {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1) :
      0 < x+t*(y-x) := by
    rcases ht.eq_or_lt with h|h
    · simpa [← h] using hx
    linarith only [mul_pos h hy, mul_nonneg (sub_nonneg.mpr hu) hx.le]
  have hx : 0 < p.1 := hconv ha1 hb1 hs.le h1.le
  have hy : 0 < p.2 := hconv ha2 hb2 hs.le h1.le
  have cho (t : ℝ) : F.eval (p+t • d) = ((s+t)*(s+t-1)) • g := by
    rw [show p+t • d = a+(s+t) • d by rw [add_smul,← add_assoc],
      field_add,ha.1,show J F a d = -g from (chord ha.1 hb.1).1]
    change (0 : Plane) + (s+t) • -g + (s+t)^2 • g = _
    ext <;> simp <;> ring
  have first : EdgeSign F p d g := by
    intro t ht
    refine ⟨_,?_,cho t⟩
    by_cases hn' : s+t < 0
    · exact mul_pos_of_neg_of_neg hn' (by linarith)
    apply mul_pos
    · by_contra! he
      have h0 : s+t=0 := by linarith
      rcases ht with ⟨e,_⟩|⟨_,e⟩ <;> dsimp [p,d] at e
      · linarith only [e,ha1,congrArg (fun u => u*(b.1-a.1)) h0]
      · linarith only [e,ha2,congrArg (fun u => u*(b.2-a.2)) h0]
    · by_contra! he
      rcases ht with ⟨e,_⟩|⟨_,e⟩ <;> dsimp [p,d] at e
      · linarith only [e,hconv ha1 hb1 (not_lt.mp hn') (sub_nonpos.mp he)]
      · linarith only [e,hconv ha2 hb2 (not_lt.mp hn') (sub_nonpos.mp he)]
  have second : EdgeSign F p v (-g) := by
    intro t _
    obtain ⟨k,hk,e⟩ := hneg t
    exact ⟨-k,neg_pos.mpr hk,by simpa using e⟩
  have flat := no_flat hi p d v hx hy hdv g hcross
    (fun t => by rw [cho]; simp [wedge]; ring)
    (fun t => by obtain ⟨k,_,he⟩ := hneg t; rw [he]; simp [wedge]; ring)
  have exclude (z : Plane) (k : ℝ) (he : F.eval z = k • g)
      (hz : z.1 = 0 ∧ 0 < z.2 ∧ g.1 = 0 ∨ 0 < z.1 ∧ z.2 = 0 ∧ g.2 = 0) : False := by
    have hw : wedge g (F.eval z) = 0 := by rw [he]; simp [wedge]; ring
    rcases hz with ⟨u,w,r⟩|⟨u,w,r⟩
    · exact flat (.inl r) z (.inl ⟨u,w⟩) hw (fun _ => r) (fun e => (w.ne' e).elim)
    · exact flat (.inr r) z (.inr ⟨u,w⟩) hw (fun e => (u.ne' e).elim) (fun _ => r)
  have hplus := strict_edge hi hx hy hd first hg exclude
  have hminus := strict_edge hi hx hy hv second (neg_ne_zero.mpr hg)
    (fun z k e hz => exclude z (-k) (by simpa using e) (by simpa using hz))
  simp only [Prod.fst_neg, Prod.snd_neg, neg_pos] at hminus
  obtain ⟨hxq,hyq⟩ := axisLeading hi
  rcases hplus with h|h <;> rcases hminus with j|j
  · exact h.not_ge j.le
  · obtain ⟨hd',hv',hor⟩ := ordered_cross hx hy hd hv
      (fun he => j.not_ge (sign_bottom hi first he))
      (fun he => (neg_nonneg.mp (sign_left hi second he)).not_gt h)
    exact axisCone definite hxq hyq d v hdv hc hq hd' hv' h j hor
  · obtain ⟨hv',hd',hor⟩ := ordered_cross hx hy hv hd
      (fun he => (neg_nonneg.mp (sign_bottom hi second he)).not_gt h)
      (fun he => j.not_ge (sign_left hi first he))
    exact axisConeSwap definite hxq hyq d v hdv hc hq hd' hv' j h (by unfold wedge at *; linarith only [hor])
  · exact h.not_ge j.le

end
end Chemical
