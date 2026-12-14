import OrderedBase
import Mathlib.Tactic.LinearCombination

/-!
# Ordering two positive equilibria

Distinct equilibria with nonreal eigenvalues rotate oppositely by the
secant argument. We compare their slopes using the mixed coefficients.
A second comparison uses the angular velocities of the linearizations
on the radial vectors. These steps require only the weak face signs.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three

variable {F : FourCycles.Field} {p q : Plane}

theorem radial (hp : p ∈ F.good) :
    F.rotation p p = (F.X.x - F.Y.y)*p.1*p.2 + F.X.y*p.2^2 - F.Y.x*p.1^2 +
      2*F.X.c*p.2 - 2*F.Y.c*p.1 := by
  have h₁ : F.X.eval p = 0 := congrArg Prod.fst hp.1
  have h₂ : F.Y.eval p = 0 := congrArg Prod.snd hp.1
  unfold Field.rotation Poly.tangent Poly.dx Poly.dy
  unfold Poly.eval at h₁ h₂
  linear_combination 2*p.1*h₂ - 2*p.2*h₁

private theorem cross_sign (hp : p ∈ F.good) : F.Y.dx p * F.X.dy p < 0 := by
  have h := good_rotation (v := (0,1)) hp (by simp)
  simpa [Field.rotation, Poly.tangent] using h

/-- On the two rays, a failure of strict slope order would force both
x to increase and y to decrease, contradicting that slope comparison. -/
private theorem slope (s : FaceSigns F) (mp : Pos p) (mq : Pos q)
    (py : 0 < F.X.dy p) (qx : 0 < F.Y.dx q)
    (px : F.Y.dx p < 0) (qy : F.X.dy q < 0) :
    q.2*p.1 < p.2*q.1 := by
  by_contra! hr
  have hp := mul_pos py mq.1
  have hq := mul_neg_of_neg_of_pos qy mp.1
  have hk := mul_pos qx mp.2
  have hl := mul_neg_of_neg_of_pos px mq.2
  unfold Poly.dy at hp hq
  unfold Poly.dx at hk hl
  have hx : p.1 < q.1 := by
    by_contra! he
    linarith only [hp,hq,mul_le_mul_of_nonneg_left hr s.yy,
      mul_le_mul_of_nonneg_left he s.y]
  have hy : q.2 < p.2 := by
    by_contra! he
    linarith only [hk,hl,mul_le_mul_of_nonneg_left hr s.xx,
      mul_le_mul_of_nonneg_left he s.x]
  exact hr.not_gt (mul_lt_mul hy hx.le mp.1 mp.2.le)

/-- Weak increase of x forces strict increase of both coordinates and
a strictly positive constant term in the second component. -/
private theorem ordered_of_le (s : FaceSigns F) (hp : p ∈ F.good) (hq : q ∈ F.good)
    (mp : Pos p) (mq : Pos q) (px : F.Y.dx p < 0) (qx : 0 < F.Y.dx q)
    (hx : p.1 ≤ q.1) : Ordered F p q := by
  have py : 0 < F.X.dy p := pos_of_mul_neg_right (cross_sign hp) px.le
  have qy : F.X.dy q < 0 := neg_of_mul_neg_right (cross_sign hq) qx.le
  have rot := slope s mp mq py qx px qy
  have rp : F.rotation p p < 0 := neg_of_mul_pos_right
    (good_rotation hp (show p ≠ 0 from fun h => mp.1.ne' (congrArg Prod.fst h))) px.le
  have rq : 0 < F.rotation q q := pos_of_mul_pos_right
    (good_rotation hq (show q ≠ 0 from fun h => mq.1.ne' (congrArg Prod.fst h))) qx.le
  have xy : F.X.xy < 0 := by
    by_contra! h
    have := add_nonneg (add_nonneg (mul_nonneg h mq.1.le)
      (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) s.yy) mq.2.le)) s.y
    exact qy.not_ge this
  have yx : F.Y.xy < 0 := by
    by_contra! h
    have := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) s.xx) mp.1.le)
      (mul_nonneg h mp.2.le)) s.x
    exact px.not_ge this
  have r := sub_neg.mpr (lt_trans
    (mul_neg_of_neg_of_pos rp (mul_pos mq.1 mq.2))
    (mul_pos rq (mul_pos mp.1 mp.2)))
  rw [radial hp,radial hq] at r
  have h : 0 < F.Y.c * (q.2 - p.2) := by
    by_contra! hn
    have hx₂ := mul_nonneg (mul_nonneg s.Y (mul_pos mp.2 mq.2).le) (sub_nonneg.mpr hx)
    have hy₂ := mul_nonpos_of_nonpos_of_nonneg hn (mul_pos mp.1 mq.1).le
    have hr := mul_nonneg (sub_pos.mpr rot).le
      (add_nonneg (mul_nonneg s.y (mul_pos mp.2 mq.2).le)
        (mul_nonneg s.x (mul_pos mp.1 mq.1).le))
    linarith only [r,hx₂,hy₂,hr]
  have hy := sub_pos.mp (pos_of_mul_pos_right h s.X)
  have hl := pos_of_mul_pos_left h (sub_pos.mpr hy).le
  have hx' : p.1 < q.1 := by
    by_contra! hh
    exact rot.not_ge (mul_le_mul hy.le hh mq.1.le mq.2.le)
  exact ⟨hp,hq,mp,mq,hx',hy,rot,py,qx,px,qy,xy,yx,hl,s,rp,rq⟩

private theorem swap_good (hp : p ∈ F.good) : p.swap ∈ (Horizontal.swap F).good := by
  have h₁ : F.X.eval p = 0 := congrArg Prod.fst hp.1
  have h₂ : F.Y.eval p = 0 := congrArg Prod.snd hp.1
  have h := hp.2
  constructor
  · unfold Poly.eval at h₁ h₂
    apply Prod.ext <;> simp [Field.eval,Horizontal.swap,Horizontal.swapPoly,Poly.eval]
    · linear_combination h₂
    · linear_combination h₁
  · simp [Field.trace,Field.det,Horizontal.swap,Horizontal.swapPoly,Poly.dx,Poly.dy] at h ⊢
    linarith only [h]

private theorem orient (s : FaceSigns F) (hp : p ∈ F.good) (hq : q ∈ F.good)
    (mp : Pos p) (mq : Pos q) (px : F.Y.dx p < 0) (qx : 0 < F.Y.dx q) :
    (∃ u v, Ordered F u v) ∨ (∃ u v, Ordered (Horizontal.swap F) u v) := by
  rcases le_total p.1 q.1 with h|h
  · exact Or.inl ⟨p,q,ordered_of_le s hp hq mp mq px qx h⟩
  have py : 0 < F.X.dy p := pos_of_mul_neg_right (cross_sign hp) px.le
  have qy : F.X.dy q < 0 := neg_of_mul_neg_right (cross_sign hq) qx.le
  have r := slope s mp mq py qx px qy
  have hy : q.2 ≤ p.2 := by
    by_contra! he
    exact r.not_ge (mul_le_mul he.le h mq.1.le mq.2.le)
  refine Or.inr ⟨q.swap,p.swap,ordered_of_le s.swap (swap_good hq) (swap_good hp)
    ⟨mq.2,mq.1⟩ ⟨mp.2,mp.1⟩ ?_ ?_ hy⟩
  · simpa [Horizontal.swap,Horizontal.swapPoly,Poly.dx,Poly.dy,add_comm] using qy
  · simpa [Horizontal.swap,Horizontal.swapPoly,Poly.dx,Poly.dy,add_comm] using py

theorem occupy {rs : List Reaction} {a b : Plane} (ha : a ∈ (network rs).good)
    (hb : b ∈ (network rs).good) (hpa : Pos a) (hpb : Pos b) (hne : a ≠ b) :
    ∃ e : Bool, ∃ p q : Plane, Ordered (network (ordered e rs)) p q := by
  have hor : (∃ u v, Ordered (network rs) u v) ∨
      (∃ u v, Ordered (Horizontal.swap (network rs)) u v) := by
    rcases mul_neg_iff.mp (good_opposite ha hb hne) with ⟨h,k⟩|⟨h,k⟩
    · exact orient (signs rs) hb ha hpb hpa k h
    · exact orient (signs rs) ha hb hpa hpb h k
  rcases hor with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,by simpa [ordered,flipped] using h⟩

#print axioms Chemical.Nests.occupy
end Chemical.Nests
