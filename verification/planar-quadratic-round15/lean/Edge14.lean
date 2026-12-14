import OrderedBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A separating vertical line when the first polynomial is linear in y

The equilibria on opposite sides determine the sign of the field along
the line where the first velocity is independent of y.
-/
namespace Chemical.Nests
open FourCycles
variable {F : FourCycles.Field} {p q : Plane}

theorem Ordered.edge_neg (h : Ordered F p q) (_hd : 0 < F.X.xx) (hf : F.X.yy = 0) :
    F.X.eval (-F.X.y / F.X.xy,0) < 0 := by
  have hp : F.X.eval p = 0 := congrArg Prod.fst h.hp.1
  have hq : F.X.eval q = 0 := congrArg Prod.fst h.hq.1
  have h₀ := h.py
  have h₁ := h.qy
  simp only [Poly.dy,hf, mul_zero,zero_mul,add_zero] at h₀ h₁
  have he : 0 < F.X.y := by linarith only [h₀,mul_neg_of_neg_of_pos h.xy h.mp.1]
  let r := -F.X.y / F.X.xy
  have hr : F.X.xy * r + F.X.y = 0 := by
    unfold r
    rw [mul_div_cancel₀ _ h.xy.ne]
    ring
  have ha : p.1 < r := by
    by_contra! hh
    linarith only [hr,h₀,mul_le_mul_of_nonpos_left hh h.xy.le]
  have hb : r < q.1 := by
    by_contra! hh
    linarith only [hr,h₁,mul_le_mul_of_nonpos_left hh h.xy.le]
  have hd := sub_pos.mpr h.hx
  have hD : 0 < F.X.xx*(q.1-p.1)+F.X.xy*(q.2-p.2) := by
    apply pos_of_mul_pos_left _ (mul_pos h.mp.1 h.mq.1).le
    simp only [Poly.eval,hf,zero_mul] at hp hq
    linarith only [congrArg (fun z : ℝ => p.1*z) hq,congrArg (fun z : ℝ => q.1*z) hp,
      mul_pos he (sub_pos.mpr h.rot),mul_nonneg h.signs.Y hd.le]
  have hid : (q.1-p.1)*F.X.eval (r,0) + (r-p.1)*(q.1-r)*
      (F.X.xx*(q.1-p.1)+F.X.xy*(q.2-p.2)) = 0 := by
    simp only [Poly.eval,hf,zero_mul] at hp hq ⊢
    linear_combination (q.1-r)*hp+(r-p.1)*hq-((q.1-r)*p.2+(r-p.1)*q.2)*hr
  apply neg_of_mul_neg_right _ hd.le
  linarith only [hid,mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) hD]
end Chemical.Nests
