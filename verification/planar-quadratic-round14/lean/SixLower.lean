import CountSix
import Marks14
import GerkoBridge

/-!
# Six reactions are necessary for separated positive cycles

At the higher equilibrium the sign of the first polynomial's y derivative
forces a positive pure x² coefficient in that component. The opposite
signs of the second polynomial's x derivative force one in the second
component as well. A product of size at most three cannot provide both
from a single channel. Ordered radial rotations exclude systems without
linear terms, which finishes the count.
-/
namespace Chemical.Nests
open FourCycles Chemical.Three Set
variable {F : FourCycles.Field} {p q : Plane}

theorem Ordered.first_square (h : Ordered F p q) : 0 < F.X.xx := by
  have hx := sub_pos.mpr h.hx
  have hy := sub_pos.mpr h.hy
  have hep : F.X.eval p = 0 := congrArg Prod.fst h.hp.1
  have heq : F.X.eval q = 0 := congrArg Prod.fst h.hq.1
  have eq : F.X.xx * (p.1*q.1*(q.1-p.1)) + p.1*(q.2-p.2)*F.X.dy q =
      F.X.yy*(p.1*(q.2-p.2)^2+p.2^2*(q.1-p.1)) +
      F.X.y*(p.2*(q.1-p.1)) + F.X.c*(q.1-p.1) := by
    unfold Poly.eval at hep heq
    unfold Poly.dy
    linear_combination p.1*heq - q.1*hep
  apply pos_of_mul_pos_left _ (mul_pos (mul_pos h.mp.1 h.mq.1) hx).le
  have hn := mul_neg_of_pos_of_neg (mul_pos h.mp.1 hy) h.qy
  have hc := mul_nonneg h.signs.yy (add_nonneg
    (mul_nonneg h.mp.1.le (sq_nonneg (q.2-p.2))) (mul_nonneg (sq_nonneg p.2) hx.le))
  linarith only [eq, hn, hc, mul_nonneg h.signs.y (mul_pos h.mp.2 hx).le,
    mul_nonneg h.signs.Y hx.le]

theorem Ordered.second_square (h : Ordered F p q) : 0 < F.Y.xx := by
  have ha := h.px
  have hb := h.qx
  unfold Poly.dx at ha hb
  by_contra! hh
  linarith only [ha,hb,mul_neg_of_neg_of_pos h.yx (sub_pos.mpr h.hy),
    mul_nonpos_of_nonpos_of_nonneg hh (sub_pos.mpr h.hx).le]

theorem Ordered.need_linear (h : Ordered F p q) :
    ¬ (F.X.x = 0 ∧ F.X.y = 0 ∧ F.Y.x = 0 ∧ F.Y.y = 0) := by
  rintro ⟨hx,hy,hj,hk⟩
  have hp := h.rp
  have hq := h.rq
  rw [radial h.hp,hx,hy,hj,hk] at hp
  rw [radial h.hq,hx,hy,hj,hk] at hq
  linarith only [mul_neg_of_neg_of_pos hp h.mq.1, mul_pos hq h.mp.1,
    mul_nonneg h.signs.Y (sub_pos.mpr h.rot).le]

theorem ordered_len (rs : List Reaction) (e : Bool) : (ordered e rs).length = rs.length := by
  cases e <;> simp [ordered]

theorem six_for_foci {rs : List Reaction} (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    {a b : Plane} (ha : a ∈ (network rs).good) (hb : b ∈ (network rs).good)
    (hpa : Pos a) (hpb : Pos b) (hne : a ≠ b) : 6 ≤ rs.length := by
  obtain ⟨e,p,q,h⟩ := occupy ha hb hpa hpb hne
  by_contra! hl
  have hc : (ordered e rs).length ≤ 5 := by rw [ordered_len]; omega
  exact h.need_linear (sparse5 hc (ordered_size e hsize) h.first_square h.second_square
    h.c h.xy h.yx h.py h.hp.1 h.mp)

def Separated (v : Plane → Plane) : Prop :=
  ∃ Γ ∈ positiveCycles v, ∃ Δ ∈ positiveCycles v,
    Disjoint {z | Surrounds Γ z} {z | Surrounds Δ z}

theorem marked_pair (rs : List Reaction) (h : Separated (flow rs)) :
    ∃ a b : Plane, a ∈ (network rs).marks ∧ b ∈ (network rs).marks ∧
      Pos a ∧ Pos b ∧ a ≠ b := by
  rw [← network_eval] at h
  obtain ⟨Γ,hΓ,Δ,hΔ,hd⟩ := h
  obtain ⟨a,ha,hpa,hsa⟩ := Three.mark hΓ
  obtain ⟨b,hb,hpb,hsb⟩ := Three.mark hΔ
  refine ⟨a,b,⟨Γ,positive_internal_cycle hΓ,ha.1,hsa⟩,
    ⟨Δ,positive_internal_cycle hΔ,hb.1,hsb⟩,hpa,hpb,?_⟩
  rintro rfl
  exact Set.disjoint_left.mp hd hsa hsb

theorem six_lower (rs : List Reaction) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (h : Separated (flow rs)) : 6 ≤ rs.length := by
  obtain ⟨_,_,ha,hb,hpa,hpb,hne⟩ := marked_pair rs h
  exact six_for_foci hsize ((disk_marks _).subset_good ha) ((disk_marks _).subset_good hb)
    hpa hpb hne

#print axioms six_for_foci
#print axioms six_lower
end Chemical.Nests
