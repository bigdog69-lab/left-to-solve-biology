import Network
import FourCycles.Orbits

namespace Chemical
open QuadraticODE Set
noncomputable section

theorem touch {Γ : Set Point} {a : Point} (ha : FourCycles.Surrounds Γ a)
    (hp : 0 < a.1 ∧ 0 < a.2) : ∃ z ∈ Γ, 0 < z.1 ∧ 0 < z.2 := by
  by_contra hn
  let S : Set Point := ({a.1} : Set ℝ) ×ˢ Ici a.2
  have hs : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_Ici
  have ht : S ⊆ Γᶜ := by
    intro z hz h
    have he : z.1 = a.1 := hz.1
    exact hn ⟨z, h, he.symm ▸ hp.1, lt_of_lt_of_le hp.2 hz.2⟩
  have hm : a ∈ S := ⟨rfl, mem_Ici.mpr (le_refl a.2)⟩
  have hb : Bornology.IsBounded S := ha.2.subset (hs.subset_connectedComponentIn hm ht)
  exact not_bddAbove_Ici a.2 (hb.snd_of_prod (singleton_nonempty _)).bddAbove

def kinetic (F : FourCycles.Field) : Prop :=
  0 ≤ F.X.yy ∧ 0 ≤ F.X.y ∧ 0 < F.X.c ∧ 0 ≤ F.Y.xx ∧ 0 ≤ F.Y.x ∧ 0 < F.Y.c

theorem strongFaces (F : FourCycles.Field) (hk : kinetic F) :
    (∀ y : ℝ, 0 ≤ y → 0 < (F.eval (0,y)).1) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < (F.eval (x,0)).2) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hk
  constructor <;> intro x hx <;>
    simp [FourCycles.Field.eval, FourCycles.Poly.eval] <;> positivity

theorem splitFlow (rs ss : List Reaction) (z : Point) :
    flow (rs ++ ss) z = flow rs z + flow ss z := by
  induction rs with
  | nil => simp [flow]
  | cons r rs ih => simp [flow, ih, add_assoc]

def channel (s : Source) (up down : ℕ × ℕ) (k : ℝ) : List Reaction :=
  if h : 0 < k then [⟨s,up,k,h⟩]
  else if h' : k < 0 then [⟨s,down,-k,neg_pos.mpr h'⟩] else []

def change (s : Source) (p : ℕ × ℕ) (k : ℝ) (z : Point) : Point :=
  let a := counts s
  let w := k * z.1^a.1 * z.2^a.2
  (w * ((p.1:ℝ) - a.1), w * ((p.2:ℝ) - a.2))

theorem channelFlow (s : Source) (up down : ℕ × ℕ) (k : ℝ) (z : Point)
    (h : 0 ≤ k ∨ ((down.1:ℝ) + up.1 = 2*(counts s).1 ∧
      (down.2:ℝ) + up.2 = 2*(counts s).2)) :
    flow (channel s up down k) z = change s up k z := by
  rcases lt_trichotomy 0 k with pos | zero | neg
  · simp [channel,pos,flow,term,change]
  · subst k
    apply Prod.ext <;> simp [channel,flow,change]
  · obtain ⟨h₁,h₂⟩ := h.resolve_left (not_le.mpr neg)
    have h₃ : (down.1:ℝ) = 2*(counts s).1 - up.1 := eq_sub_of_add_eq h₁
    have h₄ : (down.2:ℝ) = 2*(counts s).2 - up.2 := eq_sub_of_add_eq h₂
    apply Prod.ext <;> simp [channel,not_lt.mpr neg.le,neg,flow,term,change,h₃,h₄] <;> ring

def realize (F : FourCycles.Field) : List Reaction :=
  channel .xx (3,0) (1,0) F.X.xx ++ channel .xy (2,1) (0,1) F.X.xy ++
  channel .yy (1,2) (0,0) F.X.yy ++ channel .x (2,0) (0,0) F.X.x ++
  channel .y (1,1) (0,0) F.X.y ++ channel .empty (1,0) (0,0) F.X.c ++
  channel .xx (2,1) (0,0) F.Y.xx ++ channel .xy (1,2) (1,0) F.Y.xy ++
  channel .yy (0,3) (0,1) F.Y.yy ++ channel .x (1,1) (0,0) F.Y.x ++
  channel .y (0,2) (0,0) F.Y.y ++ channel .empty (0,1) (0,0) F.Y.c

set_option maxHeartbeats 800000 in
theorem realized (F : FourCycles.Field) (hk : kinetic F) :
    flow (realize F) = F.eval := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hk
  funext z
  unfold realize
  simp only [splitFlow]
  rw [channelFlow .xx (3,0) (1,0) F.X.xx z (by right; norm_num [counts])]
  rw [channelFlow .xy (2,1) (0,1) F.X.xy z (by right; norm_num [counts])]
  rw [channelFlow .yy (1,2) (0,0) F.X.yy z (Or.inl h₁)]
  rw [channelFlow .x (2,0) (0,0) F.X.x z (by right; norm_num [counts])]
  rw [channelFlow .y (1,1) (0,0) F.X.y z (Or.inl h₂)]
  rw [channelFlow .empty (1,0) (0,0) F.X.c z (Or.inl h₃.le)]
  rw [channelFlow .xx (2,1) (0,0) F.Y.xx z (Or.inl h₄)]
  rw [channelFlow .xy (1,2) (1,0) F.Y.xy z (by right; norm_num [counts])]
  rw [channelFlow .yy (0,3) (0,1) F.Y.yy z (by right; norm_num [counts])]
  rw [channelFlow .x (1,1) (0,0) F.Y.x z (Or.inl h₅)]
  rw [channelFlow .y (0,2) (0,0) F.Y.y z (by right; norm_num [counts])]
  rw [channelFlow .empty (0,1) (0,0) F.Y.c z (Or.inl h₆.le)]
  apply Prod.ext <;> simp [change,counts,FourCycles.Field.eval,FourCycles.Poly.eval] <;> ring

end
end Chemical
