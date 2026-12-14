import Goel72

/-!
# Products of size at most two exclude two occupied nests

This short argument already rules out two distinct positive equilibria
with nonreal eigenvalues. Each channel with source 2X has nonpositive
net X increment, and the symmetrical statement holds for 2Y. A pair
of ordered equilibria would force a strictly positive pure square.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three

theorem two_cap_coeff (rs : List Reaction) (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 2) :
    (network rs).X.xx ≤ 0 ∧ (network rs).Y.yy ≤ 0 := by
  induction rs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons r rs ih =>
    obtain ⟨hx,hy⟩ := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
    have h := hs r (List.mem_cons_self)
    have h₁ : (r.dst.1 : ℝ) ≤ 2 := by exact_mod_cast (show r.dst.1 ≤ 2 by omega)
    have h₂ : (r.dst.2 : ℝ) ≤ 2 := by exact_mod_cast (show r.dst.2 ≤ 2 by omega)
    have ha := add_nonpos (mul_nonpos_of_nonneg_of_nonpos r.pos.le (sub_nonpos.mpr h₁)) hx
    have hb := add_nonpos (mul_nonpos_of_nonneg_of_nonpos r.pos.le (sub_nonpos.mpr h₂)) hy
    cases he : r.src <;> constructor <;> simp [network,plus,one,he,counts] <;> assumption

theorem two_cap_foci {rs : List Reaction} (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 2)
    {a b : Plane} (ha : a ∈ (network rs).good) (hb : b ∈ (network rs).good)
    (hpa : Pos a) (hpb : Pos b) : a = b := by
  by_contra hn
  obtain ⟨e,p,q,h⟩ := occupy ha hb hpa hpb hn
  have hu := h.first_square
  obtain ⟨hx,hy⟩ := two_cap_coeff rs hs
  cases e
  · exact hu.not_ge hx
  · simp only [ordered,ite_true,flipped] at hu
    exact hu.not_ge hy

theorem two_cap (rs : List Reaction) (hs : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 2) :
    ¬ Separated (flow rs) := by
  intro h
  obtain ⟨_,_,ha,hb,hpa,hpb,hne⟩ := marked_pair rs h
  exact hne (two_cap_foci hs ((disk_marks _).subset_good ha)
    ((disk_marks _).subset_good hb) hpa hpb)

#print axioms Chemical.Nests.two_cap
end Chemical.Nests

namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem two_cap_impossible (rs : List Channel) (hs : productBound rs 2) :
    ¬ twoSeparated rs := by
  intro h
  apply two_cap _ _ (toSeparated h)
  intro r hr
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hr
  exact hs s hs'

#print axioms PlanarOrderTwo.two_cap_impossible
end PlanarOrderTwo
