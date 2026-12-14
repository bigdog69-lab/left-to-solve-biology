import SixLower
import Strip14
import CountSixY
import Affine14
import RootExclusion
import SevenNests

/-!
# Goel's question 7.2, the sharp count over reaction lists

The zero pure-y² case uses a strip. The positive pure-y² case is
proved in two ways, an affine identity and an upper root comparison.
-/
namespace Chemical.Nests
open FourCycles Chemical.Three Set

private def Excludes : Prop :=
  ∀ {F : FourCycles.Field} {p q : Plane}, Ordered F p q → Slice F → (L : Loop F) →
    p ∈ F.marks → Surrounds (range L.z) p → (∀ t, Pos (L.z t)) → False

private theorem by_affine : Excludes := by
  intro F p q ho hS L hp hs hz
  exact affine_exclusion hS L hp ho.px hs (congrArg Prod.fst ho.hp.1) ho.mp hz

private theorem by_roots : Excludes := by
  intro F p q ho hS L _ hs hz
  exact ho.root_exclusion hS L hs hz

private theorem count (exclude : Excludes) (rs : List Reaction)
    (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3) (h : Separated (flow rs)) :
    7 ≤ rs.length := by
  by_contra! hn
  obtain ⟨a,b,ha,hb,hpa,hpb,hne⟩ := marked_pair rs h
  obtain ⟨e,p,q,ho,hm,_⟩ := occupy_marks ha hb hpa hpb hne
  have hl : (ordered e rs).length ≤ 6 := by rw [ordered_len]; omega
  have hs := ordered_size e hsize
  have hh := sparse6 hl hs ho.first_square ho.second_square ho ho.need_linear
  rcases ho.signs.yy.eq_or_lt with hz|hc
  · exact ho.no_yy hm ho.first_square hz.symm hh.1
  have hd : 0 ≤ (network (ordered e rs)).X.x := by
    rcases (hh.2 hc).1 with h0|h1
    · exact h0.1.ge
    · exact (ho.x_linear h1.1 h1.2).le
  have hS : Slice (network (ordered e rs)) :=
    ⟨ho.first_square,ho.xy,(hh.2 hc).2.symm,hc,hd,ho.signs.y,ho.signs.Y,hh.1,
      sparse6_y hl hs ho.first_square ho.second_square ho hc⟩
  have hm0 := hm
  obtain ⟨Γ,hΓ⟩ := hm
  have hi : inward (network (ordered e rs)).eval := by rw [network_eval]; exact faces _
  have hpos := (weakPersistence hi ho.mp.1 ho.mp.2 hΓ).2
  obtain ⟨⟨⟨z,hz,hmove,⟨T,hT,hper⟩,rfl⟩,_⟩,_,hsu⟩ := hΓ
  exact exclude ho hS ⟨z,hz,hmove,T,hT,hper⟩ hm0 hsu (fun t => hpos _ ⟨t,rfl⟩)

theorem seven_lower (rs : List Reaction) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (h : Separated (flow rs)) : 7 ≤ rs.length := count by_affine rs hsize h

theorem seven_lower_roots (rs : List Reaction) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (h : Separated (flow rs)) : 7 ≤ rs.length := count by_roots rs hsize h

theorem Apart.separated {v : Plane → Plane} (h : Apart v) : Separated v := by
  obtain ⟨Γ,hΓ,Δ,hΔ,_,_,hd,_⟩ := h
  exact ⟨Γ,hΓ,Δ,hΔ,hd⟩

theorem minimum_seven : IsLeast {n | ∃ rs : List Reaction, rs.length = n ∧
    (∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3) ∧ Separated (flow rs)} 7 := by
  refine ⟨⟨Seven.exampleList,Seven.size,Seven.products,Seven.exact.separated⟩,?_⟩
  rintro n ⟨rs,rfl,hsize,hs⟩
  exact seven_lower rs hsize hs

#print axioms Chemical.Nests.seven_lower
#print axioms Chemical.Nests.seven_lower_roots
#print axioms Chemical.Nests.minimum_seven
end Chemical.Nests
