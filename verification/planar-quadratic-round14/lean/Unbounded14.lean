import SevenNests
import SixLower

/-!
# What changes when the bound on product size is dropped

Goel's question 7.2 explicitly imposes a size bound of three on each
product. In the larger class from his introduction, two channels with
source 2Y in the seven-reaction example collapse to a single channel.
This gives a six-reaction upper bound. The support count alone still
forces at least five reactions.
-/
namespace Chemical.Nests.Unbounded
open FourCycles Chemical.Three
noncomputable section

def τ : ℝ := 5/42 + 1/10^42

def exampleList : List Reaction :=
  [⟨.xx,(3,0),1,by norm_num⟩,
   ⟨.xy,(0,0),τ,by norm_num [τ]⟩,
   ⟨.yy,(25,54),τ^2/50,by norm_num [τ]⟩,
   ⟨.x,(0,1),1,by norm_num⟩,
   ⟨.empty,(1,0),387/800,by norm_num⟩,
   ⟨.y,(0,0),27*τ/25,by norm_num [τ]⟩]

theorem field_eq : flow exampleList = Seven.system.eval := by
  funext z
  apply Prod.ext <;> norm_num [exampleList,flow,term,counts,τ,Seven.system,
    FourCycles.Field.eval,Poly.eval] <;> ring

theorem witness : exampleList.length = 6 ∧ Apart (flow exampleList) ∧
    ∀ r ∈ exampleList, r.dst.1 + r.dst.2 ≤ 79 ∧ ∃ q : ℚ, (q : ℝ) = r.rate := by
  refine ⟨rfl, field_eq.symm ▸ Seven.apart_system, ?_⟩
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨5/42 + 1/10^42,by norm_num [τ]⟩
  · exact ⟨(5/42 + 1/10^42)^2/50,by norm_num [τ]⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨387/800,by norm_num⟩
  · exact ⟨27*(5/42 + 1/10^42)/25,by norm_num [τ]⟩

theorem support {rs : List Reaction} {p q : Plane}
    (h : Ordered (network rs) p q) : 5 ≤ rs.length := by
  have hu : mult rs .xx ≠ 0 := fun hz => h.first_square.ne' (absent (zero_mult hz)).1
  have hv : mult rs .xy ≠ 0 := fun hz => h.xy.ne (absent (zero_mult hz)).1
  have hw : mult rs .empty ≠ 0 := fun hz => h.c.ne' (absent (zero_mult hz)).2
  have hsum := total rs
  by_cases hy : mult rs .yy = 0
  · have ht := missing_yy h.first_square h.xy h.py h.hp.1 h.mp (absent (zero_mult hy)).1
    have h1 : mult rs .x ≠ 0 := fun hd => ht.1.ne (absent (zero_mult hd)).1
    have h2 : mult rs .y ≠ 0 := fun hd => ht.2.ne' (absent (zero_mult hd)).1
    omega
  have hl : mult rs .x + mult rs .y ≠ 0 := by
    intro he
    have h1 := absent (zero_mult (show mult rs .x = 0 by omega))
    have h2 := absent (zero_mult (show mult rs .y = 0 by omega))
    exact h.need_linear ⟨h1.1,h2.1,h1.2,h2.2⟩
  omega

theorem five_lower (rs : List Reaction) (h : Separated (flow rs)) : 5 ≤ rs.length := by
  obtain ⟨_,_,ha,hb,hpa,hpb,hne⟩ := marked_pair rs h
  obtain ⟨e,p,q,hp,_,_⟩ := occupy_marks ha hb hpa hpb hne
  exact (support hp).trans_eq (ordered_len rs e)

#print axioms Chemical.Nests.Unbounded.witness
#print axioms Chemical.Nests.Unbounded.five_lower
end
end Chemical.Nests.Unbounded
