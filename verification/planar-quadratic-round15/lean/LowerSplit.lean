import BarrierFive

/-!
# Three reaction lists attaining the three minima with one field

Replace the reaction 2Y → X + 4Y at rate h by 2Y → X + 2Y at
rate h and 2Y → 3Y at rate 2h. Their summed contribution remains
(h y², 2h y²). Splitting 2X → 3X + Y into 2X → 3X
and 2X → 2X + Y leaves the same field with products of size at most three.
-/
namespace Chemical.Nests.CapFour
noncomputable section

def w : ℝ := 1/10^45
def h : ℝ := 1 - w^2
def v : ℝ := 1 + w * (1 + 1/10^42)

def exampleList : List Reaction :=
  [⟨.xx,(3,1),1/4,by norm_num⟩,
   ⟨.xy,(0,0),1,by norm_num⟩,
   ⟨.yy,(1,2),h,by norm_num [h,w]⟩,
   ⟨.yy,(0,3),2*h,by norm_num [h,w]⟩,
   ⟨.y,(0,0),h*(1+v),by norm_num [h,v,w]⟩,
   ⟨.empty,(0,1),h*v,by norm_num [h,v,w]⟩]

theorem same_field : flow exampleList = flow CapFive.exampleList := by
  funext z
  apply Prod.ext
  all_goals norm_num [exampleList,CapFive.exampleList,flow,term,counts,h,v,w]
  all_goals ring

theorem field_eq : flow exampleList = CapFive.system.eval :=
  same_field.trans CapFive.field_eq

theorem exact : Apart (flow exampleList) := by
  rw [same_field]
  exact CapFive.exact

theorem size : exampleList.length = 6 := rfl

theorem products : ∀ r ∈ exampleList, r.dst.1 + r.dst.2 ≤ 4 := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rational : ∀ r ∈ exampleList, ∃ q : ℚ, (q : ℝ) = r.rate := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1/4,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨1 - (1/10^45)^2,by norm_num [h,w]⟩
  · exact ⟨2*(1 - (1/10^45)^2),by norm_num [h,w]⟩
  · exact ⟨(1-(1/10^45)^2)*(2+(1/10^45)*(1+1/10^42)),by norm_num [h,v,w]⟩
  · exact ⟨(1-(1/10^45)^2)*(1+(1/10^45)*(1+1/10^42)),by norm_num [h,v,w]⟩

#print axioms Chemical.Nests.CapFour.same_field
#print axioms Chemical.Nests.CapFour.exact
#print axioms Chemical.Nests.CapFour.size
#print axioms Chemical.Nests.CapFour.products
#print axioms Chemical.Nests.CapFour.rational
end
end Chemical.Nests.CapFour

namespace Chemical.Nests.CapThree
open Chemical.Nests.CapFour (w h v)
noncomputable section

def exampleList : List Reaction :=
  [⟨.xx,(3,0),1/4,by norm_num⟩,
   ⟨.xx,(2,1),1/4,by norm_num⟩,
   ⟨.xy,(0,0),1,by norm_num⟩,
   ⟨.yy,(1,2),h,by norm_num [h,w]⟩,
   ⟨.yy,(0,3),2*h,by norm_num [h,w]⟩,
   ⟨.y,(0,0),h*(1+v),by norm_num [h,v,w]⟩,
   ⟨.empty,(0,1),h*v,by norm_num [h,v,w]⟩]

theorem same_field : flow exampleList = flow CapFive.exampleList := by
  funext z
  apply Prod.ext
  all_goals norm_num [exampleList,CapFive.exampleList,flow,term,counts,h,v,w]
  all_goals ring

theorem field_eq : flow exampleList = CapFive.system.eval :=
  same_field.trans CapFive.field_eq

theorem exact : Apart (flow exampleList) := by
  rw [same_field]
  exact CapFive.exact

theorem size : exampleList.length = 7 := rfl

theorem products : ∀ r ∈ exampleList, r.dst.1 + r.dst.2 ≤ 3 := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rational : ∀ r ∈ exampleList, ∃ q : ℚ, (q : ℝ) = r.rate := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1/4,by norm_num⟩
  · exact ⟨1/4,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨1 - (1/10^45)^2,by norm_num [h,w]⟩
  · exact ⟨2*(1 - (1/10^45)^2),by norm_num [h,w]⟩
  · exact ⟨(1-(1/10^45)^2)*(2+(1/10^45)*(1+1/10^42)),by norm_num [h,v,w]⟩
  · exact ⟨(1-(1/10^45)^2)*(1+(1/10^45)*(1+1/10^42)),by norm_num [h,v,w]⟩

#print axioms Chemical.Nests.CapThree.same_field
#print axioms Chemical.Nests.CapThree.exact
#print axioms Chemical.Nests.CapThree.size
#print axioms Chemical.Nests.CapThree.products
#print axioms Chemical.Nests.CapThree.rational
end
end Chemical.Nests.CapThree
