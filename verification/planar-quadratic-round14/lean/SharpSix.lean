import SixLower

/-!
# The six-reaction lower bound for two positive foci is sharp

The smaller equilibrium is stable and the larger one unstable.
Consequently a positive smooth Dulac factor cannot make the divergence
have a fixed sign on the entire positive quadrant for all six-reaction
systems. This example concerns equilibria, without assuming cycles.
-/

namespace Chemical.Nests.SixFoci
open FourCycles Chemical.Three Set
noncomputable section

def exampleList : List Reaction :=
  [⟨.xx,(3,0),36/25,by norm_num⟩,
   ⟨.xx,(2,1),66/35,by norm_num⟩,
   ⟨.xy,(0,0),1,by norm_num⟩,
   ⟨.yy,(1,2),1/10,by norm_num⟩,
   ⟨.x,(2,0),24/25,by norm_num⟩,
   ⟨.empty,(0,1),144/35,by norm_num⟩]

theorem products : ∀ r ∈ exampleList, r.dst.1 + r.dst.2 ≤ 3 := by
  intro r hr
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem system :
    network exampleList =
      ⟨⟨36/25,-1,1/10,24/25,0,0⟩,⟨66/35,-1,0,0,0,144/35⟩⟩ := by
  norm_num [exampleList,network,plus,one,counts]

theorem signs :
    (1,6) ∈ (network exampleList).good ∧
    (6,12) ∈ (network exampleList).good ∧
    (network exampleList).trace (1,6) = -79/25 ∧
    (network exampleList).trace (6,12) = 6/25 := by
  rw [system]
  norm_num [Field.good,Field.eval,Field.trace,Field.det,Poly.eval,Poly.dx,Poly.dy,Prod.ext_iff]

theorem sharp : IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧
    (∀ r ∈ rs, r.dst.1 + r.dst.2 ≤ 3) ∧
    ∃ p ∈ (network rs).good, ∃ q ∈ (network rs).good, Pos p ∧ Pos q ∧ p ≠ q} 6 := by
  constructor
  · exact ⟨exampleList,rfl,products,_,signs.1,_,signs.2.1,by norm_num [Pos],
      by norm_num [Pos],by norm_num [Prod.ext_iff]⟩
  · rintro _ ⟨rs,rfl,hs,_,hp,_,hq,mp,mq,hn⟩
    exact six_for_foci hs hp hq mp mq hn

#print axioms Chemical.Nests.SixFoci.sharp
end
end Chemical.Nests.SixFoci
