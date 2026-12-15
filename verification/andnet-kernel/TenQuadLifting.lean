import TenQuadTable
import Lifting
import Family

namespace Eleven
open AndNetSaturation

theorem lifts104 {V : Type} {P N : V → V → Prop}
    (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬AndNetSinks.Fixed P N x) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs)
    (e : Fin 10 → V) (lab : Labels (rows P N) 10 4 e) :
    Nonempty TenQuadSAT.Model := by
  classical
  obtain ⟨f,h,lex⟩ := mixedMax (by decide) e lab
  have q := labeled_screen d cl bad mi vs full f h
  let w := fun i : Fin 10 => if u : i.val < 4 then Classical.choose (q.privateSet i u) else fun _ => False
  refine ⟨⟨_,_,_,w,q,lex,?_⟩⟩
  · intro i u
    simp only [w,dif_pos u]
    exact Classical.choose_spec (q.privateSet i u)

end Eleven
