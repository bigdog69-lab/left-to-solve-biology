import ElevenTriTable

namespace ElevenTriSAT
open Eleven

theorem chainBan (r : Model) (i j k : Fin 11) (a : r.d i j) (b : r.d j k)
    (c : B r.g r.d k i) (h : Forced r.a r.g r.d i k) : False := by
  have aux (u v : Fin 11) (e : r.d u v) : Forced r.a r.g r.d u v := by
    refine ⟨?_,?_⟩
    · rintro ⟨t,ht,f⟩
      exact r.q.forward u v t e ht f.1
    · rintro ⟨t,ht,f⟩
      exact r.q.back u v t e ht f
  exact r.q.collision i j k ⟨r.q.sub _ _ a,r.q.asymm _ _ a⟩
    ⟨r.q.sub _ _ b,r.q.asymm _ _ b⟩ c (aux _ _ a) (aux _ _ b) h

theorem out (r : Model) (T : Fin 11 → Prop) (a : ∃ i, T i) (ind : Ind r.g T) :
    ∃ x, ¬T x ∧ (∃ j, T j ∧ r.g x j) ∧ Choice r.g r.d T x := by
  obtain ⟨x,⟨j,tj,e⟩,ch⟩ := r.q.witnesses T a ind
  exact ⟨x,fun tx => ind x j tx tj e,⟨j,tj,e⟩,ch⟩

end ElevenTriSAT
