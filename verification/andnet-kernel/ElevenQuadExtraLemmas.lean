import ElevenQuadTable

namespace ElevenQuadSAT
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


def ApartAt (r : Model) (t x y z w : Fin 11) : Prop :=
  t ≠ z → t ≠ w → r.a t x → B r.g r.d t y → False

theorem trivialAt {r : Model} {t x y z w : Fin 11}
    (h : t = z ∨ t = w ∨ t.val ≤ x.val ∨ t = y) : ApartAt r t x y z w := by
  intro h1 h2 a b
  rcases h with u|u|u|u
  · exact h1 u
  · exact h2 u
  · exact Nat.not_lt_of_ge u (r.q.order t x a).2
  · subst t
    exact r.q.gir y b.1

theorem cut (r : Model) (x y z w : Fin 11) (u4 : ApartAt r 4 x y z w)
    (u5 : ApartAt r 5 x y z w) (u6 : ApartAt r 6 x y z w) (u7 : ApartAt r 7 x y z w)
    (u8 : ApartAt r 8 x y z w) (u9 : ApartAt r 9 x y z w) (u10 : ApartAt r 10 x y z w) : ¬ Clash r.a r.g r.d x y z w := by
  rintro ⟨t,h1,h2,a,b⟩
  have ord := r.q.order t x a
  have cases : t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u4 h1 h2 a b
  · exact u5 h1 h2 a b
  · exact u6 h1 h2 a b
  · exact u7 h1 h2 a b
  · exact u8 h1 h2 a b
  · exact u9 h1 h2 a b
  · exact u10 h1 h2 a b

end ElevenQuadSAT
