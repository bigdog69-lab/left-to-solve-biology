import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20343 (r : Model) : Yes (asgn r) (seeds 20343) :=
  moveClause r 20343 (sparseMask 0xea2bd02bd42bd82bdc2be02be42be82bec2bf0) (by decide +kernel) fun h =>
  let h0 := pos h (eq118 r) rfl
  let h1 := pos h (eq5889 r) rfl
  let h2 := pos h (eq5891 r) rfl
  let h3 := pos h (eq5893 r) rfl
  let h4 := pos h (eq5895 r) rfl
  let h5 := pos h (eq5897 r) rfl
  let h6 := pos h (eq5899 r) rfl
  let h7 := pos h (eq5901 r) rfl
  let h8 := pos h (eq5903 r) rfl
  let h9 := pos h (eq5905 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 4 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 4 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨4, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5888 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5890 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5892 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5894 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h5
      have touch : ¬q5896 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5898 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5900 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5902 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5904 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed20405 (r : Model) : Yes (asgn r) (seeds 20405) :=
  moveClause r 20405 (sparseMask 0xee2bf42bf82bfc2c002c042c082c0c2c102c14) (by decide +kernel) fun h =>
  let h0 := pos h (eq120 r) rfl
  let h1 := pos h (eq5907 r) rfl
  let h2 := pos h (eq5909 r) rfl
  let h3 := pos h (eq5911 r) rfl
  let h4 := pos h (eq5913 r) rfl
  let h5 := pos h (eq5915 r) rfl
  let h6 := pos h (eq5917 r) rfl
  let h7 := pos h (eq5919 r) rfl
  let h8 := pos h (eq5921 r) rfl
  let h9 := pos h (eq5923 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 4 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 4 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨4, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5906 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5908 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5910 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5912 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h5
      have touch : ¬q5914 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5916 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q5918 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5920 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5922 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed20465 (r : Model) : Yes (asgn r) (seeds 20465) :=
  moveClause r 20465 (sparseMask 0xf22c182c1c2c202c242c282c2c2c302c342c38) (by decide +kernel) fun h =>
  let h0 := pos h (eq122 r) rfl
  let h1 := pos h (eq5925 r) rfl
  let h2 := pos h (eq5927 r) rfl
  let h3 := pos h (eq5929 r) rfl
  let h4 := pos h (eq5931 r) rfl
  let h5 := pos h (eq5933 r) rfl
  let h6 := pos h (eq5935 r) rfl
  let h7 := pos h (eq5937 r) rfl
  let h8 := pos h (eq5939 r) rfl
  let h9 := pos h (eq5941 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 4 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 4 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨4, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5924 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5926 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5928 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5930 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h5
      have touch : ¬q5932 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5934 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5936 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q5938 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5940 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
