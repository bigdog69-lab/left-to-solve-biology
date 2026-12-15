import HHBundle
import HHMesh

/-!
# Durations of the two integration meshes
The center integration halves each step. Both computations use the same
physical clock and the same upper bracket for the final arc.
-/
noncomputable section
namespace HHBundle
open HHMesh

def tick (P n : ℕ) : ℝ := (n:ℝ) / (if P = 192 then (2:ℝ)^15 else 2^14)

private theorem halves (xs : List ℕ) :
    ((xs.flatMap fun t => [t,t]).map (tick 192)).sum = (xs.map (tick 128)).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, ih]
    unfold tick
    norm_num
    <;> ring

theorem elapsed (P k : ℕ) :
    ((schedule P k).map (tick P)).sum = duration k := by
  let ts := ((prefixBoxes k).map Box.len) ++ (if k = 47 then [endBox.len] else [])
  have h : (ts.map (tick 128)).sum = duration k := by
    dsimp only [ts]
    rw [List.map_append,List.sum_append,List.map_map]
    have c : tick 128 ∘ Box.len = Box.time := rfl
    rw [c]
    by_cases e : k = 47
    · subst k
      rw [if_pos rfl,List.map_singleton,List.sum_singleton,duration,if_pos rfl]
      rfl
    · rw [if_neg e,List.map_nil,List.sum_nil,add_zero,duration,if_neg e]
      rfl
  by_cases e : P = 192
  · subst P
    exact (halves ts).trans h
  · have d : tick P = tick 128 := by funext n; simp [tick,e]
    unfold schedule
    simp only [if_neg e,d]
    exact h

theorem span_of_check {P k : ℕ} {xs : List Raw} (ok : checkList P k xs = true) :
    (xs.map (fun a => a.time P)).sum = duration k := by
  simp only [checkList,Bool.and_eq_true,beq_iff_eq] at ok
  rw [← elapsed P k,← ok.1.1,List.map_map]
  rfl

#print axioms HHBundle.span_of_check
end HHBundle
