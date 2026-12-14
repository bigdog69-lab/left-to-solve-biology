import PositiveDuration
import Ends
import ThreeArcs
import TracePaired

/-!
# Strictly negative divergence integrals for the normalized fields

For each primitive positive orbit the change of coordinates supplies a
pair of flights. The exact correction in the trace integral vanishes at
return, leaving the duration difference controlled by dilation.
-/
namespace Chemical.Three
open FourCycles Set
variable {c d e : ℝ}

theorem Nine.attracting (h : Nine c d e) :
    Attracting (f9 c d e) := by
  intro z T ht hz hper hp hn hno
  let L : Loop (f9 c d e) := ⟨z,hz,hn,T,ht,hper⟩
  obtain ⟨a⟩ := arcs9 L
  have n : Positive.Nine c d e := ⟨h.hc,h.hd.le,h.trace,h.focus,h.arith⟩
  obtain ⟨A,hA,hA',hf⟩ := n.turn
  obtain ⟨p,hp'⟩ := h.paired hA hA' hf a hp
  have hneg := sub_neg.mpr ((n.comparison hA hA' hf).longer p)
  rw [hp',a.integral_eq hno] at hneg
  exact hneg

theorem Ten.attracting (h : Ten c d e) :
    Attracting (f10 c d e) := by
  intro z T ht hz hper hp hn hno
  let L : Loop (f10 c d e) := ⟨z,hz,hn,T,ht,hper⟩
  obtain ⟨a⟩ := arcs10 L
  have n : Positive.Ten c d e := ⟨h.hc,h.trace,h.det⟩
  obtain ⟨A,hA,hA',hf⟩ := n.turn
  obtain ⟨p,hp'⟩ := h.paired hA hA' hf a hp
  have hneg := sub_neg.mpr ((n.comparison hA hA' hf).longer p)
  rw [hp',a.integral_eq hno] at hneg
  exact hneg

#print axioms Nine.attracting
#print axioms Ten.attracting
end Chemical.Three
