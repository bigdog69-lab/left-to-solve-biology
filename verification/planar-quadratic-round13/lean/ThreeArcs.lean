import ThreeAttracting
import FourCycles.Peaks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The horizontal projection of the normalized three-channel fields

The first component is affine in y. Thus Gerko's frame theorem applies
directly with height x. The integral identity below aligns the resulting
traversal with the primitive return used in the annular bound.
-/

namespace Chemical.Three
open FourCycles Set

structure TwoArcs {F : FourCycles.Field} (L : Loop F) where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a < b
  bc : b < c
  closed : L.z c = L.z a
  periodic : Function.Periodic L.z (c - a)
  rising : ∀ t ∈ Ioo a b, 0 < (F.eval (L.z t)).1
  falling : ∀ t ∈ Ioo b c, (F.eval (L.z t)).1 < 0
  turn_a : (F.eval (L.z a)).1 = 0
  turn_b : (F.eval (L.z b)).1 = 0
  low : ∀ t, (L.z a).1 ≤ (L.z t).1
  high : ∀ t, (L.z t).1 ≤ (L.z b).1
  strict : (L.z a).1 < (L.z b).1

private def vertical : Frame := ⟨(0,-1),(1,0), by norm_num [wedge]⟩

private theorem height_x (v : Plane) : vertical.y v = v.1 := by
  simp [vertical, Frame.y, wedge]

private theorem arcs {F : FourCycles.Field} (L : Loop F) (h : F.T (0,-1) = 0) :
    Nonempty (TwoArcs L) := by
  obtain ⟨s⟩ := vertical.nonempty_span L h
  refine ⟨⟨s.a,s.b,s.c,s.ab,s.bc,s.closed,s.periodic,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [height_x] using s.up
  · simpa only [height_x] using s.down
  · simpa only [height_x] using s.bottom
  · simpa only [height_x] using s.top
  · simpa only [height_x] using s.lo
  · simpa only [height_x] using s.hi
  · simpa only [height_x] using s.strict

theorem arcs9 {c d e : ℝ} (L : Loop (f9 c d e)) : Nonempty (TwoArcs L) := by
  apply arcs
  simp [f9, FourCycles.Field.T, FourCycles.Field.quad, Poly.quad, Poly.eval]

theorem arcs10 {c d e : ℝ} (L : Loop (f10 c d e)) : Nonempty (TwoArcs L) := by
  apply arcs
  simp [f10, FourCycles.Field.T, FourCycles.Field.quad, Poly.quad, Poly.eval]

variable {F : FourCycles.Field} {L : Loop F}

/-- Adapted from FourCycles.Saddle.TwoArcs.period_eq. -/
theorem TwoArcs.period_eq (d : TwoArcs L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) : d.c - d.a = L.T := by
  rcases lt_trichotomy (d.c - d.a) L.T with h | h | h
  · have hd : 0 < d.c - d.a := sub_pos.mpr (d.ab.trans d.bc)
    exact (hno _ ⟨hd, h⟩ (by simpa using d.periodic 0)).elim
  · exact h
  · have hlt : d.a + L.T < d.c := by linarith
    have he := L.per d.a
    rcases lt_trichotomy (d.a + L.T) d.b with hb | hb | hb
    · have hh := d.rising _ ⟨lt_add_of_pos_right _ L.pos, hb⟩
      rw [he, d.turn_a] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := d.strict
      rw [← hb, he] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := d.falling _ ⟨hb, hlt⟩
      rw [he, d.turn_a] at hh
      exact (lt_irrefl _ hh).elim

theorem TwoArcs.integral_eq (d : TwoArcs L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    (∫ t in d.a..d.c, F.trace (L.z t)) = ∫ t in 0..L.T, F.trace (L.z t) := by
  have hp : Function.Periodic (fun t => F.trace (L.z t)) L.T :=
    fun t => congrArg F.trace (L.per t)
  have hh := hp.intervalIntegral_add_eq d.a 0
  have he : d.a + L.T = d.c := by linarith [d.period_eq hno]
  simpa only [he, zero_add] using hh

end Chemical.Three
