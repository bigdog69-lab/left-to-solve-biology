import Paths
import LayerCount
import Mathlib.Data.Finset.Sort

/-!
# From physical paths to the layer count

Identify the counting data with the adjusted-coordinate geometry. Sort the
useful splitting turns, obtain the witnesses for each actual route, and
apply the guard estimate. The time condition uses the total number of
splits, including the ones that are not useful.
-/

namespace Honeycomb.LayerCount.Data

open Honeycomb.Paths (Site X Z)

/-- Identifications at the interface of the two models. The reserved
guards are the ones at or below Ci that are not early ordinary guards.
The last two hypotheses are precisely the two tests for usefulness. -/
structure Match (d : Data Site) (b : Honeycomb.Paths.Run) : Prop where
  l : b.l = d.l
  r : b.r = d.r
  i : b.i = d.i
  T : b.T = d.T
  Ci : b.Ci = d.C d.i
  CT : b.CT = d.C d.T
  guards : ∀ q, q ∈ d.G ↔ b.P q ∧ ∃ v, (d.r : ℤ) < v ∧ v ≤ d.T ∧ b.due q v
  extra : ∀ q, q ∈ d.extra ↔ q ∈ d.G ∧ Honeycomb.Paths.C q ≤ d.C d.i ∧ ¬ b.G₀ q
  V : ∀ q, q ∈ d.V d.i ↔ b.V q
  S : ∀ q, q ∈ d.S (d.C d.i) ↔ b.S q
  child : ∀ u ∈ d.useful, b.burn (b.x u, -b.x u - b.m u, b.m u) ((u : ℤ)+1)
  clear : ∀ u ∈ d.useful, ∀ q, Z q = b.m u → b.x u < X q → ¬ b.due q u

variable {d : Data Site} {b : Honeycomb.Paths.Run}

/-- The odd splitting parity comes from the finite set of split times. -/
theorem Match.useful (h : d.Match b) (run : d.Run) {u : ℕ} (hu : u ∈ d.useful) :
    b.Useful u := by
  obtain ⟨bounds,odd⟩ := Finset.mem_filter.mp (run.useful hu)
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp bounds
  have cu := run.rises u (by omega) (by omega)
  have ci := run.rises d.i (by omega) (by omega)
  refine ⟨?_,?_,?_,h.child u hu,h.clear u hu⟩
  · rw [h.l]; omega
  · rw [h.i]; omega
  · rw [Honeycomb.Paths.Run.c, h.Ci, h.i]
    omega

theorem Match.guard (h : d.Match b) {q : Site} (hq : b.G₂ q) : q ∈ d.extra := by
  obtain ⟨inside,cap,whenDue,notEarly⟩ := hq
  rw [h.r,h.T] at whenDue
  rw [h.Ci] at cap
  exact (h.extra q).mpr ⟨(h.guards q).mpr ⟨inside,whenDue⟩,cap,notEarly⟩

/-- Enumerate the useful turns in decreasing order. The geometry supplies
the injective map required by the counting argument. -/
theorem Match.paths (h : d.Match b) (run : d.Run) : d.Paths := by
  intro clock
  let u (a : Fin d.useful.card) := d.useful.orderEmbOfFin rfl a.rev
  have useful (a : Fin d.useful.card) : b.Useful (u a) :=
    h.useful run (d.useful.orderEmbOfFin_mem rfl a.rev)
  have order (a k : Fin d.useful.card) (lt : a.val < k.val) :
      (u k : ℤ) < u a :=
    Int.ofNat_lt.mpr ((d.useful.orderEmbOfFin rfl).strictMono
      (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr lt)))
  have ready (j : ℤ) (hj : 1 ≤ j) (stop : j ≤ d.useful.card) :
      b.i + 2*j ≤ b.deadline := by
    rw [Honeycomb.Paths.Run.deadline,h.i,h.T,h.CT,h.Ci]
    exact clock j hj stop
  obtain ⟨f,good,inj⟩ := b.path_injection (u := fun a => (u a : ℤ)) useful order ready
  refine ⟨f,?_,inj⟩
  intro a
  rcases good a with guard | ⟨burn,late⟩
  · exact Or.inl (h.guard guard)
  · exact Or.inr ⟨(h.S _).mpr burn,fun early => late ((h.V _).mp early)⟩

/-- Useful splits are paid for by the residual guard budget. -/
theorem useful_bound (a : d.Restart) (run : d.Run) (strip : d.Strip)
    (h : d.Match b) (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    size d.useful ≤
      d.R d.T - d.R d.r + d.B d.T / 2 - d.B (d.r-1) / 2 - d.excess :=
  (path_count a run strip (h.paths run) time).trans (remaining a run strip)

/-- The C-row estimate with all path witnesses constructed. The local
restart, growth and strip facts remain hypotheses. In the case of a lone
nonsplitting step no strip or path data are required. -/
theorem geometric_layer_bound (a : d.Restart) (run : d.Run)
    (strip : d.r < d.i → d.Strip)
    (geometry : d.r < d.i → ∃ b : Honeycomb.Paths.Run, d.Match b)
    (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    d.v d.i ≤ d.R d.T - d.R d.k + d.B d.T / 2 - d.Bstar / 2 + d.χ := by
  apply layer_bound a run strip _ time
  intro lt
  obtain ⟨_,h⟩ := geometry lt
  exact h.paths run

#print axioms geometric_layer_bound
#print axioms Match.paths
#print axioms useful_bound

end Honeycomb.LayerCount.Data
