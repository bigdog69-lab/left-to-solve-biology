import HHEncodeStrips
import HHEncodeU
import HHEncodeGate
import HHEncodeLite

/-!
# Whole-panel verification with packed coefficient updates

All divisions by the time degree are checked simultaneously. The test
uses one current column, the shared state and tangent, and their mixed
variation. It also covers the center with two zero columns. The result
has the same physical-time meaning as the direct coefficient recurrence.
-/
namespace HHBatch
open HHMixed HHQ HHQ.Pack

def vector (w : Wide) (P j hn den N : ℕ) (u : D) (rs : Rates) : Bool :=
  let z := w.cols (N+1) P j
  let r := fun i => Vec4.fast N P (rs i) z.1
  Vec4.verifyU N P hn den u z.1 z.2.1 z.2.2.1 z.2.2.2 &&
    Vec4.gate N P hn den z.2.1 (r 2) (r 3) &&
    Vec4.gate N P hn den z.2.2.1 (r 0) (r 1) &&
    Vec4.gate N P hn den z.2.2.2 (r 4) (r 5)

variable {w : Wide} {P j hn den N : ℕ} {u : D} {rs : Rates}

theorem vector_sound (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ 10*den < 2^64)
    (hN : N < 64) (hp : P ≤ 192) (r : (w.tbl P j).Rates P N rs)
    (h : vector w P j hn den N u rs = true) :
    Proved (w.tbl P j) P hn den N u := by
  intro J a hs
  apply tracks_of_passes HHMixed.factored_sound hd.1 hs r
  intro k hk
  simp only [vector,Bool.and_eq_true] at h
  obtain ⟨⟨⟨U,M⟩,V⟩,H⟩ := h
  obtain ⟨hu,hm,hv,ht⟩ := w.cols_is (N+1) P j
  have hd' : 0 < den ∧ den < 2^64 := by omega
  have f (i : Fin 6) :=
    Vec4.fast_is hp (show N < 1024 by omega) (rs i) (Vec4.restrict hu)
  rw [Table.passes,decide_eq_true_eq]
  exact ⟨Vec4.verifyU_eq hp hN hh hd hu hm hv ht U hk,
    Vec4.gate_eq hp hN hh hd' hm (f 2) (f 3) M hk,
    Vec4.gate_eq hp hN hh hd' hv (f 0) (f 1) V hk,
    Vec4.gate_eq hp hN hh hd' ht (f 4) (f 5) H hk⟩

theorem vector_proved {wit : HHRate.Witness}
    (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ 10*den < 2^64)
    (hN : N < 64) (hp : P ≤ 192)
    (r : wit.check P (N+2) ((w.tbl P j).u 0).1.1 rs = true)
    (h : vector w P j hn den N u rs = true) :
    Proved (w.tbl P j) P hn den N u :=
  vector_sound hh hd hN hp (HHRate.Witness.rates r) h

#print axioms vector_proved
end HHBatch
