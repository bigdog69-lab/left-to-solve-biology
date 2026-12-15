import HHBatch
import HHEncodeFactor
import HHEncodeNext

/-!
# A whole-table checker for the HH variational equations

The same check works at either precision. The voltage, gate products,
and nonlinear rate substitutions are performed on packed integers. The
proof reduces the result to the exact arithmetic recurrence and then
to the Taylor coefficients of the physical mixed field.
-/

namespace HHBatch
open HHQ HHMixed
open HHQ.Pack.Vec4

def packed (A : Table) (P hn den N : ℕ) (u : D) (rs : Rates) : Bool :=
  let R := fun i => Pack.Vec4.factored N P (rs i) A.u
  let U := Pack.Vec4.nextU N P hn den u A.u A.m A.n A.h
  let M := Pack.Vec4.nextGate N P hn den A.m (R 2) (R 3)
  let V := Pack.Vec4.nextGate N P hn den A.n (R 0) (R 1)
  let H := Pack.Vec4.nextGate N P hn den A.h (R 4) (R 5)
  U.1 && M.1 && V.1 && H.1 &&
    (List.range N).all (fun k => decide (U.2 k = A.u (k+1) ∧ M.2 k = A.m (k+1) ∧
      V.2 k = A.n (k+1) ∧ H.2 k = A.h (k+1)))

variable {A : Table} {P hn den N : ℕ} {u : D} {rs : Rates}

theorem packed_sound (hd : 0 < den) (hN : N < 1024) (hp : P ≤ 192) (r : A.Rates P N rs)
    (h : packed A P hn den N u rs = true) : Proved A P hn den N u := by
  intro J a hs
  apply tracks_of_passes HHMixed.factored_sound hd hs r
  intro k hk
  simp only [packed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨U,M⟩,V⟩,H⟩,e⟩ := h
  have valid := e k hk
  have f (i : Fin 6) := Pack.Vec4.factored_is hp hN (rs i) A.u
  rw [Pack.Vec4.nextU_eq hp hN.le U hk,
      Pack.Vec4.nextGate_eq hp hN.le (f 2) (f 3) M hk,
      Pack.Vec4.nextGate_eq hp hN.le (f 0) (f 1) V hk,
      Pack.Vec4.nextGate_eq hp hN.le (f 4) (f 5) H hk] at valid
  exact decide_eq_true valid

theorem packed_proved {w : HHRate.Witness}
    (hd : 0 < den) (hN : N < 1024) (hp : P ≤ 192)
    (r : w.check P (N+2) (A.u 0).1.1 rs = true)
    (h : packed A P hn den N u rs = true) : Proved A P hn den N u :=
  packed_sound hd hN hp (HHRate.Witness.rates r) h

#print axioms packed_proved
end HHBatch
