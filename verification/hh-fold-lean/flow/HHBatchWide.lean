import HHBatchPacked
import HHWideWeights

/-!
# Wider scalar multipliers for the center remainder

The derivative of a high-order gate coefficient can exceed 230 bits
before it multiplies the corresponding voltage power. Permit up to 239
bits in those weights and restrict the dot product to fewer than 48
terms. The 480-bit lanes, precision, rounding and output boxes are
unchanged.
-/
namespace HHQ.Pack.Vec

def rateWide (n p : ℕ) (r u : ℕ → B) : Vec :=
  let q := voltage n p u
  let m := n-1
  let a := fun j => r (j+1)
  let v := vdot n p a (fun i => (q i).val) m
  ⟨(weight (r 0)).plus v, fits (r 0) && checkWide a m &&
    (List.range m).all (fun i => (q i).ok) && small n v⟩

theorem rateWide_is {n p : ℕ} (hp : p ≤ 192) (hn : n < 48) (r u : ℕ → B) :
    (rateWide n p r u).Is (HHTrial.rate p r u) n := by
  intro h
  simp only [rateWide,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have e := is_vdot_wide (n:=n) (p:=p) (m:=n-1) (q:=fun i => (voltage n p u i).val)
    (r:=fun j => r (j+1)) (z:=HHTrial.powers p u) hp (by omega) h.1.1.2
    (fun i hi => voltage_is hp (show n ≤ 1024 by omega) u i (h.1.2 i hi)) h.2
  have s := is_prepend (f:=allDots (n-1) p r u) h.1.1.1 e (allDots_zero _ _ _ _)
  intro k hk
  have t := s k hk
  dsimp only at t
  rw [allDots_eq p r u (show k ≤ n-1 by omega)] at t
  exact t

#print axioms rateWide_is
end HHQ.Pack.Vec


namespace HHQ.Pack.Vec4
open HHTrial

def factoredWide (n p : ℕ) (r : Series) (u : ℕ → D) : Vec4 :=
  let d := D.delta u
  let z := fun j => (u j).1.1
  let e := Vec.input n fun j => (d j).1.2
  let b := Vec.input n fun j => (d j).2.1
  let w := Vec.input n fun j => (d j).2.2
  let f := Vec.rateWide n p r z
  let g := Vec.rateWide n p (D.dr r) z
  let h := Vec.rateWide n p (D.dr (D.dr r)) z
  join f (Vec.mul n p g e) (Vec.mul n p g b)
    (Vec.add n (Vec.mul n p g w) (Vec.mul n p (Vec.mul n p h b) e))

theorem factoredWide_is {n p : ℕ} (hp : p ≤ 192) (hn : n < 48)
    (r : Series) (u : ℕ → D) :
    (factoredWide n p r u).Is (D.factored p r u) n := by
  let d := D.delta u
  let z := fun j => (u j).1.1
  have e := Vec.input_is n (fun j => (d j).1.2)
  have b := Vec.input_is n (fun j => (d j).2.1)
  have w := Vec.input_is n (fun j => (d j).2.2)
  have f := Vec.rateWide_is hp hn r z
  have g := Vec.rateWide_is hp hn (D.dr r) z
  have h := Vec.rateWide_is hp hn (D.dr (D.dr r)) z
  have hn0 : n ≤ 1024 := by omega
  exact join_is f (Vec.mul_is hp hn0 g e) (Vec.mul_is hp hn0 g b)
    (Vec.add_is (Vec.mul_is hp hn0 g w) (Vec.mul_is hp hn0 (Vec.mul_is hp hn0 h b) e))

#print axioms factoredWide_is
end HHQ.Pack.Vec4

namespace HHBatch
open HHQ HHMixed
open HHQ.Pack.Vec4

def packedWide (A : Table) (P hn den N : ℕ) (u : D) (rs : Rates) : Bool :=
  let R := fun i => Pack.Vec4.factoredWide N P (rs i) A.u
  let U := Pack.Vec4.nextU N P hn den u A.u A.m A.n A.h
  let M := Pack.Vec4.nextGate N P hn den A.m (R 2) (R 3)
  let V := Pack.Vec4.nextGate N P hn den A.n (R 0) (R 1)
  let H := Pack.Vec4.nextGate N P hn den A.h (R 4) (R 5)
  U.1 && M.1 && V.1 && H.1 &&
    (List.range N).all (fun k => decide (U.2 k = A.u (k+1) ∧ M.2 k = A.m (k+1) ∧
      V.2 k = A.n (k+1) ∧ H.2 k = A.h (k+1)))

variable {A : Table} {P hn den N : ℕ} {u : D} {rs : Rates}

theorem packedWide_sound (hd : 0 < den) (hN : N < 48) (hp : P ≤ 192) (r : A.Rates P N rs)
    (h : packedWide A P hn den N u rs = true) : Proved A P hn den N u := by
  intro J a hs
  apply tracks_of_passes HHMixed.factored_sound hd hs r
  intro k hk
  simp only [packedWide,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨U,M⟩,V⟩,H⟩,e⟩ := h
  have valid := e k hk
  have f (i : Fin 6) := Pack.Vec4.factoredWide_is hp hN (rs i) A.u
  have lim : N ≤ 1024 := by omega
  rw [Pack.Vec4.nextU_eq hp lim U hk,
      Pack.Vec4.nextGate_eq hp lim (f 2) (f 3) M hk,
      Pack.Vec4.nextGate_eq hp lim (f 0) (f 1) V hk,
      Pack.Vec4.nextGate_eq hp lim (f 4) (f 5) H hk] at valid
  exact decide_eq_true valid

theorem packedWide_proved {w : HHRate.Witness}
    (hd : 0 < den) (hN : N < 48) (hp : P ≤ 192)
    (r : w.check P (N+2) (A.u 0).1.1 rs = true)
    (h : packedWide A P hn den N u rs = true) : Proved A P hn den N u :=
  packedWide_sound hd hN hp (HHRate.Witness.rates r) h

#print axioms packedWide_proved
end HHBatch
