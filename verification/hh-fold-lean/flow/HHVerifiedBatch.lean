import HHBatch
import HHCenterLong
import HHRateUnpack

/-!
# Independent checks of the scalar rates and nonlinear coefficients

All inputs to the arithmetic are integers. Separate the rate check from
the column check so the shared voltage table needs proving only once.
-/
namespace HHBatch
open HHMixed HHQ HHVar HHBundle HHJoint HHShooting

def sample (xs : List (ℕ → B)) (i : ℕ) : ℕ → B := xs[i]?.getD (fun _ => B.zero)

def DStep (k n : ℕ) := ∀ j < 5, ¬(k = 0 ∧ j = 0) → Panel k n j

def Node (k : ℕ) : Prop :=
  (∀ n < (pairRows k false).length, Center k n) ∧
  (∀ n < (quadRows k 1 (false,false)).length, DStep k n)

theorem center {A : Table} {hn N : ℕ} {rs : Rates} {w : HHRate.Witness}
    (hN : N ≤ 36)
    (r : w.check 192 (N+2) (A.u 0).1.1 rs = true)
    (h : (List.range N).all (Long.passesF A 192 hn 32768 curC rs) = true) :
    Proved A 192 hn 32768 N curC := by
  intro J a hs
  exact Long.tracks_of_fast (by decide : 0 < 32768) hN hs (HHRate.Witness.rates r)
    (fun _ hi => List.all_eq_true.mp h _ (List.mem_range.mpr hi))

theorem close (checks : ∀ k < 48, Node k) : HHFold.Target := by
  apply fold_of_tables
  · intro k hk n hn
    exact (checks k hk).1 n (hn false)
  · intro J hj k hk j hJ skip n hn
    have h : n < (quadRows k 1 (false,false)).length := hn (false,false)
    exact (checks k hk).2 n h j hJ skip _ hj

#print axioms close
end HHBatch
