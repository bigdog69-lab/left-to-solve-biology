import HHDyadicGrid
import HHDyadicTable
import HHRateReadout

/-! Coefficients on the exact section. There are no interval-valued
voltage hypotheses here, since the crossing has voltage 20. -/
namespace HHTrial
open HHQ HHRate
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem rates20_in {p : ℕ} (h : Ready20 p) (k : ℕ) (i : Fin 6) :
    (rates20 p k i).In p (16^k * HHRate.rate (rows i) k 20) := by
  have hu : ((point20 p).lo:ℝ) ≤ 20*2^p ∧ (20:ℝ)*2^p ≤ (point20 p).hi := by
    simp [point20]
  exact tabulate_in k (fun j _ => h.1.enFast hu j) (fun j _ => h.1.emFast hu j)
    (h.1.xh hu) (h.1.bn hu) (h.1.bm hu) (h.1.ah hu) h.2.1 h.2.2.1 h.2.2.2 i

theorem firstRates_in (i : Fin 6) (j : ℕ) (hj : j < 24) :
    (firstRates i j).In 128 (16^j * HHRate.rate (rows i) j 20) := by
  have h := List.all_eq_true.mp grid_check j (List.mem_range.mpr hj)
  have e := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [← e]
  exact rates20_in (by decide +kernel) j i

def highGrid : Bool :=
  (List.range 2).all fun k => (List.finRange 6).all fun i => decide (rates20 192 k i = highRates i k)

theorem highGrid_check : highGrid = true := by decide +kernel

theorem highRates_in (i : Fin 6) (j : ℕ) (hj : j ≤ 1) :
    (highRates i j).In 192 (16^j * HHRate.rate (rows i) j 20) := by
  have h := List.all_eq_true.mp highGrid_check j (List.mem_range.mpr (by omega))
  have e := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [← e]
  exact rates20_in (by decide +kernel) j i

#print axioms firstRates_in
#print axioms highRates_in
end HHTrial
