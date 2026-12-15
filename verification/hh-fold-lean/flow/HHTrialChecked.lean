import HHTrialFast
import HHTrialData
import HHTrialRem

/-! Kernel replay of all 24 initial terms and 25 tube terms in step zero. -/
namespace HHTrial
open HHQ

def current : B := ⟨2130276940977035671664879199446191804461,68719476737⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

theorem initial_table : ((List.range 24).all (passesF 128 467 16384 current
    firstu firstm firstn firsth firstRates)) = true := by decide +kernel

theorem wide_table : ((List.range 25).all (passesF 128 467 16384 current
    wideu widem widen wideh wideRates)) = true := by decide +kernel

theorem initial_check (k : ℕ) (hk : k < 24) :
    passes 128 467 16384 current firstu firstm firstn firsth firstRates k = true := by
  rw [←passes_eq _ _ _ _ _ _ _ _ _ (show k < 40 by omega)]
  exact List.all_eq_true.mp initial_table k (List.mem_range.mpr hk)

theorem wide_check (k : ℕ) (hk : k < 25) :
    passes 128 467 16384 current wideu widem widen wideh wideRates k = true := by
  rw [←passes_eq _ _ _ _ _ _ _ _ _ (show k < 40 by omega)]
  exact List.all_eq_true.mp wide_table k (List.mem_range.mpr hk)

#print axioms initial_check
#print axioms wide_check
end HHTrial
