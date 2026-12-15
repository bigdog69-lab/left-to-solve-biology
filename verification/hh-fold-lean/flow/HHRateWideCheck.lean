import HHRateWideData

namespace HHTrial
open HHQ HHRate
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

theorem left_check : (List.range 27).all leftCheck = true := by decide +kernel
theorem right_check : (List.range 27).all rightCheck = true := by decide +kernel

theorem ready_all : whole.Valid 128 ∧ ready leftPiece ∧ ready rightPiece ∧
    leftPiece.xh 128 = leftxh ∧ rightPiece.xh 128 = rightxh ∧
    whole.bn 128 = rawbn ∧ whole.bm 128 = rawbm ∧ whole.ah 128 = rawah := by
  decide +kernel

end HHTrial
