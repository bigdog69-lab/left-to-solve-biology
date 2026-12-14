import FourKinetic
import FourBarrier

/-! # Product sizes in the four-reaction witness -/

namespace Chemical.Four

def sizeOfProduct (r : Reaction) : ℕ := r.dst.1 + r.dst.2

private theorem digits_params : 0 < CC ∧ 0 < FF ∧ |TT| < 1/10 := by norm_num [CC,FF,TT,step,abs_lt]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem product_sizes (hC : 0 < CC) (hF : 0 < FF) (hT : |TT| < 1/10) :
    let n := (reactions CC FF TT hC hF hT).map sizeOfProduct
    (10^669 ≤ n.getD 0 0 ∧ n.getD 0 0 < 10^670) ∧
    (10^670 ≤ n.getD 1 0 ∧ n.getD 1 0 < 10^671) ∧
    n.getD 2 0 = 0 ∧
    (10^446 ≤ n.getD 3 0 ∧ n.getD 3 0 < 10^447) := by
  rw [show reactions CC FF TT hC hF hT = reactions CC FF TT digits_params.1 digits_params.2.1 digits_params.2.2 from rfl]
  decide +kernel

#print axioms Chemical.Four.product_sizes
end Chemical.Four
