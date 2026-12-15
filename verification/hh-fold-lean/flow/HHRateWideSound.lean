import HHRateWideExtended

/-!
# Gate coefficient enclosures on the first whole-step voltage interval

The n and m source terms and h loss term are bounded on the two
halves of the voltage interval before recombining them. The remaining
three terms use monotonicity on the full interval.
-/
namespace HHTrial
open HHQ HHRate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem transfer {a b : ℕ → Fin 6 → B} {n k : ℕ} {x : ℝ} (i : Fin 6)
    (hk : k < n) (h : ((List.range n).all fun m =>
      (List.finRange 6).all fun l => contained (a m l) (b m l)) = true)
    (ha : (a k i).In 128 x) : (b k i).In 128 x := by
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have hi := List.all_eq_true.mp hk' i (by simp)
  exact ha.contains (of_decide_eq_true hi).1 (of_decide_eq_true hi).2

theorem wideRates27_in (i : Fin 6) (k : ℕ) (hk : k < 27) {u : ℝ}
    (hu : (wideu 0).In 128 u) :
    (wideRates27 i k).In 128 (16^k * HHRate.rate (rows i) k u) := by
  apply transfer (a:=combined) (b:=fun k i => wideRates27 i k) i hk contained27
  obtain ⟨hw,hl,hr,el,er,bn,bm,ah⟩ := ready_all
  have hu' : (whole.lo:ℝ) ≤ u*2^128 ∧ u*2^128 ≤ whole.hi := B.in_iff.mp hu
  have en := hw.bn hu'
  have em := hw.bm hu'
  have ea := hw.ah hu'
  rw [bn] at en
  rw [bm] at em
  rw [ah] at ea
  rcases le_total (u*2^128) (midpoint:ℝ) with hm|hm
  · have hl' : (leftPiece.lo:ℝ) ≤ u*2^128 ∧ u*2^128 ≤ leftPiece.hi := ⟨hu'.1,hm⟩
    obtain ⟨a,b,c⟩ := piece_in (en:=leften) (em:=leftem) (dh:=lefthden)
      (qn:=leftqn) (qm:=leftqm) (qh:=leftqh) k hl.1 hl' hl.2.1 hl.2.2.1 hl.2.2.2 el
      (fun j hj => List.all_eq_true.mp left_check j (List.mem_range.mpr (hj.trans_lt hk)))
    exact assemble_in k (a.hull_left (rightqn k)) (b.hull_left (rightqm k))
      (c.hull_left (rightqh k)) en em ea i
  · have hr' : (rightPiece.lo:ℝ) ≤ u*2^128 ∧ u*2^128 ≤ rightPiece.hi := ⟨hm,hu'.2⟩
    obtain ⟨a,b,c⟩ := piece_in (en:=righten) (em:=rightem) (dh:=righthden)
      (qn:=rightqn) (qm:=rightqm) (qh:=rightqh) k hr.1 hr' hr.2.1 hr.2.2.1 hr.2.2.2 er
      (fun j hj => List.all_eq_true.mp right_check j (List.mem_range.mpr (hj.trans_lt hk)))
    exact assemble_in k (a.hull_right (leftqn k)) (b.hull_right (leftqm k))
      (c.hull_right (leftqh k)) en em ea i

theorem wideRates_in (i : Fin 6) (k : ℕ) (hk : k < 25) {u : ℝ}
    (hu : (wideu 0).In 128 u) :
    (wideRates i k).In 128 (16^k * HHRate.rate (rows i) k u) := by
  exact transfer (a:=fun k i => wideRates27 i k) (b:=fun k i => wideRates i k)
    i hk contained25 (wideRates27_in i k (by omega) hu)

#print axioms wideRates27_in
#print axioms wideRates_in
end HHTrial
