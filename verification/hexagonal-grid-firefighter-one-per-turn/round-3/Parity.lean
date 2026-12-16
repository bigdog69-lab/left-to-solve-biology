import Std

/-!
Arithmetic of the first-return argument in adjusted coordinates.
This file classifies the equality cases of the combined projection and
strip estimate. The geometric estimates enter as hypotheses.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/-- Mismatch between two parity bits. -/
def mismatch (x y : Int) : Int := if x = y then 0 else 1

/-- The three possible values of the surplus, the C-site discrepancy,
the adjusted parities of B and C at s, and the adjusted turn parity at s. -/
def ThreeCases (η ρ b c r : Int) : Prop :=
  (η = 1 ∧ ρ = 1 ∧ b = 1 ∧ c = 0 ∧ r = 0) ∨
  (η = 1 ∧ ρ = 2 ∧ b = 1 ∧ c = 0 ∧ r = 1) ∨
  (η = 2 ∧ ρ = 1 ∧ b = 1 ∧ c = 1 ∧ r = 1)

/-- The part of the doubled inequality before adding nonnegative errors.
Here e allows one exceptional split, v is the delay to the first B stall,
and α, β are the parities of the A, B heights at their respective first stalls. -/
def charge (η ρ g v α β r e : Int) : Int :=
  η + ρ + g + 2 * v - 2 + 2 * α - 2 * β - r - 2 * e

private theorem site_min {η ρ b c r : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ) :
    r + 2 ≤ η + ρ := by
  unfold mismatch at hsite
  split at hsite <;> split at hsite <;> omega

/-- In particular the combined charge is nonnegative. Neither the number
of elapsed turns nor the discrepancy has any assumed upper bound. -/
theorem charge_nonneg {η ρ g v α β b c r e : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ)
    (hg : 2 ≤ g) (hv : 1 ≤ v) (hα : 0 ≤ α) (hβ : β ≤ 1) (he : e ≤ 1) :
    0 ≤ charge η ρ g v α β r e := by
  have hm := site_min hη hb hc hr hηp hρp hsite
  unfold charge
  omega

/-- Rk is the accumulated slack at k. The other gaps in the strip,
occupied-width and terminal estimates may each be arbitrary nonnegative
integers. A nonpositive total forces every one of them to vanish. -/
theorem parity_classification
    {η ρ g v α β b c r e pk Rk strip width terminal : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ)
    (hg : 2 ≤ g) (hv : 1 ≤ v) (hα : 0 ≤ α) (hβ : β = (b + v - 1) % 2)
    (he : e ≤ 1) (hpk : e = 1 → pk = 0)
    (hR : 0 ≤ Rk) (hs : 0 ≤ strip) (hw : 0 ≤ width) (ht : 0 ≤ terminal)
    (hbound : charge η ρ g v α β r e + 2 * Rk + strip + width + terminal ≤ 0) :
    charge η ρ g v α β r e = 0 ∧
    Rk = 0 ∧ strip = 0 ∧ width = 0 ∧ terminal = 0 ∧
    g = 2 ∧ v = 1 ∧ α = 0 ∧ β = 1 ∧ e = 1 ∧ pk = 0 ∧
    ρ = c + mismatch b c + mismatch r c ∧ ThreeCases η ρ b c r := by
  have hm := site_min hη hb hc hr hηp hρp hsite
  have hβ' : β ≤ 1 := by omega
  have hzero := charge_nonneg hη hb hc hr hηp hρp hsite hg hv hα hβ' he
  have htight : η + ρ = r + 2 ∧ b = 1 := by
    unfold charge at hbound
    omega
  have hcases : ρ = c + mismatch b c + mismatch r c ∧ ThreeCases η ρ b c r := by
    unfold mismatch ThreeCases at *
    split at hsite <;> split at hsite <;> simp_all <;> omega
  unfold charge at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, hpk (by omega), hcases⟩

#print axioms charge_nonneg
#print axioms parity_classification

end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn
