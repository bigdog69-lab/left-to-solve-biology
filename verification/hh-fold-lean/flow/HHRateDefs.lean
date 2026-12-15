import HHRateCompose

/-!
## Gate rates in the order used by the Taylor computation

The table interleaves each gate's source and total loss rate. The
ordering n, m, h differs from the coordinate ordering m, n, h.
-/
namespace HHRate
open HHFold HHQ
open scoped ContDiff
noncomputable section

def alphaN (u : ℝ) := (1/10) * psi ((10-u)/10)
def alphaM (u : ℝ) := psi ((25-u)/10)
def alphaH (u : ℝ) := (7/100) * Real.exp (-u/20)
def betaN (u : ℝ) := (1/8) * Real.exp (-u/80)
def betaM (u : ℝ) := 4 * Real.exp (-u/18)
def denH (u : ℝ) := Real.exp ((30-u)/10) + 1
def betaH (u : ℝ) := (denH u)⁻¹

def rows (i : Fin 6) (u : ℝ) : ℝ :=
  ![alphaN u, alphaN u + betaN u, alphaM u, alphaM u + betaM u,
    alphaH u, alphaH u + betaH u] i

@[fun_prop] theorem alphaN_smooth : ContDiff ℝ ∞ alphaN := by unfold alphaN; fun_prop
@[fun_prop] theorem alphaM_smooth : ContDiff ℝ ∞ alphaM := by unfold alphaM; fun_prop
@[fun_prop] theorem alphaH_smooth : ContDiff ℝ ∞ alphaH := by unfold alphaH; fun_prop
@[fun_prop] theorem betaN_smooth : ContDiff ℝ ∞ betaN := by unfold betaN; fun_prop
@[fun_prop] theorem betaM_smooth : ContDiff ℝ ∞ betaM := by unfold betaM; fun_prop
@[fun_prop] theorem denH_smooth : ContDiff ℝ ∞ denH := by unfold denH; fun_prop
theorem denH_ne (u : ℝ) : denH u ≠ 0 := (add_pos (Real.exp_pos _) zero_lt_one).ne'
@[fun_prop] theorem betaH_smooth : ContDiff ℝ ∞ betaH := denH_smooth.inv denH_ne
@[fun_prop] theorem rows_smooth (i : Fin 6) : ContDiff ℝ ∞ (rows i) := by
  fin_cases i <;> unfold rows <;> simp <;> fun_prop

def state (t : ℝ) (J : ℝ) (x : Phase) (k : ℕ) : Phase :=
  t^k • HHEnclose.coeff (rhs J) k x
end

/-- The coefficients of 1 + exp((30-u)/10) in (u - u₀) / 16. -/
def denTable (p : ℕ) (Xh : B) (k : ℕ) : B :=
  let q := Xh.scale ((-8)^k) (5^k * k.factorial)
  if k = 0 then q.add (rat p 1 1) else q

def exTable (b : B) (cn cd d : ℤ) (k : ℕ) : B :=
  b.scale (cn*(-16)^k) (cd*d^k*k.factorial)

def tabulate (p : ℕ) (En Em : ℕ → B) (Xh Bn Bm Ah : B) (k : ℕ) : Fin 6 → B :=
  let an := (B.recip p En k).scale ((-8)^k) (10 * 5^k)
  let am := (B.recip p Em k).scale ((-8)^k) (5^k)
  let bh := B.recip p (denTable p Xh) k
  let bn := exTable Bn 1 8 80 k
  let bm := exTable Bm 4 1 18 k
  let ah := exTable Ah 7 100 20 k
  ![an,an.add bn,am,am.add bm,ah,ah.add bh]

end HHRate
