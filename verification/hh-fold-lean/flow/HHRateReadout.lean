import HHRateDefs

/-!
## Correctness of all six rate coefficient rows

These are the scalar coefficients in the voltage increment divided by
16. All scalar functions in the conclusion are the physical gate rates.
The only sign checks concern the three constant denominator terms.
-/
open scoped ContDiff
open HHQ HHFold
namespace HHRate

private theorem scale_eight {x : ℝ} {p : ℕ} {q : B} (h : q.In p x) (k : ℕ) :
    (q.scale ((-8)^k) (5^k)).In p (16^k * ((-1/10)^k * x)) := by
  have H := h.scale ((-8)^k) (d := 5^k) (by positivity)
  push_cast at H
  rw [← mul_assoc,← mul_pow,show (16:ℝ)*(-1/10) = -8/5 by norm_num,div_pow]
  convert H using 1
  ring

private theorem expGate {p : ℕ} {q : B} {u : ℝ} {d : ℤ}
    (cn cd : ℤ) (hc : 0 < cd) (hd : 0 < d)
    (h : q.In p (Real.exp (-u/d))) (k : ℕ) :
    (exTable q cn cd d k).In p
      (16^k * rate (fun v => (cn:ℝ)/cd * Real.exp (-v/d)) k u) := by
  have hr := h.scale (cn * (-16)^k) (d := cd*d^k*k.factorial) (by positivity)
  push_cast at hr
  have H : (0:ℝ) < cd := by exact_mod_cast hc
  have D : (0:ℝ) < d := by exact_mod_cast hd
  rw [rate_scale (by fun_prop)]
  rw [show (fun v : ℝ => Real.exp (-v/d)) = (fun v : ℝ => Real.exp ((0-v)/d)) by simp,
      rate_gate Real.contDiff_exp, zero_sub, rate_exp]
  unfold exTable
  convert hr using 1
  rw [mul_left_comm, ← mul_assoc ((16:ℝ)^k), ← mul_pow,
    show (16:ℝ)*(-1/d) = -16/d by ring,div_pow]
  field_simp

theorem denTable_in {p : ℕ} {Xh : B} {u : ℝ}
    (xh : Xh.In p (Real.exp ((30-u)/10))) (k : ℕ) :
    (denTable p Xh k).In p (16^k * rate denH k u) := by
  have hs : ContDiff ℝ ∞ (fun v : ℝ => Real.exp ((30-v)/10)) := by fun_prop
  have h := xh.scale ((-8)^k) (d:=5^k*k.factorial) (by positivity)
  have v : (Xh.scale ((-8)^k) (5^k*k.factorial)).In p
      (16^k * rate (fun v : ℝ => Real.exp ((30-v)/10)) k u) := by
    rw [rate_gate Real.contDiff_exp,rate_exp,← mul_assoc,← mul_pow,
      show (16:ℝ)*(-1/10) = -8/5 by norm_num,div_pow]
    push_cast at h
    convert h using 1
    ring
  unfold denH
  rw [rate_add hs contDiff_const,mul_add]
  cases k with
  | zero =>
    have e : (rat p 1 1).In p 1 := by simpa using rat_in p 1 (d:=1) (by decide)
    simpa [denTable] using v.add e
  | succ k =>
    unfold rate at *
    rw [jet_constant,mul_zero,add_zero]
    exact v

def assemble (qn qm qh Bn Bm Ah : B) (k : ℕ) : Fin 6 → B :=
  let an := qn.scale ((-8)^k) (10 * 5^k)
  let am := qm.scale ((-8)^k) (5^k)
  let bn := exTable Bn 1 8 80 k
  let bm := exTable Bm 4 1 18 k
  let ah := exTable Ah 7 100 20 k
  ![an,an.add bn,am,am.add bm,ah,ah.add qh]

theorem assemble_in {p : ℕ} {qn qm qh Bn Bm Ah : B} {u : ℝ}
    (k : ℕ) (qn_in : qn.In p (rate psi k ((10-u)/10)))
    (qm_in : qm.In p (rate psi k ((25-u)/10)))
    (bh : qh.In p (16^k * rate betaH k u))
    (bn : Bn.In p (Real.exp (-u/80))) (bm : Bm.In p (Real.exp (-u/18)))
    (ah : Ah.In p (Real.exp (-u/20))) (i : Fin 6) :
    (assemble qn qm qh Bn Bm Ah k i).In p (16^k * rate (rows i) k u) := by
  have an : (qn.scale ((-8)^k) (10*5^k)).In p
      (16^k * rate alphaN k u) := by
    have h := qn_in.scale ((-8)^k) (d:=10*5^k) (by positivity)
    unfold alphaN
    rw [rate_scale (by fun_prop), rate_gate smooth_psi, mul_left_comm,
      ← mul_assoc ((16:ℝ)^k),← mul_pow,show (16:ℝ)*(-1/10) = -8/5 by norm_num,div_pow]
    push_cast at h
    convert h using 1
    ring
  have am : (qm.scale ((-8)^k) (5^k)).In p
      (16^k * rate alphaM k u) := by
    unfold alphaM
    rw [rate_gate smooth_psi]
    exact scale_eight qm_in k
  have bn' : (exTable Bn 1 8 80 k).In p (16^k * rate betaN k u) := by
    unfold betaN; simpa using expGate (u:=u) (d:=80) 1 8 (by decide) (by decide) (p:=p) (q:=Bn)
      (by simpa using bn) k
  have bm' : (exTable Bm 4 1 18 k).In p (16^k * rate betaM k u) := by
    unfold betaM; simpa using expGate (u:=u) (d:=18) 4 1 (by decide) (by decide) (p:=p) (q:=Bm)
      (by simpa using bm) k
  have ah' : (exTable Ah 7 100 20 k).In p (16^k * rate alphaH k u) := by
    unfold alphaH; simpa using expGate (u:=u) (d:=20) 7 100 (by decide) (by decide) (p:=p) (q:=Ah)
      (by simpa using ah) k
  fin_cases i
  · exact an
  · change _root_.HHQ.B.In _ _ (16^k * rate (fun x => alphaN x + betaN x) k u)
    rw [rate_add alphaN_smooth betaN_smooth,mul_add]
    exact an.add bn'
  · exact am
  · change _root_.HHQ.B.In _ _ (16^k * rate (fun x => alphaM x + betaM x) k u)
    rw [rate_add alphaM_smooth betaM_smooth,mul_add]
    exact am.add bm'
  · exact ah'
  · change _root_.HHQ.B.In _ _ (16^k * rate (fun x => alphaH x + betaH x) k u)
    rw [rate_add alphaH_smooth betaH_smooth,mul_add]
    exact ah'.add bh

theorem tabulate_in {p : ℕ} {En Em : ℕ → B} {Xh Bn Bm Ah : B} {u : ℝ}
    (k : ℕ) (en : ∀ j ≤ k, (En j).In p (ecoef j ((10-u)/10)))
    (em : ∀ j ≤ k, (Em j).In p (ecoef j ((25-u)/10)))
    (xh : Xh.In p (Real.exp ((30-u)/10)))
    (bn : Bn.In p (Real.exp (-u/80))) (bm : Bm.In p (Real.exp (-u/18)))
    (ah : Ah.In p (Real.exp (-u/20))) (hn : 0 < (En 0).lo)
    (hm : 0 < (Em 0).lo) (hh : 0 < (denTable p Xh 0).lo) (i : Fin 6) :
    (tabulate p En Em Xh Bn Bm Ah k i).In p (16^k * rate (rows i) k u) := by
  have bh : (B.recip p (denTable p Xh) k).In p (16^k * rate betaH k u) :=
    rate_inv_scaled_in denH_smooth betaH_smooth
      (fun z => mul_inv_cancel₀ (denH_ne z)) (.inr hh) k u 16 (fun j _ => denTable_in xh j)
  exact assemble_in k (rate_psi_in (.inr hn) k _ en) (rate_psi_in (.inr hm) k _ em) bh bn bm ah i

#print axioms HHRate.tabulate_in
end HHRate
