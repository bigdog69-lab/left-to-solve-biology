import HHEventRhsField

/-! Evaluation of the physical field and one variation at the section.
Gate rows are tabulated in the order n, m, h. State rows use m, n, h. -/
namespace HHArrival.Eval
open HHQ HHJet HHShooting HHRate

def voltage (p : ℕ) (d : ℤ) (j u m n h : Pair) : Pair :=
  let a := mul p (mul p (mul p (mul p m m) m) h) (add u (ratPair p (-115) 1))
  let b := mul p (mul p (mul p n n) (mul p n n)) (add u (ratPair p 12 1))
  div (add (add (add (add (imul a (-1200)) (imul b (-360))) (imul u (-3))) (imul j 10))
    (ratPair p 31839 1000)) 10 d

def gate (p : ℕ) (d : ℤ) (r : ℕ → Fin 6 → B) (i j : Fin 6) (u m : Pair) :=
  div (sub (ratePair p r i u) (mul p (ratePair p r j u) m)) 1 d

def eval (p : ℕ) (d : ℤ) (r : ℕ → Fin 6 → B) (j : Pair) (v w : Panel) : ℕ → Pair
  | 0 => voltage p d j (v 0,w 0) (v 1,w 1) (v 2,w 2) (v 3,w 3)
  | 1 => gate p d r 2 3 (v 0,w 0) (v 1,w 1)
  | 2 => gate p d r 0 1 (v 0,w 0) (v 2,w 2)
  | _ => gate p d r 4 5 (v 0,w 0) (v 3,w 3)

variable {p : ℕ} {d : ℤ} {r : ℕ → Fin 6 → B} {j : Pair} {v w : Panel} {x y : StartData}
set_option maxHeartbeats 2000000

private theorem eval_at (hd : 0 < d) (hr : ∀ k ≤ 1, ∀ i, (r k i).In p (16^k * rate (rows i) k 20))
    (hj : j.1.In p x.1) (hj' : j.2.In p y.1) (hu : x.2.1 = 20)
    (hx : Includes p v x.2) (hy : Includes p w y.2) (i : ℕ) (hi : i < 4) :
    Valid p x y (eval p d r j v w i) (fun z => row i (augmented z).2) := by
  have u := Valid.point (x:=x) (y:=y) hx hy (i:=0) (by decide)
  have m := Valid.point (x:=x) (y:=y) hx hy (i:=1) (by decide)
  have n := Valid.point (x:=x) (y:=y) hx hy (i:=2) (by decide)
  have h := Valid.point (x:=x) (y:=y) hx hy (i:=3) (by decide)
  have a := (((m.mul m).mul m).mul h).mul
    (u.add (Valid.ratPair p x y (-115) (by decide : (0:ℤ) < 1)))
  have b := ((n.mul n).mul (n.mul n)).mul
    (u.add (Valid.ratPair p x y 12 (by decide : (0:ℤ) < 1)))
  have t := (((a.imul (-1200)).add (b.imul (-360))).add (u.imul (-3))).add
    ((Valid.current (x:=x) (y:=y) (a:=j) hj hj').imul 10)
  have q := (t.add (Valid.ratPair p x y 31839 (by decide : (0:ℤ) < 1000))).div
    (by decide : (0:ℤ) < 10) hd
  have g := Valid.ratePair hr hu u
  interval_cases i
  · convert q using 1 <;> try rfl
    funext z
    change (z.1 - 120 * (z.2.2 0)^3 * z.2.2 2 * (z.2.1-115) - 36 * (z.2.2 1)^4 *
      (z.2.1+12) - 3/10*(z.2.1-10613/1000)) =
      ((((z.2.2 0*z.2.2 0*z.2.2 0*z.2.2 2*(z.2.1 + ((-115:ℤ):ℝ)/↑(1:ℤ)) *
      ↑(-1200:ℤ) + z.2.2 1*z.2.2 1*(z.2.2 1*z.2.2 1)*(z.2.1+↑(12:ℤ)/↑(1:ℤ)) *
      ↑(-360:ℤ)) + z.2.1*↑(-3:ℤ)) + z.1*↑(10:ℤ)) + ↑(31839:ℤ)/↑(1000:ℤ))/↑(10:ℤ)
    push_cast
    ring
  · convert ((g 2).sub ((g 3).mul m)).div (by decide : (0:ℤ) < 1) hd using 1 <;> try rfl
    funext z
    change HHFold.psi ((25-z.2.1)/10) * (1-z.2.2 0) - 4 * Real.exp (-z.2.1/18) * z.2.2 0 =
      (alphaM z.2.1 - (alphaM z.2.1 + betaM z.2.1)*z.2.2 0)/↑(1:ℤ)
    unfold alphaM betaM
    push_cast
    ring
  · convert ((g 0).sub ((g 1).mul n)).div (by decide : (0:ℤ) < 1) hd using 1 <;> try rfl
    funext z
    change HHFold.psi ((10-z.2.1)/10) / 10 * (1-z.2.2 1) - Real.exp (-z.2.1/80) / 8 * z.2.2 1 =
      (alphaN z.2.1 - (alphaN z.2.1 + betaN z.2.1)*z.2.2 1)/↑(1:ℤ)
    unfold alphaN betaN
    push_cast
    ring
  · convert ((g 4).sub ((g 5).mul h)).div (by decide : (0:ℤ) < 1) hd using 1 <;> try rfl
    funext z
    change 7/100*Real.exp (-z.2.1/20)*(1-z.2.2 2) - z.2.2 2 / (Real.exp ((30-z.2.1)/10)+1) =
      (alphaH z.2.1 - (alphaH z.2.1 + betaH z.2.1)*z.2.2 2)/↑(1:ℤ)
    unfold alphaH betaH denH
    push_cast
    simp only [div_eq_mul_inv]
    ring

theorem eval_valid (hd : 0 < d) (hr : ∀ k ≤ 1, ∀ i, (r k i).In p (16^k * rate (rows i) k 20))
    (hj : j.1.In p x.1) (hj' : j.2.In p y.1) (hu : x.2.1 = 20)
    (hx : Includes p v x.2) (hy : Includes p w y.2) :
    Includes p (fun i => (eval p d r j v w i).1) (augmented x).2 ∧
    Includes p (fun i => (eval p d r j v w i).2) (fderiv ℝ augmented x y).2 := by
  have h := eval_at (j:=j) (x:=x) (y:=y) hd hr hj hj' hu hx hy
  refine ⟨fun i hi => (h i hi).2.1,?_⟩
  intro i hi
  have a := HHFlow.first_linear (smooth_augmented.contDiffAt (x:=x))
    ((row i).comp (ContinuousLinearMap.snd ℝ ℝ Phase)) y
  change fderiv ℝ (fun z => row i (augmented z).2) x y = row i (fderiv ℝ augmented x y).2 at a
  rw [← a]
  exact (h i hi).2.2

end HHArrival.Eval
