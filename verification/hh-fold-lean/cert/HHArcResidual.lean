import HHColumns
/-!
# Differentiating the augmented equations by a single arc at a time

A variation of the shooting point has a current component, independent
state components at each node, and independent tangent components.
The two terms in the derivative of the transported tangent use D²S and DS.
The final step uses the same formulas with S the variable-time event map.
-/
noncomputable section
namespace HHRaw
open HHShooting Set Filter Topology
open HHBound (I V)

def stateDir (d : V) : Nat → Phase
  | 0 => (0, (start d).1)
  | k+1 => state d (k+1)

def dAdvance (A : Arcs) (z d : V) (k : Nat) : Phase :=
  fderiv ℝ (joint A k) (z 3,state z k) (d 3,stateDir d k)

def dPropagate (A : Arcs) (z d : V) (k : Nat) : Phase :=
  fderiv ℝ (fderiv ℝ (joint A k)) (z 3,state z k) (d 3,stateDir d k) (0,variation z k) +
  fderiv ℝ (joint A k) (z 3,state z k) (0,variation d k)

def predictor (A : Arcs) (z d : V) (i : I) : ℝ :=
  if i.val < 376 then
    let k := i.val/8
    let j := i.val%8
    if j < 4 then coord (dAdvance A z d k) j - coord (state d (k+1)) j
    else coord (dPropagate A z d k) (j-4) - coord (variation d (k+1)) (j-4)
  else if i.val < 379 then
    gate (dAdvance A z d 47).2 (i.val-376) - gate (start d).1 (i.val-376)
  else if i.val < 382 then
    gate (dPropagate A z d 47).2 (i.val-379) - gate (tangent d) (i.val-379)
  else tangent d 2

variable {A : Arcs} {z : V} (d : V)

private def curve (z d : V) (t : ℝ) : V := z + t • d

@[simp] private theorem base : curve z d 0 = z := by simp [curve]

private theorem along : HasDerivAt (curve z d) d 0 := by
  let h := (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)
  rw [one_smul] at h
  exact h

private theorem rd (i : Nat) : HasDerivAt (fun t => read (curve z d t) i) (read d i) 0 := by
  unfold HHShooting.read
  split
  · exact hasDerivAt_pi.mp (along d) _
  · exact hasDerivAt_const _ _

private theorem tanD : HasDerivAt (fun t => tangent (curve z d t)) (tangent d) 0 :=
  hasDerivAt_pi.mpr fun _ => rd d _

private theorem startD : HasDerivAt (fun t => (start (curve z d t)).1) (start d).1 0 :=
  hasDerivAt_pi.mpr fun _ => rd d _

private theorem stateD (k : Nat) :
    HasDerivAt (fun t => state (curve z d t) k) (stateDir d k) 0 := by
  cases k
  · exact (hasDerivAt_const (0:ℝ) (20:ℝ)).prodMk (startD d)
  · exact (rd d _).prodMk (hasDerivAt_pi.mpr fun _ => rd d _)

private theorem varD (k : Nat) :
    HasDerivAt (fun t => variation (curve z d t) k) (variation d k) 0 := by
  cases k
  · exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (tanD d)
  · exact (rd d _).prodMk (hasDerivAt_pi.mpr fun _ => rd d _)

private theorem gateD {f : ℝ → HHSpectrum.Vec} {b : HHSpectrum.Vec}
    (h : HasDerivAt f b 0) (i : Nat) :
    HasDerivAt (fun t => gate (f t) i) (gate b i) 0 := by
  unfold gate
  split
  · exact hasDerivAt_pi.mp h _
  · exact hasDerivAt_const _ _

private theorem sndD {f : ℝ → Phase} {b : Phase} (h : HasDerivAt f b 0) :
    HasDerivAt (fun t => (f t).2) b.2 0 := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

private theorem coordD {f : ℝ → Phase} {b : Phase} (h : HasDerivAt f b 0) (i : Nat) :
    HasDerivAt (fun t => coord (f t) i) (coord b i) 0 := by
  by_cases hi : i = 0
  · subst i
    simp only [coord,if_true]
    simpa using h.hasFDerivAt.fst.hasDerivAt
  simp only [coord,if_neg hi]
  exact gateD (sndD h) _

private theorem advD (h : ArcSmooth A z) (k : Nat) (lk : k < 48) :
    HasDerivAt (fun t => advance A (curve z d t) k) (dAdvance A z d k) 0 := by
  let a : ℝ → ℝ × Phase := fun t => (curve z d t 3, state (curve z d t) k)
  have ha : HasDerivAt a (d 3,stateDir d k) 0 :=
    (hasDerivAt_pi.mp (along d) 3).prodMk (stateD d k)
  have hd : ContDiffAt ℝ 2 (joint A k) (a 0) := by simpa only [a,base] using h k lk
  have ht := (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ ha
  simp only [a,base] at ht
  exact ht

private theorem propD (h : ArcSmooth A z) (k : Nat) (lk : k < 48) :
    HasDerivAt (fun t => propagate A (curve z d t) k) (dPropagate A z d k) 0 := by
  let a : ℝ → ℝ × Phase := fun t => (curve z d t 3, state (curve z d t) k)
  have ha : HasDerivAt a (d 3,stateDir d k) 0 :=
    (hasDerivAt_pi.mp (along d) 3).prodMk (stateD d k)
  have hd : ContDiffAt ℝ 2 (joint A k) (a 0) := by simpa only [a,base] using h k lk
  have hb : ContDiffAt ℝ 1 (fderiv ℝ (joint A k)) (a 0) := hd.fderiv_right le_rfl
  have hc := ((hb.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ ha).clm_apply
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (varD (z:=z) d k))
  simp only [a,base,Function.comp_apply] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually (hd.eventually (by decide))] with t hw
  let w := curve z d t
  have ins : HasFDerivAt (fun y : Phase => (w 3,y))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (state w k) :=
    (hasFDerivAt_const (𝕜:=ℝ) (w 3) (state w k)).prodMk (hasFDerivAt_id _)
  have eq := ((hw.differentiableAt (by decide)).hasFDerivAt.comp
    (f := fun y : Phase => (w 3, y)) (state w k) ins).fderiv
  change fderiv ℝ (A k (w 3)) (state w k) (variation w k) = _
  exact DFunLike.congr_fun eq _

theorem jacobian (h : ArcSmooth A z) :
    fderiv ℝ (residual A) z d = predictor A z d := by
  have hr : DifferentiableAt ℝ (residual A) (curve z d 0) := by simpa using d_residual h
  have ht := hr.hasFDerivAt.comp_hasDerivAt _ (along d)
  rw [base] at ht
  apply ht.unique
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Function.comp_apply,HHShooting.residual,predictor]
  split
  · split
    · exact (coordD (advD d h (i.val/8) (by omega)) _).fun_sub (coordD (stateD d (i.val/8+1)) _)
    · exact (coordD (propD d h (i.val/8) (by omega)) _).fun_sub (coordD (varD d _) _)
  · split
    · exact (gateD (sndD (advD d h 47 (by decide))) _).fun_sub (gateD (startD d) _)
    · split
      · exact (gateD (sndD (propD d h 47 (by decide))) _).fun_sub (gateD (tanD d) _)
      · exact (hasDerivAt_pi.mp (tanD d) 2).sub_const 1

#print axioms HHRaw.jacobian
end HHRaw
