import HHBound
import HHSpectral
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
The 383 scalar equations from fold_newton. The first 47 arcs have fixed
duration. At arc 47 the final map must return to u=20 and include the
arrival-time derivative in its differential. This file identifies the
unknowns and proves the implication from the augmented residual to the
fixed-point and neutral-tangent equations of the composed return map.
-/
noncomputable section
namespace HHShooting
open HHSpectrum
open HHBound (I V)

abbrev Point := Vec × ℝ
abbrev Phase := ℝ × Vec
abbrev Arcs := Nat → ℝ → Phase → Phase

def read (z : V) (i : Nat) : ℝ := if h : i < 383 then z ⟨i,h⟩ else 0

def start (z : V) : Point := (fun j ↦ read z j.val, z 3)
def tangent (z : V) : Vec := fun j ↦ read z (4+j.val)

def state (z : V) : Nat → Phase
  | 0 => (20,(start z).1)
  | i+1 => (read z (7+8*i), fun j ↦ read z (8+8*i+j.val))

def variation (z : V) : Nat → Phase
  | 0 => (0,tangent z)
  | i+1 => (read z (11+8*i), fun j ↦ read z (12+8*i+j.val))

def advance (A : Arcs) (z : V) (k : Nat) : Phase := A k (z 3) (state z k)
def propagate (A : Arcs) (z : V) (k : Nat) : Phase :=
  fderiv ℝ (A k (z 3)) (state z k) (variation z k)

def coord (u : Phase) (i : Nat) : ℝ :=
  if i = 0 then u.1 else if h : i-1 < 3 then u.2 ⟨i-1,h⟩ else 0

private theorem phase_ext {x y : Phase} (h : ∀ j, j < 4 → coord x j = coord y j) :
    x = y := by
  refine Prod.ext (h 0 (by decide)) ?_
  funext j
  have t := h (j.val+1) (by omega)
  simpa only [coord, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, dif_pos j.isLt] using t

def gate (v : Vec) (i : Nat) : ℝ := if h : i < 3 then v ⟨i,h⟩ else 0

def residual (A : Arcs) (z : V) (i : I) : ℝ :=
  if i.val < 376 then
    let k := i.val/8
    let j := i.val%8
    if j < 4 then coord (advance A z k) j - coord (state z (k+1)) j
    else coord (propagate A z k) (j-4) - coord (variation z (k+1)) (j-4)
  else if i.val < 379 then
    gate (advance A z 47).2 (i.val-376) - gate (start z).1 (i.val-376)
  else if i.val < 382 then
    gate (propagate A z 47).2 (i.val-379) - gate (tangent z) (i.val-379)
  else tangent z 2 - 1

variable {A : Arcs} {z : V}

theorem blocks (h : residual A z = 0) (k : Nat) (hk : k < 47) :
    advance A z k = state z (k+1) ∧ propagate A z k = variation z (k+1) := by
  constructor
  · apply phase_ext
    intro j hj
    have eq := congrFun h ⟨8*k+j,by omega⟩
    have h₁ : 8*k+j < 376 := by omega
    have h₂ : (8*k+j)/8 = k := by omega
    have h₃ : (8*k+j)%8 = j := by omega
    simpa only [residual, h₁, if_true,h₂,h₃,hj,Pi.zero_apply,sub_eq_zero] using eq
  · apply phase_ext
    intro j hj
    have eq := congrFun h ⟨8*k+(4+j),by omega⟩
    have h₁ : 8*k+(4+j) < 376 := by omega
    have h₂ : (8*k+(4+j))/8 = k := by omega
    have h₃ : (8*k+(4+j))%8 = 4+j := by omega
    have h₄ : ¬ 4+j < 4 := by omega
    have h₅ : 4+j-4 = j := by omega
    simpa only [residual,h₁,if_true,h₂,h₃,h₄,if_false,h₅,Pi.zero_apply,sub_eq_zero] using eq

theorem lastBlock (h : residual A z = 0) :
    (advance A z 47).2 = (start z).1 ∧ (propagate A z 47).2 = tangent z ∧
      tangent z 2 = 1 := by
  refine ⟨?_,?_,?_⟩
  · funext j
    have eq := congrFun h ⟨376+j.val,by omega⟩
    have h₁ : ¬ 376+j.val < 376 := by omega
    have h₂ : 376+j.val < 379 := by omega
    have h₃ : 376+j.val-376 = j.val := by omega
    simpa only [residual,h₁,if_false,h₂,if_true,h₃,gate,dif_pos j.isLt,Pi.zero_apply,
      sub_eq_zero] using eq
  · funext j
    have eq := congrFun h ⟨379+j.val,by omega⟩
    have h₁ : ¬ 379+j.val < 376 := by omega
    have h₂ : ¬ 379+j.val < 379 := by omega
    have h₃ : 379+j.val < 382 := by omega
    have h₄ : 379+j.val-379 = j.val := by omega
    simpa only [residual,h₁,if_false,h₂,h₃,if_true,h₄,gate,dif_pos j.isLt,Pi.zero_apply,
      sub_eq_zero] using eq
  · exact sub_eq_zero.mp (show tangent z 2 - 1 = 0 from congrFun h 382)

def orbit (A : Arcs) (J : ℝ) : Nat → Vec → Phase
  | 0 => fun y ↦ (20,y)
  | k+1 => A k J ∘ orbit A J k

def returnMap (A : Arcs) (p : Point) : Vec := (orbit A p.2 48 p.1).2

theorem transport (h : residual A z = 0)
    (hA : ∀ k, k < 48 → DifferentiableAt ℝ (A k (z 3)) (state z k))
    (k : Nat) (hk : k ≤ 47) :
    orbit A (z 3) k (start z).1 = state z k ∧
    DifferentiableAt ℝ (orbit A (z 3) k) (start z).1 ∧
    fderiv ℝ (orbit A (z 3) k) (start z).1 (tangent z) = variation z k := by
  induction k with
  | zero =>
    have H := (hasFDerivAt_const (𝕜:=ℝ) (20:ℝ) (start z).1).prodMk
      (hasFDerivAt_id (𝕜:=ℝ) (start z).1)
    refine ⟨rfl,H.differentiableAt,?_⟩
    rw [orbit,show (fun y : Vec ↦ ((20:ℝ),y)) = (fun y ↦ ((20:ℝ),id y)) from rfl,
      H.fderiv]
    rfl
  | succ k ih =>
    obtain ⟨ho,hd,hv⟩ := ih (by omega)
    have hs := (blocks h k hk)
    have hD := hA k (by omega)
    rw [← ho] at hD
    have ht := hD.hasFDerivAt.comp _ hd.hasFDerivAt
    rw [orbit]
    refine ⟨?_,ht.differentiableAt,?_⟩
    · rw [Function.comp_apply,ho]
      exact hs.1
    · rw [ht.fderiv,ContinuousLinearMap.comp_apply,hv,ho]
      exact hs.2

theorem closure (h : residual A z = 0)
    (hA : ∀ k, k < 48 → DifferentiableAt ℝ (A k (z 3)) (state z k))
    (hP : DifferentiableAt ℝ (returnMap A) (start z)) :
    returnMap A (start z) = (start z).1 ∧
    fderiv ℝ (returnMap A) (start z) (tangent z,0) = tangent z ∧ tangent z 2 = 1 := by
  obtain ⟨ho,hd,hv⟩ := transport h hA 47 le_rfl
  obtain ⟨hp,hq,hn⟩ := lastBlock h
  refine ⟨?_,?_,hn⟩
  · change (A 47 (z 3) (orbit A (z 3) 47 (start z).1)).2 = _
    rw [ho]
    exact hp
  · have hD := hA 47 (by decide)
    rw [← ho] at hD
    have ht := (hD.hasFDerivAt.comp _ hd.hasFDerivAt).snd
    have hi := (hasFDerivAt_id (𝕜:=ℝ) (start z).1).prodMk
      (hasFDerivAt_const (𝕜:=ℝ) (z 3) (start z).1)
    have he := hP.hasFDerivAt.comp (f:=fun y : Vec ↦ (id y,z 3)) (start z).1 hi
    have heq := he.unique ht
    have eq := DFunLike.congr_fun heq (tangent z)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,zero_apply,
      hv,ho] at eq
    exact eq.trans hq

end HHShooting
