import HHEventData
import HHBundle

/-!
# Evaluation of a terminal Taylor step at variable time

The coefficients have been scaled by the physical step length. The
last coefficient is the enclosure of the remainder. Each component is
permitted its own intermediate evaluation point.
-/
noncomputable section
namespace HHArrival
open HHQ HHMesh HHJet HHShooting HHEnclose Set

def band (i : ℕ) (b : Box) : Band :=
  match i with
  | 0 => b.u
  | 1 => b.m
  | 2 => b.n
  | _ => b.h

def Bounded (P : ℕ) (b : List Box) (s : ℝ) (y : Phase) : Prop :=
  ∀ i < 4, ∃ w : ℕ → ℝ, (∀ k < b.length, (band i (Box.row b k)).InP P (w k)) ∧
    row i y = ∑ k ∈ Finset.range b.length, s^k * w k

theorem band_row {P i : ℕ} {b : Box} {x : Phase}
    (hi : i < 4) (hx : b.InP P x) : (band i b).InP P (row i x) := by
  interval_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

theorem bounded_of_cert {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P d : ℕ} {W : Box} {b : List Box} {h s : ℝ} {G : E → E} {K : Set E} {x y : E}
    {L : E →L[ℝ] Phase} (bounds : W.CertP P d b h G K x L)
    (len : b.length = d+2) (enc : enclosure G d K x (h*s) y) :
    Bounded P b s (L y) := by
  intro i hi
  obtain ⟨w,hw,he⟩ := enc ((row i).comp L)
  let f (k : ℕ) := row i (L (h^k • coeff G k (if k ≤ d then x else w)))
  refine ⟨f,?_,he.trans ?_⟩
  · intro k hk
    by_cases e : k ≤ d
    · simpa only [f,if_pos e] using band_row hi (bounds.1 k e)
    have : k = d+1 := by omega
    subst k
    simpa only [f,if_neg e] using band_row hi (bounds.2 w hw)
  · rw [len,Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
    · intro k hk
      have : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simp only [f,if_pos this,ContinuousLinearMap.comp_apply,mul_pow,map_smul,smul_eq_mul]
      ring
    · simp [f,mul_pow]
      ring

def horner (P i : ℕ) (s : B) : List Box → B
  | [] => B.zero
  | a :: b =>
    let t := band i a
    ((horner P i s b).mul s P).add (B.lohi t.lo t.hi)

theorem horner_sum {P i : ℕ} {s : B} {v : ℝ} (hv : s.In P v) (b : List Box)
    (w : ℕ → ℝ) (hc : ∀ k < b.length, (band i (Box.row b k)).InP P (w k)) :
    (horner P i s b).In P (∑ k ∈ Finset.range b.length, v^k * w k) := by
  induction b generalizing w with
  | nil => simpa [horner] using (B.In.zero P)
  | cons a b ih =>
    have h0 : (band i a).InP P (w 0) := by simpa [Box.row] using hc 0 (by simp)
    have h1 := ih (fun k => w (k+1)) (fun k hk =>
      by simpa [Box.row] using hc (k+1) (by simpa using hk))
    have h2 := (h1.mul hv).add (show (B.lohi (band i a).lo (band i a).hi).In P (w 0)
      from B.Near.lohi h0.1 h0.2)
    rw [List.length_cons,Finset.sum_range_succ', pow_zero, one_mul]
    rw [Finset.sum_mul] at h2
    refine (show (∑ k ∈ Finset.range b.length, v^(k+1) * w (k+1)) =
      ∑ k ∈ Finset.range b.length, v^k * w (k+1) * v from Finset.sum_congr rfl ?_) ▸ ?_
    · intro k hk
      rw [pow_succ];ring
    · exact h2

theorem horner_eval {P i : ℕ} {s : B} {v : ℝ} (hv : s.In P v)
    {b : List Box} {y : Phase} (hy : Bounded P b v y) (hi : i < 4) :
    (horner P i s b).In P (row i y) := by
  obtain ⟨w,h,e⟩ := hy i hi
  rw [e]
  exact horner_sum hv b w h

#print axioms horner_eval
#print axioms bounded_of_cert
end HHArrival
