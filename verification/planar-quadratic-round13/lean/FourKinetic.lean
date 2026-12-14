import FourFamily
import WeakPersistence

namespace Chemical.Four
open FourCycles Set Three
noncomputable section

/-- For a given source, add the numerator and denominator of the ratio
of the two desired positive coefficients to its product complex. -/
def pair (s : Source) (a b : ℚ) (hb : 0 < b) : Reaction :=
  let r := a/b
  ⟨s, ((counts s).1 + r.num.toNat, (counts s).2 + r.den),
    ((b/r.den : ℚ) : ℝ), Rat.cast_pos.mpr (div_pos hb (Nat.cast_pos.mpr r.den_pos))⟩

lemma pair_term (s : Source) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (z : Plane) :
    term (pair s a b hb) z =
      (a*z.1^(counts s).1*z.2^(counts s).2,b*z.1^(counts s).1*z.2^(counts s).2) := by
  let r := a/b
  have hn : (r.num.toNat : ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (div_pos ha hb).le)
  have hd : (r.den : ℚ) ≠ 0 := (Nat.cast_pos.mpr r.den_pos).ne'
  have hp : ((b/r.den : ℚ) : ℝ) * r.num.toNat = a := by
    suffices b/r.den * (r.num.toNat : ℚ) = a by exact_mod_cast this
    rw [hn,div_mul_eq_mul_div,← mul_div_assoc',Rat.num_div_den]
    exact mul_div_cancel₀ a hb.ne'
  have hq : ((b/r.den : ℚ) : ℝ) * r.den = b := by
    exact_mod_cast div_mul_cancel₀ b hd
  apply Prod.ext
  · simp only [term,pair,Nat.cast_add,add_sub_cancel_left]
    linear_combination z.1^(counts s).1*z.2^(counts s).2 * hp
  · simp only [term,pair,Nat.cast_add,add_sub_cancel_left]
    linear_combination z.1^(counts s).1*z.2^(counts s).2 * hq

def ratio (C F T : ℚ) := (13/10+2*C)/(1-T+2*F)

lemma ratio_pos {C F T : ℚ} (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) :
    0 < ratio C F T :=
  div_pos (by linarith) (by linarith [(abs_lt.mp hT).2])

/-- The mixed reaction consumes one of each species. Its two coefficients
become equal after scaling the second physical coordinate. -/
def reactions (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) : List Reaction :=
  let l := ratio C F T
  have hl : 0 < l := ratio_pos hC hF hT
  have hh := (abs_lt.mp hT).2
  [pair .x (13/10-1-T) (l*(1-4/5-T)) (mul_pos hl (by linarith)),
   pair .xx (1+T+C) (l*(4/5+F)) (by positivity),
   ⟨.xy,(0,0),((1-T+2*F : ℚ) : ℝ),Rat.cast_pos.mpr (by linarith)⟩,
   pair .yy (C/l^2) (F/l) (div_pos hF hl)]

theorem rational (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) :
    RationalRates (reactions C F T hC hF hT) := by
  intro r hr
  simp only [reactions,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem reaction_eq (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) (z : Plane) :
    flow (reactions C F T hC hF hT) (z.1,ratio C F T*z.2) =
      ((kinetic C F T).eval z |>.1,ratio C F T*((kinetic C F T).eval z).2) := by
  have hlo := (abs_lt.mp hT).1
  have hhi := (abs_lt.mp hT).2
  have hl := ratio_pos hC hF hT
  have hl' : (ratio C F T : ℝ) ≠ 0 := (Rat.cast_pos.mpr hl).ne'
  have hu : (1-(T:ℝ)+2*F)*(ratio C F T : ℝ) = 13/10+2*C := by
    have hq : (1-T+2*F)*(ratio C F T) = 13/10+2*C := mul_div_cancel₀ _ (by linarith)
    have he := congrArg (fun q : ℚ => (q:ℝ)) hq
    push_cast at he
    exact he
  simp only [reactions,flow]
  rw [pair_term _ _ _ (by linarith),pair_term _ _ _ (by linarith),
    pair_term _ _ _ (by positivity)]
  apply Prod.ext <;> simp [term,counts,kinetic,Field.eval,Poly.eval]
  · field_simp
    linear_combination -10*z.1*z.2*hu
  · field_simp
    ring

theorem compare (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) :
    (positiveCycles (kinetic C F T).eval).encard ≤
    (positiveCycles (flow (reactions C F T hC hF hT))).encard := by
  let M : Perko.Mat := ⟨1,0,0,ratio C F T⟩
  have hl : 0 < (ratio C F T : ℝ) := Rat.cast_pos.mpr (ratio_pos hC hF hT)
  have hm : M.det ≠ 0 := by simpa [M,Perko.Mat.det] using hl.ne'
  let e : Conjugacy (kinetic C F T) (network (reactions C F T hC hF hT)) := {
    map := M.affine hm 0
    scale := 1
    nz := one_ne_zero
    df p := (M.affine_deriv hm 0 p).differentiableAt
    db := M.affine_symm_diff hm 0
    velocity z := by
      rw [(M.affine_deriv hm 0 z).fderiv,network_eval]
      change flow _ (M.apply z + 0) = (1:ℝ) • M.apply ((kinetic C F T).eval z)
      simpa [M,Perko.Mat.apply] using reaction_eq C F T hC hF hT z }
  rw [← network_eval]
  apply countMap e
  intro p hp
  change Pos (M.apply p + 0)
  simpa [Pos,M,Perko.Mat.apply] using And.intro hp.1 (mul_pos hl hp.2)

theorem kinetic_inward (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) :
    inward (kinetic C F T).eval := by
  have ht : (T:ℝ) < 1/10 := by
    have he := Rat.cast_lt (K := ℝ) |>.mpr (abs_lt.mp hT).2
    push_cast at he
    exact he
  have h : 0 < 1-4/5-(T:ℝ) := by linarith
  constructor <;> intro x hx <;>
    simp [kinetic,Field.eval,Poly.eval] <;> positivity

/-- Every cycle of the indicated nest transfers to the physical network
as an isolated positive cycle, with distinct images remaining distinct. -/
theorem realize (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10) :
    ((kinetic C F T).nest (1,1)).encard ≤
      (positiveCycles (flow (reactions C F T hC hF hT))).encard :=
  (encard_mono (weakPersistence (kinetic_inward C F T hC hF hT)
    (a := (1,1)) zero_lt_one zero_lt_one)).trans (compare C F T hC hF hT)

theorem attain (C F T : ℚ) (hC : 0 < C) (hF : 0 < F) (hT : |T| < 1/10)
    (h : 3 ≤ ((kinetic C F T).nest (1,1)).encard) :
    ∃ rs : List Reaction, rs.length = 4 ∧ RationalRates rs ∧
      3 ≤ (positiveCycles (flow rs)).encard :=
  ⟨reactions C F T hC hF hT,rfl,rational C F T hC hF hT,
    h.trans (realize C F T hC hF hT)⟩

#print axioms Chemical.Four.attain

end
end Chemical.Four
