import HHEncloseJet
import HHJointRules

/-!
# Four mixed columns of a smooth observation

The four entries are the value, two first variations and the mixed variation.
The multiplication matches the nilpotent calculation with basis 1, e, n, en
and relations e² = n² = 0. The mixed component includes the first derivative
in the transported mixed direction as well as the second derivative in the
two original directions.
-/

noncomputable section
open scoped ContDiff
open HHRate
namespace HHAlg

abbrev Four (E : Type) := (E × E) × (E × E)
abbrev W := Four ℝ

def scalar (c : ℝ) : W := ((c,0),(0,0))

def mul (x y : W) : W :=
  ((x.1.1*y.1.1, x.1.1*y.1.2+x.1.2*y.1.1),
   (x.1.1*y.2.1+x.2.1*y.1.1, x.1.1*y.2.2+x.1.2*y.2.1+x.2.1*y.1.2+x.2.2*y.1.1))

def conv (a b : ℕ → W) (k : ℕ) : W := ∑ i ∈ Finset.range (k+1), mul (a i) (b (k-i))


variable {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup A] [NormedSpace ℝ A]

def lift (f : E → F) (x : Four E) : Four F :=
  let d := fderiv ℝ f x.1.1
  ((f x.1.1, d x.1.2),
   (d x.2.1, d x.2.2 + fderiv ℝ (fderiv ℝ f) x.1.1 x.1.2 x.2.1))

theorem smooth_lift {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) := by
  have cx : ContDiff ℝ ∞ (fun x : Four E => x.1.1) := contDiff_fst.fst
  have df := hf.fderiv_right (m:=∞) (by simp)
  have d := df.comp cx
  have d2 := (df.fderiv_right (m:=∞) (by simp)).comp cx
  exact ((hf.comp cx).prodMk (d.clm_apply contDiff_fst.snd)).prodMk
    ((d.clm_apply contDiff_snd.fst).prodMk ((d.clm_apply contDiff_snd.snd).add
      ((d2.clm_apply contDiff_fst.snd).clm_apply contDiff_snd.fst)))

theorem lift_comp {f : E → F} {g : F → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Four E) :
    lift (g ∘ f) x = lift g (lift f x) := by
  have d := fderiv_comp x.1.1 (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)
  have d2 := HHFlow.mixed_comp (x:=x.1.1) (hf.of_le (show 2 ≤ (∞:WithTop ℕ∞) by decide)).contDiffAt
    (hg.of_le (show 2 ≤ (∞:WithTop ℕ∞) by decide)).contDiffAt x.1.2 x.2.1
  simp only [lift,d2,d,ContinuousLinearMap.comp_apply,Function.comp_apply,map_add,add_assoc]

theorem lift_linear (L : E →L[ℝ] F) (x : Four E) :
    lift L x = ((L x.1.1,L x.1.2),(L x.2.1,L x.2.2)) := by
  simp [lift,show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv]

theorem lift_const (c : ℝ) (x : Four E) : lift (fun _ => c) x = scalar c := by
  simp [lift,scalar,fderiv_fun_const]

variable {f g : E → ℝ}

theorem lift_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Four E) :
    lift (fun z => f z + g z) x = lift f x + lift g x := by
  have d := fun z => fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have d2 := fderiv_fun_add ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1)
    ((hg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1)
  ext <;> simp only [lift,funext d,d2,add_apply,Prod.fst_add,Prod.snd_add]; ring

theorem lift_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Four E) :
    lift (fun z => f z - g z) x = lift f x - lift g x := by
  have d := fun z => fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have d2 := fderiv_fun_sub ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1)
    ((hg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1)
  ext <;> simp only [lift,funext d,d2,sub_apply,Prod.fst_sub,Prod.snd_sub]; ring

theorem lift_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Four E) :
    lift (fun z => f z * g z) x = mul (lift f x) (lift g x) := by
  have d := fun z => fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have d2 := (((hf.differentiable (by simp) x.1.1).hasFDerivAt.fun_smul
    (((hg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1).hasFDerivAt)).fun_add
      ((hg.differentiable (by simp) x.1.1).hasFDerivAt.fun_smul
        (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x.1.1).hasFDerivAt))).fderiv
  ext <;> simp only [lift,mul,funext d,d2,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul] <;> ring

theorem lift_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Four E) :
    lift (fun z => c * f z) x = c • lift f x := by
  rw [lift_mul contDiff_const hf,lift_const]
  ext <;> simp [scalar,mul]

end HHAlg
