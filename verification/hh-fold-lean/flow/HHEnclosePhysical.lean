import HHEncloseSeries

/-!
# Exact Hodgkin–Huxley recurrences for mixed columns

Here all four entries at each degree are physical ODE coefficients.  The
algebraic operations on the right are those of the interval implementation,
prior to rounding and inclusion.
-/
noncomputable section
open scoped ContDiff
open HHVar
open HHShooting (StartData augmented)
open HHRate (volt gate rows rows_smooth alphaN betaN alphaM betaM alphaH betaH denH)
namespace HHAlg

variable (t J a : ℝ) (x : Quad)

private theorem gate_succ (i : Fin 3) (r s : Fin 6)
    (eq : read (gate i) ∘ augmented = fun z => (rows r ∘ read volt) z -
      (rows s ∘ read volt) z * read (gate i) z) (k : ℕ) :
    map4 (gate i) (state t J a x (k+1)) = nextGate t
      (fun k => map4 (gate i) (state t J a x k))
      (scaled r t J a x) (scaled s t J a x) k := by
  have sr := (rows_smooth r).comp (read volt).contDiff
  have ss := (rows_smooth s).comp (read volt).contDiff
  rw [obs_succ,eq,obs_sub t J a x sr (ss.mul (read (gate i)).contDiff),
    obs_mul t J a x ss (read (gate i)).contDiff,obs_coord,obs_rows,obs_rows]
  rfl

private def na (z : StartData) :=
  ((read (gate 0) z * read (gate 0) z) * read (gate 0) z * read (gate 2) z) *
    (read volt z + (-115))

private def pot (z : StartData) :=
  ((read (gate 1) z * read (gate 1) z) * (read (gate 1) z * read (gate 1) z)) *
    (read volt z + 12)

private theorem volt_eq : read volt ∘ augmented = fun z =>
    (1/10) * ((((-1200)*na z + (-360)*pot z + (-3)*read volt z) + 10*cur z) + 31839/1000) := by
  ext z
  simp [na,pot,gate,volt,read,cur,augmented,HHFold.rhs]
  ring

private theorem volt_succ (k : ℕ) :
    map4 volt (state t J a x (k+1)) =
      nextU t ((J,a),(0,0)) (fun k => map4 volt (state t J a x k))
        (fun k => map4 (gate 0) (state t J a x k))
        (fun k => map4 (gate 1) (state t J a x k))
        (fun k => map4 (gate 2) (state t J a x k)) k := by
  have m := (read (gate 0)).contDiff (n:=∞)
  have n := (read (gate 1)).contDiff (n:=∞)
  have h := (read (gate 2)).contDiff (n:=∞)
  have u := (read volt).contDiff (n:=∞)
  have ha : ContDiff ℝ ∞ na := by unfold na; fun_prop
  have hb : ContDiff ℝ ∞ pot := by unfold pot; fun_prop
  have A := (contDiff_const (c:=(-1200:ℝ))).mul ha
  have B := (contDiff_const (c:=(-360:ℝ))).mul hb
  have C := (contDiff_const (c:=(-3:ℝ))).mul u
  have D := (A.add B).add C
  have I := (contDiff_const (c:=(10:ℝ))).mul (cur.contDiff (n:=∞))
  rw [obs_succ,volt_eq,obs_scale t J a x ((D.add I).add contDiff_const),
    obs_add t J a x (D.add I) contDiff_const,obs_const,obs_add t J a x D I,
    obs_scale t J a x cur.contDiff,obs_cur,obs_add t J a x (A.add B) C,
    obs_add t J a x A B,obs_scale t J a x ha,obs_scale t J a x hb,obs_scale t J a x u]
  unfold na pot
  rw [obs_mul t J a x (((m.mul m).mul m).mul h) (u.add contDiff_const),
      obs_mul t J a x ((m.mul m).mul m) h,obs_mul t J a x (m.mul m) m,
      obs_mul t J a x m m,obs_shift t J a x u,
      obs_mul t J a x ((n.mul n).mul (n.mul n)) (u.add contDiff_const),
      obs_mul t J a x (n.mul n) (n.mul n),obs_mul t J a x n n,obs_shift t J a x u]
  rw [smul_smul, show t / ((k:ℝ)+1) * (1/10) = t / (10*((k:ℝ)+1)) by field_simp]
  by_cases hk : k = 0 <;> simp only [obs_coord, nextU, hk, ↓reduceIte, smul_zero, add_zero]

theorem state_succ (k : ℕ) :
    let u := fun i => map4 volt (state t J a x i)
    let m := fun i => map4 (gate 0) (state t J a x i)
    let n := fun i => map4 (gate 1) (state t J a x i)
    let h := fun i => map4 (gate 2) (state t J a x i)
    u (k+1) = nextU t ((J,a),(0,0)) u m n h k ∧
    m (k+1) = nextGate t m (scaled 2 t J a x) (scaled 3 t J a x) k ∧
    n (k+1) = nextGate t n (scaled 0 t J a x) (scaled 1 t J a x) k ∧
    h (k+1) = nextGate t h (scaled 4 t J a x) (scaled 5 t J a x) k := by
  refine ⟨volt_succ t J a x k,gate_succ t J a x 0 2 3 ?_ k,
    gate_succ t J a x 1 0 1 ?_ k,gate_succ t J a x 2 4 5 ?_ k⟩
  all_goals
    ext z
    simp only [show rows 0 = alphaN from rfl,show rows 1 = (fun z => alphaN z + betaN z) from rfl,
      show rows 2 = alphaM from rfl,show rows 3 = (fun z => alphaM z + betaM z) from rfl,
      show rows 4 = alphaH from rfl,show rows 5 = (fun z => alphaH z + betaH z) from rfl,
      show ∀ i z, read (gate i) z = z.2.2 i from fun _ _ => rfl,
      show ∀ z, read volt z = z.2.1 from fun _ => rfl,
      HHFold.rhs,augmented,alphaN,alphaM,alphaH,betaN,betaM,betaH,denH, Function.comp_apply]
    simp [HHFold.vec,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
    ring

#print axioms state_succ
end HHAlg
