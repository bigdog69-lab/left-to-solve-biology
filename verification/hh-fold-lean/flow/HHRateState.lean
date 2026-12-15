import HHRateNext

/-!
## The physical Hodgkin–Huxley state coefficient recurrence

Take Lie derivatives of each coordinate of the actual field. The scalar
series operation preserves the elementary operations and sends products
to convolution. One time derivative advances the series by one and multiplies
its coefficients by the degree. These identities give the four recurrences
implemented by the interval arithmetic.
-/
noncomputable section
namespace HHRate
open HHFold
open scoped ContDiff
variable (t J : ℝ) (x : Phase)

def series (f : Phase → ℝ) (k : ℕ) := t^k * jet (rhs J) f k x

variable {f g : Phase → ℝ}

theorem series_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    series t J x (fun z => f z + g z) k = series t J x f k + series t J x g k := by
  simp only [series,jet_add (smooth_at_current J) hf hg,mul_add]

theorem series_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    series t J x (fun z => f z - g z) k = series t J x f k - series t J x g k := by
  simp only [series,jet_sub (smooth_at_current J) hf hg,mul_sub]

theorem series_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ) :
    series t J x (fun z => c * f z) k = c * series t J x f k := by
  simp only [series,jet_scale (smooth_at_current J) hf]
  ring

theorem series_prod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    series t J x (fun z => f z * g z) = prod (series t J x f) (series t J x g) := by
  funext k
  simp only [series, jet_mul (smooth_at_current J) hf hg, Finset.mul_sum, prod]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : t^k = t^j * t^(k-j) := (pow_add t j (k-j)).symm.trans
    (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]) |>.symm
  rw [e]; ring

theorem series_shift (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    series t J x (fun z => f z + c) = shift c (series t J x f) := by
  funext k
  cases k with
  | zero => simp [series,shift]
  | succ k =>
    rw [series_add t J x hf contDiff_const]
    simp [series,shift,jet_constant]

theorem series_coord (L : Phase →L[ℝ] ℝ) :
    series t J x L = fun i => L (state t J x i) := by
  funext k
  simp only [state, series, jet_eq_coeff (smooth_at_current J),map_smul,smul_eq_mul]

theorem coord_succ (L : Phase →L[ℝ] ℝ) (k : ℕ) :
    L (state t J x (k+1)) = series t J x (L ∘ rhs J) k * t / ((k:ℝ)+1) := by
  have e : L ∘ rhs J = jet (rhs J) L 1 := by
    ext y
    simp [jet_eq_coeff (smooth_at_current J)]
  unfold series
  rw [e,jet_shift (smooth_at_current J) L.contDiff,←congrFun (series_coord t J x L) (k+1)]
  unfold series
  rw [pow_succ]
  field_simp

def volt : Phase →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
def gate (i : Fin 3) : Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem gate_succ (i : Fin 3) (r s : Fin 6)
    (eq : gate i ∘ rhs J = fun z => rows r z.1 - rows s z.1 * gate i z) (k : ℕ) :
    (state t J x (k+1)).2 i = nextGate t (fun k => (state t J x k).2 i)
      (scaled r t J x) (scaled s t J x) k := by
  change gate i (state t J x (k+1)) = _
  have sr := (rows_smooth r).comp (contDiff_fst (E:=ℝ) (F:=Gates))
  have ss := (rows_smooth s).comp (contDiff_fst (E:=ℝ) (F:=Gates))
  rw [coord_succ,eq]
  change series t J x (fun z => (rows r ∘ Prod.fst) z -
      (rows s ∘ Prod.fst) z * gate i z) k * t / _ = _
  rw [series_sub t J x sr (ss.mul (gate i).contDiff),
    series_prod t J x ss (gate i).contDiff,series_coord t J x (gate i)]
  rfl

private def na (z : Phase) :=
  ((gate 0 z * gate 0 z) * gate 0 z * gate 2 z) * (volt z + (-115))

private def pot (z : Phase) :=
  ((gate 1 z * gate 1 z) * (gate 1 z * gate 1 z)) * (volt z + 12)

private theorem volt_eq : volt ∘ rhs J = fun z =>
    (1/10) * (((-1200)*na z + (-360)*pot z + (-3)*volt z) + (J*10 + 31839/1000)) := by
  ext z
  change (rhs J z).1 = (1/10) * (((-1200)*na z + (-360)*pot z + (-3)*volt z) + _)
  simp [na,pot,gate,volt,rhs]
  ring

private theorem volt_succ (k : ℕ) :
    (state t J x (k+1)).1 =
      nextU t J (fun k => (state t J x k).1) (fun k => (state t J x k).2 0)
        (fun k => (state t J x k).2 1) (fun k => (state t J x k).2 2) k := by
  change volt (state t J x (k+1)) = _
  have m := (gate 0).contDiff (n:=∞)
  have n := (gate 1).contDiff (n:=∞)
  have h := (gate 2).contDiff (n:=∞)
  have u := volt.contDiff (n:=∞)
  have ha : ContDiff ℝ ∞ na := by unfold na; fun_prop
  have hb : ContDiff ℝ ∞ pot := by unfold pot; fun_prop
  have A := (contDiff_const (c:=(-1200:ℝ))).mul ha
  have B := (contDiff_const (c:=(-360:ℝ))).mul hb
  have C := (contDiff_const (c:=(-3:ℝ))).mul u
  have D := (A.add B).add C
  rw [coord_succ,volt_eq,series_scale t J x (D.add contDiff_const),
    series_shift t J x D]
  unfold shift
  simp only [series_add t J x (A.add B) C,series_add t J x A B,
    series_scale t J x ha,series_scale t J x hb,series_scale t J x u]
  unfold na pot
  rw [series_prod t J x (((m.mul m).mul m).mul h) (u.add contDiff_const),
      series_prod t J x ((m.mul m).mul m) h,series_prod t J x (m.mul m) m,
      series_prod t J x m m,series_shift t J x u,
      series_prod t J x ((n.mul n).mul (n.mul n)) (u.add contDiff_const),
      series_prod t J x (n.mul n) (n.mul n),series_prod t J x n n,series_shift t J x u]
  simp only [series_coord, nextU]
  change (1 / 10) * _ * t / _ = _
  rw [← div_div]
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, show ∀ z, volt z = z.1 from fun _ => rfl, show ∀ i z, gate i z = z.2 i from fun _ _ => rfl] <;> ring

theorem state_succ (k : ℕ) :
    let u := fun i => (state t J x i).1
    let m := fun i => (state t J x i).2 0
    let n := fun i => (state t J x i).2 1
    let h := fun i => (state t J x i).2 2
    u (k+1) = nextU t J u m n h k ∧
    m (k+1) = nextGate t m (scaled 2 t J x) (scaled 3 t J x) k ∧
    n (k+1) = nextGate t n (scaled 0 t J x) (scaled 1 t J x) k ∧
    h (k+1) = nextGate t h (scaled 4 t J x) (scaled 5 t J x) k := by
  refine ⟨volt_succ t J x k,gate_succ t J x 0 2 3 ?_ k,
    gate_succ t J x 1 0 1 ?_ k,gate_succ t J x 2 4 5 ?_ k⟩
  all_goals
    ext z
    simp only [show rows 0 = alphaN from rfl,show rows 1 = (fun z => alphaN z + betaN z) from rfl,
      show rows 2 = alphaM from rfl,show rows 3 = (fun z => alphaM z + betaM z) from rfl,
      show rows 4 = alphaH from rfl,show rows 5 = (fun z => alphaH z + betaH z) from rfl,
      show ∀ i z, gate i z = z.2 i from fun _ _ => rfl, rhs,alphaN,alphaM,alphaH,betaN,betaM,betaH,denH, Function.comp_apply]
    simp [vec,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
    ring

#print axioms HHRate.state_succ
end HHRate
