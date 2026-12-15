import HHEncloseSubst
import HHJetFlow
import HHRateState

/-!
# Observations of the physical mixed field

The current J is constant in physical time. Its first column has current
increment a, and the other two columns have zero current increment.
-/
noncomputable section
open scoped ContDiff
open HHVar HHShooting
namespace HHAlg
variable (t J a : ℝ) (x : Quad)

def state (k : ℕ) : Quad := t^k • HHEnclose.coeff (mixedField J a) k x

def map4 (L : Phase →L[ℝ] ℝ) (y : Quad) : W :=
  ((L y.1.1,L y.1.2),(L y.2.1,L y.2.2))

def inject4 (J a : ℝ) (y : Quad) : Four StartData :=
  (((J,y.1.1),(a,y.1.2)),((0,y.2.1),(0,y.2.2)))

theorem smooth_inject4 : ContDiff ℝ ∞ (inject4 J a) := by
  unfold inject4
  fun_prop

def obs (f : StartData → ℝ) (k : ℕ) : W :=
  tower (mixedField J a) t (lift f ∘ inject4 J a) k x

def read (L : Phase →L[ℝ] ℝ) : StartData →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.snd ℝ ℝ Phase)

def cur : StartData →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Phase

variable {f g : StartData → ℝ}

theorem obs_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    obs t J a x (fun z => f z + g z) k = obs t J a x f k + obs t J a x g k := by
  have e : lift (fun z => f z + g z) ∘ inject4 J a =
      (fun y => (lift f ∘ inject4 J a) y + (lift g ∘ inject4 J a) y) :=
    funext fun y => lift_add hf hg _
  rw [obs,e,tower_add (smooth_mixed J a) ((smooth_lift hf).comp (smooth_inject4 _ _))
    ((smooth_lift hg).comp (smooth_inject4 _ _))]
  rfl

theorem obs_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    obs t J a x (fun z => f z - g z) k = obs t J a x f k - obs t J a x g k := by
  have e : lift (fun z => f z - g z) ∘ inject4 J a =
      (fun y => (lift f ∘ inject4 J a) y - (lift g ∘ inject4 J a) y) :=
    funext fun y => lift_sub hf hg _
  rw [obs,e,tower_sub (smooth_mixed J a) ((smooth_lift hf).comp (smooth_inject4 _ _))
    ((smooth_lift hg).comp (smooth_inject4 _ _))]
  rfl

theorem obs_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ) :
    obs t J a x (fun z => c * f z) k = c • obs t J a x f k := by
  have e : lift (fun z => c * f z) ∘ inject4 J a =
      (fun y => c • (lift f ∘ inject4 J a) y) :=
    funext fun y => lift_scale hf c _
  rw [obs,e,tower_scale (smooth_mixed J a) ((smooth_lift hf).comp (smooth_inject4 _ _))]
  rfl

theorem obs_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    obs t J a x (fun z => f z * g z) = conv (obs t J a x f) (obs t J a x g) := by
  have e : lift (fun z => f z * g z) ∘ inject4 J a =
      (fun y => mul ((lift f ∘ inject4 J a) y) ((lift g ∘ inject4 J a) y)) :=
    funext fun y => lift_mul hf hg _
  funext k
  rw [obs,e,tower_mul (smooth_mixed J a) ((smooth_lift hf).comp (smooth_inject4 _ _))
    ((smooth_lift hg).comp (smooth_inject4 _ _))]
  rfl

theorem obs_const (c : ℝ) (k : ℕ) :
    obs t J a x (fun _ => c) k = if k = 0 then scalar c else 0 := by
  have e : lift (fun _ : StartData => c) ∘ inject4 J a = (fun _ => scalar c) :=
    funext fun _ => lift_const c _
  rw [obs,e,tower_const]

theorem obs_cur (k : ℕ) :
    obs t J a x cur k = if k = 0 then ((J,a),(0,0)) else 0 := by
  have e : lift cur ∘ inject4 J a = (fun _ => ((J,a),(0,0))) :=
    funext fun _ => lift_linear cur _
  rw [obs,e,tower_const]

theorem obs_shift (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    obs t J a x (fun z => f z + c) = shift c (obs t J a x f) := by
  funext k
  rw [obs_add t J a x hf contDiff_const,obs_const,shift]
  split <;> simp_all

private def fst₁ : Quad →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Phase Phase).comp
  (ContinuousLinearMap.fst ℝ Pair Pair)
private def fst₂ : Quad →L[ℝ] Phase := (ContinuousLinearMap.snd ℝ Phase Phase).comp
  (ContinuousLinearMap.fst ℝ Pair Pair)
private def snd₁ : Quad →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Phase Phase).comp
  (ContinuousLinearMap.snd ℝ Pair Pair)
private def snd₂ : Quad →L[ℝ] Phase := (ContinuousLinearMap.snd ℝ Phase Phase).comp
  (ContinuousLinearMap.snd ℝ Pair Pair)

private theorem linear_tower (L : Phase →L[ℝ] ℝ) (k : ℕ) :
    tower (mixedField J a) t (map4 L) k x = map4 L (state t J a x k) := by
  have e : map4 L = fun y =>
      (((L.comp fst₁) y,(L.comp fst₂) y),((L.comp snd₁) y,(L.comp snd₂) y)) := rfl
  rw [e,tower,state]
  simp only [HHRate.jet_eq_coeff (smooth_mixed J a)]
  simp only [map_smul]
  rfl

theorem obs_coord (L : Phase →L[ℝ] ℝ) :
    obs t J a x (read L) = fun k => map4 L (state t J a x k) := by
  have e : lift (read L) ∘ inject4 J a = map4 L := funext fun _ => lift_linear _ _
  funext k
  rw [obs,e,linear_tower]

private theorem linear_shift (L : Quad →L[ℝ] ℝ) (k : ℕ) :
    t^(k+1) * HHRate.jet (mixedField J a) L (k+1) x =
      t/((k:ℝ)+1) * (t^k * HHRate.jet (mixedField J a) (L ∘ mixedField J a) k x) := by
  have e : L ∘ mixedField J a = HHRate.jet (mixedField J a) L 1 := by
    ext y
    simp [HHRate.jet_eq_coeff (smooth_mixed J a)]
  rw [e,HHRate.jet_shift (smooth_mixed J a) L.contDiff,pow_succ]
  field_simp

theorem obs_succ (L : Phase →L[ℝ] ℝ) (k : ℕ) :
    map4 L (state t J a x (k+1)) =
      (t/((k:ℝ)+1)) • obs t J a x (read L ∘ augmented) k := by
  have e : lift (read L ∘ augmented) ∘ inject4 J a = map4 L ∘ mixedField J a := by
    funext y
    rw [Function.comp_apply,lift_comp smooth_full (read L).contDiff,lift_linear]
    rfl
  rw [← linear_tower,obs,e]
  ext
  · exact linear_shift t J a x (L.comp fst₁) k
  · exact linear_shift t J a x (L.comp fst₂) k
  · exact linear_shift t J a x (L.comp snd₁) k
  · exact linear_shift t J a x (L.comp snd₂) k

def scaled (i : Fin 6) (t J a : ℝ) (x : Quad) (k : ℕ) : W :=
  evaluate (fun j => 16^j * HHRate.rate (HHRate.rows i) j x.1.1.1)
    (fun j => map4 HHRate.volt (state t J a x j)) k

theorem obs_rows (i : Fin 6) :
    obs t J a x (HHRate.rows i ∘ read HHRate.volt) = scaled i t J a x := by
  let f := lift (read HHRate.volt) ∘ inject4 J a
  have e : lift (HHRate.rows i ∘ read HHRate.volt) ∘ inject4 J a = lift (HHRate.rows i) ∘ f :=
    funext fun y => lift_comp (read HHRate.volt).contDiff (HHRate.rows_smooth i) _
  have hf : ContDiff ℝ ∞ f :=
    (smooth_lift (read HHRate.volt).contDiff).comp (smooth_inject4 J a)
  have e₀ : (f x).1.1 = x.1.1.1 := rfl
  funext k
  rw [obs,e,tower_comp (smooth_mixed J a) hf (HHRate.rows_smooth i),e₀]
  change evaluate _ (obs t J a x (read HHRate.volt)) k = _
  rw [obs_coord]
  rfl

end HHAlg
