import HHEncloseTaylor
import HHEncloseMixed
import HHRatePoly

/-! Exact substitution of scaled gate coefficients into four mixed columns. -/
noncomputable section
open scoped ContDiff
open HHRate
namespace HHAlg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {f : E → W} {a : ℝ → ℝ}

theorem lift_sum (p : ℕ → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i)) (N : ℕ) (w : W) :
    lift (fun z => ∑ i ∈ Finset.range N, p i z) w =
    ∑ i ∈ Finset.range N, lift (p i) w := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,lift_const]
    rfl
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [lift_add (by fun_prop) (hp N), ih]

theorem tower_sum (hG : ContDiff ℝ ∞ G) (p : ℕ → E → W) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (h : ℝ) (N k : ℕ) (x : E) :
    tower G h (fun z => ∑ i ∈ Finset.range N, p i z) k x =
    ∑ i ∈ Finset.range N, tower G h (p i) k x := by
  induction N with
  | zero => simp [tower_const]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [tower_add hG (by fun_prop) (hp N), ih]

def term (u : ℝ) (i : ℕ) (z : ℝ) := ((1/16:ℝ) * (z-u))^i

theorem smooth_term (u : ℝ) (i : ℕ) : ContDiff ℝ ∞ (term u i) := by
  unfold term
  fun_prop

theorem tower_delta (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (h : ℝ) (x : E) :
    (fun k => tower G h (lift (fun z => (1/16:ℝ) * (z - (f x).1.1)) ∘ f) k x) =
    delta (fun k => tower G h f k x) := by
  have e : lift (fun z => (1/16:ℝ) * (z - (f x).1.1)) ∘ f =
      (fun y => (1/16:ℝ) • (f y - scalar (f x).1.1)) := by
    funext y
    have hi : ContDiff ℝ ∞ (fun z : ℝ => z) := contDiff_id
    rw [Function.comp_apply, lift_scale (hi.sub contDiff_const),
      lift_sub hi contDiff_const, lift_const]
    have idL : lift (fun z : ℝ => z) (f y) = f y :=
      lift_linear (ContinuousLinearMap.id ℝ ℝ) (f y)
    rw [idL]
  funext k
  rw [e, tower_scale hG (hf.sub contDiff_const), tower_sub hG hf contDiff_const, tower_const]
  simp only [delta,tower_zero]

theorem tower_powers (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (h : ℝ) (i : ℕ) (x : E) :
    (fun k => tower G h (lift (term (f x).1.1 i) ∘ f) k x) =
      powers (delta (fun k => tower G h f k x)) i := by
  induction i with
  | zero =>
    funext k
    rw [show term (f x).1.1 0 = (fun _ => 1) by ext; simp [term]]
    simp only [Function.comp_def, lift_const, tower_const, powers]
  | succ i ih =>
    let u := (f x).1.1
    let d := fun z => (1/16:ℝ) * (z-u)
    have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
    have e : lift (term u (i+1)) ∘ f =
        (fun y => mul ((lift d ∘ f) y) ((lift (term u i) ∘ f) y)) := by
      have s : term u (i+1) = (fun z => d z * term u i z) := by
        ext z
        simp only [term,d,pow_succ']
      funext y
      rw [s, Function.comp_apply, lift_mul hd (smooth_term u i)]
      rfl
    funext k
    rw [e, tower_mul hG ((smooth_lift hd).comp hf)
      ((smooth_lift (smooth_term u i)).comp hf), ih, tower_delta hG hf, powers]

theorem tower_comp (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (h : ℝ) (k : ℕ) (x : E) :
    tower G h (lift a ∘ f) k x =
      evaluate (fun i => 16^i * rate a i (f x).1.1) (fun j => tower G h f j x) k := by
  let u := (f x).1.1
  let r := fun i => 16^i * rate a i u
  let p := fun i z => r i * term u i z
  have hp (i) : ContDiff ℝ ∞ (p i) := contDiff_const.mul (smooth_term _ _)
  have e : lift (poly u a (k+2)) ∘ f =
      (fun y => ∑ i ∈ Finset.range (k+3), (lift (p i) ∘ f) y) := by
    funext y
    exact lift_sum p hp (k+3) (f y)
  rw [tower_lift_congr hG hf ha (smooth_poly u a (k+2)) h k x
    (fun i hi => (rate_poly ha u hi).symm),e,
    tower_sum hG (fun i => lift (p i) ∘ f) (fun i => (smooth_lift (hp i)).comp hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have s : lift (p i) ∘ f = (fun y => r i • (lift (term u i) ∘ f) y) :=
    funext fun y => lift_scale (smooth_term u i) (r i) (f y)
  rw [s, tower_scale hG ((smooth_lift (smooth_term u i)).comp hf)]
  exact congrArg (fun v : ℕ → W => r i • v k) (tower_powers hG hf h i x)

end HHAlg
