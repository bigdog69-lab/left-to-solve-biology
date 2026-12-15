import HHEncloseAlg
import HHRateJets

/-!
# Polynomial and power series operations on four mixed columns

Physical time coefficients are normalized by the factorial and scaled
by the time increment. This convention gives the usual Cauchy product.
-/

noncomputable section
open scoped ContDiff
open HHRate
namespace HHAlg
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {f g : E → W}

def tower (G : E → E) (h : ℝ) (f : E → W) (k : ℕ) (x : E) : W :=
  h^k • ((jet G (fun z => (f z).1.1) k x, jet G (fun z => (f z).1.2) k x),
    (jet G (fun z => (f z).2.1) k x, jet G (fun z => (f z).2.2) k x))

@[simp] theorem tower_zero (G : E → E) (h : ℝ) (f : E → W) (x : E) :
    tower G h f 0 x = f x := by simp [tower]

theorem tower_const (G : E → E) (h : ℝ) (c : W) (k : ℕ) (x : E) :
    tower G h (fun _ => c) k x = if k = 0 then c else 0 := by
  cases k with
  | zero => simp
  | succ k => ext <;> simp [tower,jet_constant]

theorem tower_add (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (k : ℕ) (x : E) :
    tower G h (fun z => f z + g z) k x = tower G h f k x + tower G h g k x := by
  ext <;> simp only [tower, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    jet_add hG hf.fst.fst hg.fst.fst, jet_add hG hf.fst.snd hg.fst.snd,
    jet_add hG hf.snd.fst hg.snd.fst, jet_add hG hf.snd.snd hg.snd.snd, mul_add]

theorem tower_sub (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (k : ℕ) (x : E) :
    tower G h (fun z => f z - g z) k x = tower G h f k x - tower G h g k x := by
  ext <;> simp only [tower, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    jet_sub hG hf.fst.fst hg.fst.fst, jet_sub hG hf.fst.snd hg.fst.snd,
    jet_sub hG hf.snd.fst hg.snd.fst, jet_sub hG hf.snd.snd hg.snd.snd, mul_sub]

theorem tower_scale (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (c h : ℝ) (k : ℕ) (x : E) :
    tower G h (fun z => c • f z) k x = c • tower G h f k x := by
  ext <;> simp only [tower, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    jet_scale hG hf.fst.fst, jet_scale hG hf.fst.snd,
    jet_scale hG hf.snd.fst, jet_scale hG hf.snd.snd] <;> ring

theorem scaled_mul {a b : E → ℝ} (hG : ContDiff ℝ ∞ G)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (h : ℝ) (k : ℕ) (x : E) :
    h^k * jet G (fun z => a z * b z) k x =
      ∑ i ∈ Finset.range (k+1), (h^i * jet G a i x) * (h^(k-i) * jet G b (k-i) x) := by
  rw [jet_mul hG ha hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : h^k = h^i * h^(k-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [e]
  ring

theorem tower_mul (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (k : ℕ) (x : E) :
    tower G h (fun z => mul (f z) (g z)) k x =
      conv (fun i => tower G h f i x) (fun i => tower G h g i x) k := by
  have f₀ := hf.fst.fst
  have f₁ := hf.fst.snd
  have f₂ := hf.snd.fst
  have f₃ := hf.snd.snd
  have g₀ := hg.fst.fst
  have g₁ := hg.fst.snd
  have g₂ := hg.snd.fst
  have g₃ := hg.snd.snd
  ext <;> simp only [tower, mul, conv, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Finset.sum_add_distrib, mul_add,
    jet_add hG (f₀.mul g₁) (f₁.mul g₀), jet_add hG (f₀.mul g₂) (f₂.mul g₀),
    jet_add hG (f₀.mul g₃) (f₁.mul g₂), jet_add hG ((f₀.mul g₃).add (f₁.mul g₂)) (f₂.mul g₁),
    jet_add hG (((f₀.mul g₃).add (f₁.mul g₂)).add (f₂.mul g₁)) (f₃.mul g₀),
    scaled_mul hG f₀ g₀, scaled_mul hG f₀ g₁, scaled_mul hG f₁ g₀,
    scaled_mul hG f₀ g₂, scaled_mul hG f₂ g₀, scaled_mul hG f₀ g₃,
    scaled_mul hG f₁ g₂, scaled_mul hG f₂ g₁, scaled_mul hG f₃ g₀]

end HHAlg
