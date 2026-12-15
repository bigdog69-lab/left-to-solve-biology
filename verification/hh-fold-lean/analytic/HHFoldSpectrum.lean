import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Local spectral test for a real cubic return polynomial

The strict quadratic Schur test uses only the sum and product of the
remaining two roots, even when they are not real. This is open in
the coefficients. The sign at one detects the side of the real multiplier
close to one, by a single real IVT and exact complex polynomial division.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

/-- A quadratic test allowing either a real or a complex pair. -/
theorem contracting_pair {u v : ℝ} (hu : |u| < 1 + v) (h1 : v < 1)
    {z : ℂ} (h : z ^ 2 - (u : ℂ)*z + (v : ℂ) = 0) : ‖z‖ < 1 := by
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at hR hI
  have h2 : z.re * z.re + z.im * z.im < 1 := by
    by_cases hy : z.im = 0
    · rw [hy] at hR ⊢
      rcases abs_lt.mp hu with ⟨hL,hU⟩
      have ha : -1 < z.re := by
        by_contra! n
        nlinarith [mul_pos (show 0 < u + (1+v) by linarith) (show 0 < -z.re by linarith),
          mul_nonneg (show 0 ≤ -(z.re+1) by linarith) (show 0 ≤ -(z.re+v) by linarith)]
      have hb : z.re < 1 := by
        by_contra! n
        nlinarith [mul_pos (sub_pos.mpr hU) (show 0 < z.re by linarith),
          mul_nonneg (sub_nonneg.mpr n) (show 0 ≤ z.re-v by linarith)]
      nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr ha)]
    · have hrt : z.re + z.re = u := by
        apply mul_right_cancel₀ hy
        linarith
      rw [← hrt] at hR
      nlinarith
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg z]

def rp (T C D z : ℝ) : ℝ := z^3 - T*z^2 + C*z - D
def cp (T C D : ℝ) (z : ℂ) : ℂ := z^3 - (T : ℂ)*z^2 + (C : ℂ)*z - (D : ℂ)
def Stable (T C D : ℝ) : Prop := ∀ z : ℂ, cp T C D z = 0 → ‖z‖ < 1
def Saddle (T C D : ℝ) : Prop :=
  ∃ w : ℝ, 1 < w ∧ cp T C D w = 0 ∧
    ∀ z : ℂ, cp T C D z = 0 → z ≠ (w : ℂ) → ‖z‖ < 1

/-- Exact factorization, with an explicit real linear factor. -/
def Split (T C D w : ℝ) : Prop :=
  0 < w ∧ ∃ u v : ℝ, |u| < 1 + v ∧ v < 1 ∧
    (∀ z : ℂ, cp T C D z = (z - (w : ℂ)) * (z^2 - (u : ℂ)*z + (v : ℂ))) ∧
    rp T C D 1 = (1-w)*(1-u+v)

theorem split_at {T C D w : ℝ} (root : rp T C D w = 0) (hw : 0 < w)
    (hu : |T-w| < 1 + (C - w*(T-w))) (hv' : C - w*(T-w) < 1) :
    Split T C D w := by
  refine ⟨hw,T-w,C-w*(T-w),hu,hv',?_,?_⟩
  · intro z
    have h := congrArg (fun x : ℝ => (x : ℂ)) root
    simp only [rp, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_zero] at h ⊢
    unfold cp
    linear_combination h
  · unfold rp at *
    linear_combination root

theorem Split.classify {T C D w : ℝ} (h : Split T C D w) :
    (0 < rp T C D 1 → Stable T C D) ∧ (rp T C D 1 < 0 → Saddle T C D) := by
  obtain ⟨hw,u,v,hu,hv',fac,val⟩ := h
  have hq : 0 < 1-u+v := by linarith [(abs_lt.mp hu).2]
  have hpair : ∀ z : ℂ, cp T C D z = 0 → z ≠ (w : ℂ) → ‖z‖ < 1 := by
    intro z root ne
    rw [fac] at root
    exact contracting_pair hu hv' ((mul_eq_zero.mp root).resolve_left (sub_ne_zero.mpr ne))
  constructor
  · intro hp z root
    by_cases eq : z = (w : ℂ)
    · have lt : w < 1 := by
        by_contra! n
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr n) hq.le]
      rwa [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    · exact hpair z root eq
  · intro hp
    have gt : 1 < w := by
      by_contra! n
      linarith [mul_nonneg (sub_nonneg.mpr n) hq.le]
    exact ⟨w,gt,by rw [fac, sub_self, zero_mul],hpair⟩

variable {E : Type*} [TopologicalSpace E]

/-- The inequalities for the pair are only checked at the central point.
Continuity and a simple real root there suffice to split at nearby points. -/
theorem local_split {T C D : E → ℝ} {x : E}
    (ht : ContinuousAt T x) (hc : ContinuousAt C x) (hd : ContinuousAt D x)
    (root : rp (T x) (C x) (D x) 1 = 0)
    (pair : |T x - 1| < 1 + D x) (prod' : D x < 1) :
    Split (T x) (C x) (D x) 1 ∧
    ∀ᶠ y in 𝓝 x, ∃ w, Split (T y) (C y) (D y) w := by
  have cd : C x - 1 * (T x - 1) = D x := by unfold rp at root; linarith
  have fold := split_at root zero_lt_one (by rw [cd]; exact pair) (cd.symm ▸ prod')
  refine ⟨fold, ?_⟩
  let U : E × ℝ → ℝ := fun p => T p.1 - p.2
  let V : E × ℝ → ℝ := fun p => C p.1 - p.2 * U p
  let Q : E × ℝ → ℝ := fun p => p.2^2 - (T x-1) * p.2 + D x
  have cu : ContinuousAt U (x,1) := (ht.comp continuousAt_fst).sub continuousAt_snd
  have cv : ContinuousAt V (x,1) :=
    (hc.comp continuousAt_fst).sub (continuousAt_snd.mul cu)
  have cq : ContinuousAt Q (x,1) := by unfold Q; fun_prop
  have hq : 0 < Q (x,1) := by
    change 0 < (1:ℝ)^2 - (T x - 1) * 1 + D x
    linarith [(abs_lt.mp pair).2]
  have v0 : V (x,1) = D x := cd
  have ng : ∀ᶠ p : E × ℝ in 𝓝 (x, 1),
      0 < p.2 ∧ |U p| < 1 + V p ∧ V p < 1 ∧ 0 < Q p :=
    (continuousAt_const.eventually_lt continuousAt_snd zero_lt_one).and
      ((cu.abs.eventually_lt (continuousAt_const.add cv) (by change |T x - 1| < 1 + V (x,1); rw [v0]; exact pair)).and
          ((cv.eventually_lt continuousAt_const (v0.symm ▸ prod')).and
            (continuousAt_const.eventually_lt cq hq)))
  obtain ⟨s,hs,t,hth,box⟩ := mem_nhds_prod_iff.mp ng
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hth
  rw [Real.closedBall_eq_Icc] at sub
  have ll : 1 - r < 1 := by linarith
  have rr : 1 < 1 + r := by linarith
  have lr := (ll.trans rr).le
  have edge (z : ℝ) (hz : z ∈ Icc (1-r) (1+r)) : 0 < Q (x,z) :=
    (box (show (x,z) ∈ s ×ˢ t from ⟨mem_of_mem_nhds hs,sub hz⟩)).2.2.2
  have fac (z : ℝ) : rp (T x) (C x) (D x) z = (z - 1) * Q (x,z) := by
    change z^3 - T x*z^2 + C x*z - D x = (z-1) * (z^2 - (T x-1)*z + D x)
    unfold rp at root
    linear_combination z * root
  have neg : rp (T x) (C x) (D x) (1-r) < 0 := by
    rw [fac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr ll) (edge _ (left_mem_Icc.mpr lr))
  have pos : 0 < rp (T x) (C x) (D x) (1+r) := by
    rw [fac]; exact mul_pos (sub_pos.mpr rr) (edge _ (right_mem_Icc.mpr lr))
  have cont (z : ℝ) : ContinuousAt (fun y => rp (T y) (C y) (D y) z) x :=
    ((continuousAt_const.sub (ht.mul continuousAt_const)).add (hc.mul continuousAt_const)).sub hd
  filter_upwards [hs, (cont _).eventually_lt continuousAt_const neg,
      continuousAt_const.eventually_lt (cont _) pos] with y hy l u
  have cc : Continuous (rp (T y) (C y) (D y)) := by unfold rp; fun_prop
  obtain ⟨w, hw, hroot⟩ := intermediate_value_Icc lr cc.continuousOn
    (show 0 ∈ Icc (rp (T y) (C y) (D y) (1-r)) (rp (T y) (C y) (D y) (1+r))
      from ⟨l.le,u.le⟩)
  obtain ⟨hw₀, hu, hv', _⟩ := box (show (y,w) ∈ s ×ˢ t from ⟨hy,sub hw⟩)
  exact ⟨w, split_at hroot hw₀ hu hv'⟩

end HHFold
