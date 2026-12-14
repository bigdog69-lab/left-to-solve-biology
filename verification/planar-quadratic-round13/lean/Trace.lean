import Network
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# No periodic orbit at nonpositive trace in the two normalized three-channel systems

A direct Lyapunov identity avoids plane index and area integration. The proof works with
the original time parametrization and needs no division by the velocity.
-/
namespace Chemical.Trace
noncomputable section
open QuadraticODE Set

private theorem flat {T : ℝ} (hT : 0 < T) {U D : ℝ → ℝ}
    (per : Function.Periodic U T) (hd : ∀ t, HasDerivAt U (D t) t)
    (hn : ∀ t, 0 ≤ D t) (t : ℝ) : D t = 0 := by
  have mono := monotone_of_hasDerivAt_nonneg hd hn
  apply IsLocalMin.hasDerivAt_eq_zero _ (hd t)
  apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
  intro r _
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-r)/T)
  calc U t
    _ ≤ U (r + n*T) := mono (by linarith [(div_lt_iff₀ hT).mp hn])
    _ = U r := per.nat_mul n r

/-- Energy lemma for a Liénard equation in a positive clock.
For nonzero K use (1+Kw)exp(−Kw−K²G). -/
theorem energy {T K : ℝ} {x w A f g G : ℝ → ℝ}
    (hT : 0 < T) (pw : Function.Periodic w T)
    (dx : ∀ t, HasDerivAt x (A t * w t) t)
    (dw : ∀ t, HasDerivAt w (A t * (-g t - f t * w t)) t)
    (dG : ∀ t, HasDerivAt G (g t * (A t * w t)) t)
    (pG : Function.Periodic G T) (hp : ∀ t, 0 < A t)
    (hsep : ∀ t, 0 ≤ f t - K * g t ∧ (x t ≠ 1 → 0 < f t - K * g t)) :
    ∀ t, w t = 0 := by
  have aux : ∀ t, w t ^ 2 * (f t - K * g t) = 0 := by
    by_cases hK : K = 0
    · subst K
      let U := fun t => -G t - w t ^ 2 / 2
      have hpU : Function.Periodic U T := by
        intro t
        unfold U
        rw [pG t, pw t]
      have hdU : ∀ t, HasDerivAt U (A t * (w t ^ 2 * (f t - 0 * g t))) t := by
        intro t
        convert ((dG t).neg.fun_sub (((dw t).fun_pow 2).div_const 2)) using 1
        ring
      intro t
      exact (mul_eq_zero.mp (flat hT hpU hdU (fun u => mul_nonneg (hp u).le
        (mul_nonneg (sq_nonneg _) (hsep u).1)) t)).resolve_left (hp t).ne'
    · let V := fun t => -K * w t - K ^ 2 * G t
      let U := fun t => (1 + K * w t) * Real.exp (V t)
      have hpU : Function.Periodic U T := by
        intro t
        unfold U V
        rw [pG t, pw t]
      have hdU : ∀ t, HasDerivAt U
          ((A t * K ^ 2 * Real.exp (V t)) * (w t ^ 2 * (f t - K * g t))) t := by
        intro t
        have hV : HasDerivAt V _ t := ((dw t).const_mul (-K)).fun_sub ((dG t).const_mul (K^2))
        convert ((((dw t).const_mul K).const_add 1).fun_mul hV.exp) using 1
        ring
      intro t
      have hpos : ∀ s, 0 < A s * K ^ 2 * Real.exp (V s) :=
        fun s => mul_pos (mul_pos (hp s) (sq_pos_of_ne_zero hK)) (Real.exp_pos _)
      exact (mul_eq_zero.mp (flat hT hpU hdU (fun u => mul_nonneg (hpos u).le
        (mul_nonneg (sq_nonneg _) (hsep u).1)) t)).resolve_left (hpos t).ne'
  have hz : ∀ t, HasDerivAt (fun s => (x s - 1) ^ 3) 0 t := by
    intro t
    convert ((dx t).sub_const 1).fun_pow 3 using 1
    by_cases h : x t = 1
    · simp [h]
    have hw : w t = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (aux t)).resolve_right ((hsep t).2 h).ne')
    simp [hw]
  have hc : ∀ t, x t = x 0 := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    exact sub_left_inj.mp ((show Odd 3 from by decide).pow_injective h)
  intro t
  have hd : HasDerivAt x 0 t := by
    rw [funext hc]
    exact hasDerivAt_const _ _
  exact (mul_eq_zero.mp ((dx t).unique hd)).resolve_left (hp t).ne'


/-- Nonconstant positive periodic orbit, without an isolation requirement. -/
def Orbit (F : Point → Point) : Prop :=
  ∃ Γ, closedOrbit F Γ ∧ ∀ q ∈ Γ, 0 < q.1 ∧ 0 < q.2

private theorem coords {F : Point → Point} (h : Orbit F) :
    ∃ (x y : ℝ → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic x T ∧ Function.Periodic y T ∧
      (∀ t, 0 < x t) ∧ (∀ t, 0 < y t) ∧
      (∀ t, HasDerivAt x (F (x t, y t)).1 t) ∧
      (∀ t, HasDerivAt y (F (x t, y t)).2 t) ∧
      ¬ ((∀ t, x t = x 0) ∧ (∀ t, y t = y 0)) := by
  rcases h with ⟨Γ,⟨z,hz,⟨s,t,hst⟩,⟨T,hT,hper⟩,rfl⟩,hp⟩
  refine ⟨fun u => (z u).1,fun u => (z u).2,T,hT,hper.comp Prod.fst,hper.comp Prod.snd,
    fun u => (hp _ ⟨u,rfl⟩).1,fun u => (hp _ ⟨u,rfl⟩).2,?_,?_,?_⟩
  · intro u
    simpa using (hz u).hasFDerivAt.fst.hasDerivAt
  · intro u
    simpa using (hz u).hasFDerivAt.snd.hasDerivAt
  · rintro ⟨h₁,h₂⟩
    exact hst (Prod.ext ((h₁ s).trans (h₁ t).symm) ((h₂ s).trans (h₂ t).symm))

def affineY (p r b : ℝ) (D E : ℝ → ℝ) (z : Point) : Point :=
  (z.1^2+b - (p*z.1-r)*z.2, D z.1 + E z.1*z.2)

def damp (p r b : ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ :=
  p * (x^2+b) - (2*x + E x) * (p*x-r)

def restore (p r b : ℝ) (D E : ℝ → ℝ) (x : ℝ) : ℝ :=
  D x * (p*x-r) + E x * (x^2+b)

/-- Eliminate y on the strip p*x−r>0. Clearing the square of the strip
denominator leaves polynomial sign checks. Every positive periodic orbit
is in this strip, by the minimum of x along that orbit. -/
theorem exclude {p r b K : ℝ} {D E G : ℝ → ℝ}
    (hp : 0 < p) (hb : 0 ≤ b)
    (primitive : ∀ x, 0 < x → 0 < p*x-r → HasDerivAt G
      (restore p r b D E x / (p*x-r)^2) x)
    (sep : ∀ x, 0 < x → 0 < p*x-r →
      0 ≤ damp p r b E x - K * restore p r b D E x ∧
      (x ≠ 1 → 0 < damp p r b E x - K * restore p r b D E x)) :
    ¬ Orbit (affineY p r b D E) := by
  intro h
  obtain ⟨x,y,T,hT,px,py,hx,hy,dx,dy,hn⟩ := coords h
  simp only [affineY] at dx dy
  let A := fun t => p*x t-r
  have hA : ∀ t, 0 < A t := by
    have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
    obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
    have low : ∀ t, x u ≤ x t := by
      intro t
      obtain ⟨s,hs,he⟩ := px.exists_mem_Ico₀ hT t
      rw [he]
      exact hu (Ico_subset_Icc_self hs)
    have hl : IsLocalMin x u := IsMinOn.isLocalMin (s := univ) (fun t _ => low t) Filter.univ_mem
    have hz := hl.hasDerivAt_eq_zero (dx u)
    have pos : 0 < (p*x u-r)*y u := by linarith [sq_pos_of_pos (hx u)]
    have ha := pos_of_mul_pos_left pos (hy u).le
    intro t
    unfold A
    linarith [mul_le_mul_of_nonneg_left (low t) hp.le]
  let w := fun t => (x t^2+b)/A t - y t
  let f := fun t => damp p r b E (x t) / A t ^ 2
  let g := fun t => restore p r b D E (x t) / A t ^ 2
  have pw : Function.Periodic w T := by
    intro t
    unfold w A
    rw [px t,py t]
  have xrate : ∀ t, HasDerivAt x (A t*w t) t := by
    intro t
    convert dx t using 1
    change A t*((x t^2+b)/A t - y t) = x t ^ 2 + b - A t * y t
    field_simp [(hA t).ne']
  have wrate : ∀ t, HasDerivAt w (A t * (-g t - f t * w t)) t := by
    intro t
    have dA : HasDerivAt A (p * (A t * w t)) t :=
      ((xrate t).const_mul p).sub_const r
    have dB := ((xrate t).fun_pow 2).add_const b
    convert (dB.fun_div dA (hA t).ne').fun_sub (dy t) using 1
    have H : A t ≠ 0 := (hA t).ne'
    simp only [g,f,damp,restore,w,show p*x t-r = A t from rfl]
    field_simp
    ring
  have sep' : ∀ t, 0 ≤ f t - K*g t ∧ (x t ≠ 1 → 0 < f t - K*g t) := by
    intro t
    unfold f g
    rw [← mul_div_assoc, ← sub_div]
    exact ⟨div_nonneg (sep _ (hx t) (hA t)).1 (sq_nonneg _),fun hne =>
      div_pos ((sep _ (hx t) (hA t)).2 hne) (sq_pos_of_pos (hA t))⟩
  have hw := energy hT pw xrate wrate
    (fun t => (primitive _ (hx t) (hA t)).comp t (xrate t)) (px.comp G) hA sep'
  have cx : ∀ t, x t = x 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (dx s).differentiableAt)
      (fun s => by rw [(xrate s).deriv,hw s,mul_zero]) t 0
  refine hn ⟨cx,fun t => ?_⟩
  have cy : ∀ s, y s = (x s^2+b)/A s := fun s => (sub_eq_zero.mp (hw s)).symm
  rw [cy t,cy 0]
  unfold A
  rw [cx t]

/-- System (9), normalized at (1,1). -/
def sys9 (c d e : ℝ) := affineY (1+c) c 0 (fun x => d*x^2) (fun x => e*x-(d+e))

/-- System (10), normalized at (1,1). -/
def sys10 (c d e : ℝ) := affineY (1+c) 0 c (fun x => d*x^2+e-d) (fun x => -e*x)

def det9 (c d e : ℝ) := (1+c)*d+e
def det10 (c d e : ℝ) := (1+c)*d-e
def pot9 (c d e x : ℝ) :=
  let p := 1+c
  let a := p*x-c
  det9 c d e / p^4 * (a^2/2 + (2*c-1)*a + (c^2-2*c)*Real.log a + c^2/a)

def pot10 (c d e x : ℝ) :=
  det10 c d e / (1+c)^2 * (x^2/2 - Real.log x)

theorem pot9_deriv {c d e x : ℝ} (hc : 0 ≤ c) (hA : 0 < (1+c)*x-c) :
    HasDerivAt (pot9 c d e)
      (restore (1+c) c 0 (fun u => d*u^2) (fun u => e*u-(d+e)) x / ((1+c)*x-c)^2) x := by
  have dp : 1+c ≠ 0 := by positivity
  have hr : HasDerivAt (fun u => (1+c)*u-c) (1+c) x := by
    simpa using ((hasDerivAt_id' x).const_mul (1+c)).sub_const c
  have h := (((((hr.fun_pow 2).div_const 2).fun_add (hr.const_mul (2*c-1))).fun_add
      ((hr.log hA.ne').const_mul (c^2-2*c))).fun_add
      ((hasDerivAt_const x (c^2)).fun_div hr hA.ne')).const_mul (det9 c d e/(1+c)^4)
  convert h using 1
  · rfl
  unfold restore det9
  have hU : x*(1+c)-c ≠ 0 := by rw [mul_comm x]; exact hA.ne'
  field_simp [hU]
  ring

theorem pot10_deriv {c d e x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    HasDerivAt (pot10 c d e)
      (restore (1+c) 0 c (fun u => d*u^2+e-d) (fun u => -e*u) x / ((1+c)*x-0)^2) x := by
  have dp : 1+c ≠ 0 := by positivity
  have hr := hasDerivAt_id' x
  have h := (((hr.fun_pow 2).div_const 2).fun_sub
      (hr.log hx.ne')).const_mul (det10 c d e/(1+c)^2)
  convert h using 1
  · rfl
  unfold restore det10
  simp only [sub_zero]
  field_simp
  ring

/-- The multiplier for system (10) is K=−(1+c)c/det. -/
theorem exclude10 {c d e : ℝ} (hc : 0 < c)
    (hdet : 0 < det10 c d e) (ht : 1-c-e ≤ 0) : ¬ Orbit (sys10 c d e) := by
  refine exclude (G := pot10 c d e) (K := -((1+c)*c)/det10 c d e)
    (by positivity) hc.le (fun _ hx _ => pot10_deriv hc.le hx) ?_
  intro x hx _
  have he : damp (1+c) 0 c (fun u => -e*u) x -
      -((1+c)*c)/det10 c d e * restore (1+c) 0 c (fun u => d*u^2+e-d) (fun u => -e*u) x =
      (1+c)*((e+c-1)*x^2+c*(x-1)^2*(x+1)) := by
    unfold damp restore
    field_simp [hdet.ne']
    unfold det10
    ring
  rw [he]
  have hs : 0 ≤ e+c-1 := by linarith
  refine ⟨by positivity,?_⟩
  intro h
  have : 0 < (x-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  positivity

private theorem cert {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a + b*(x-1)^2 ∧ (x ≠ 1 → 0 < a + b*(x-1)^2) :=
  ⟨by positivity,fun h => add_pos_of_nonneg_of_pos ha
    (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))⟩

/-- The denominator-cleared damping in (9), after subtracting K*g. -/
def residue (c d e K x : ℝ) :=
  damp (1+c) c 0 (fun u => e*u-(d+e)) x -
    K * restore (1+c) c 0 (fun u => d*u^2) (fun u => e*u-(d+e)) x

theorem residue_base {c d e x : ℝ} (hdet : 0 < det9 c d e) :
    residue c d e (-(2*c-c*d+(d+e))/det9 c d e) x =
    (c+d-1)*x^2 + ((2*c-c*d+(d+e))*x - c*(d+e))*(x-1)^2 := by
  unfold residue damp restore
  field_simp [hdet.ne']
  unfold det9
  ring

theorem residue_split {c d e x b H : ℝ} (hdet : 0 < det9 c d e) :
    residue c d e (-(2*c-c*b+H)/det9 c d e) x =
    ((c+b-1)*x^2 + ((1+c)*x-c)*((d-b-(d+e)+H)*x+(d+e-H))) +
      (c*(2-b-H)*x+((1+c)*x-c)*H)*(x-1)^2 := by
  unfold residue damp restore
  field_simp [hdet.ne']
  unfold det9
  ring

/-- Explicit separator for case (9). The inequality e≤0 if c>0
is forced by the integral stoichiometry of the two sources Y and X+Y. -/
theorem separator9 {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : 0 < det9 c d e) (hint : 0 < c → e ≤ 0) (ht : 1-c-d ≤ 0) :
    ∃ K, ∀ x, 0 < x → 0 < (1+c)*x-c →
      0 ≤ residue c d e K x ∧ (x ≠ 1 → 0 < residue c d e K x) := by
  have hs : 0 ≤ c+d-1 := by linarith
  rcases hc.eq_or_lt with hc0|hc0
  · subst c
    refine ⟨-(2*0-0*d+(d+e))/det9 0 d e,?_⟩
    intro x hx _
    rw [residue_base hdet]
    apply cert (by positivity)
    simp only [det9, add_zero, one_mul] at hdet
    simpa using mul_pos hdet hx
  by_cases he : e ≤ -1
  · refine ⟨0,?_⟩
    intro x _ hA
    have hpos : 0 < residue c d e 0 x := by
      have ha : 0 < 1+c := by positivity
      apply pos_of_mul_pos_right _ ha.le
      have hid : (1+c)*residue c d e 0 x =
          (-(1+e))*((1+c)*x-c)^2 + det9 c d e*((1+c)*x-c) + c^2 := by
        unfold residue damp det9
        ring
      rw [hid]
      have hu : 0 ≤ -(1+e) := by linarith
      positivity
    exact ⟨hpos.le,fun _ => hpos⟩
  by_cases hh : d+e ≤ 0
  · refine ⟨-(2*c-c*d+(d+e))/det9 c d e,?_⟩
    intro x hx _
    rw [residue_base hdet]
    apply cert (by positivity)
    apply sub_pos.mpr
    apply lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc hh)
    apply mul_pos _ hx
    unfold det9 at hdet
    linarith [mul_pos hc0 (show 0 < 1-d by linarith)]
  let b := max 0 (1-c)
  let H := min (d+e) b
  have hb : 0 ≤ b := le_max_left _ _
  have hb' : 1-c ≤ b := le_max_right _ _
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hbd : b ≤ d := max_le hd (by linarith)
  have hH : 0 ≤ H := le_min (by linarith) hb
  have hHb : H ≤ b := min_le_right _ _
  have hHh : H ≤ d+e := min_le_left _ _
  have hR : 0 ≤ d-b-(d+e)+H := by
    have hl : b+e ≤ H := le_min (by linarith) (by linarith [hint hc0])
    linarith
  refine ⟨-(2*c-c*b+H)/det9 c d e,?_⟩
  intro x hx hA
  rw [residue_split (b := b) (H := H) hdet]
  have h1 : 0 ≤ c+b-1 := by linarith
  have h2 : 0 ≤ d+e-H := by linarith
  have h3 : 0 < 2-b-H := by linarith
  exact cert (by positivity) (by positivity)

theorem exclude9 {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : 0 < det9 c d e) (hint : 0 < c → e ≤ 0) (ht : 1-c-d ≤ 0) :
    ¬ Orbit (sys9 c d e) := by
  obtain ⟨K,hK⟩ := separator9 hc hd hdet hint ht
  exact exclude (G := pot9 c d e) (K := K) (by positivity) le_rfl
    (fun _ _ ha => pot9_deriv hc ha) hK

/-- Remaining degenerate case. The derivative of
e(x−log x) + y−log y is e(x−1)². -/
theorem exclude_degenerate {e : ℝ} (he : 0 < e) : ¬ Orbit (sys9 0 0 e) := by
  intro h
  obtain ⟨x,y,T,hT,px,py,hx,hy,dx,dy,hn⟩ := coords h
  simp only [sys9,affineY,zero_mul,one_mul,add_zero,zero_add,sub_zero] at dx dy
  let U := fun t => e*(x t-Real.log (x t))+(y t-Real.log (y t))
  have pu : Function.Periodic U T := by
    intro t
    unfold U
    rw [px t,py t]
  have rate : ∀ t, HasDerivAt U (e*(x t-1)^2) t := by
    intro t
    convert ((((dx t).fun_sub ((dx t).log (hx t).ne')).const_mul e).fun_add
      ((dy t).fun_sub ((dy t).log (hy t).ne'))) using 1
    field_simp [(hx t).ne',(hy t).ne']
    ring
  have one : ∀ t, x t = 1 := fun t => sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (flat hT pu rate (fun _ => by positivity) t)).resolve_left he.ne'))
  refine hn ⟨fun t => (one t).trans (one 0).symm,?_⟩
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (dy s).differentiableAt)
    (fun s => by rw [(dy s).deriv,one s]; ring) t 0

/-- The integrality step. Here m is the number of X products of Y, n is
the number of Y products of X+Y. If h=d+e is positive, the coefficients
satisfy h*m=ρ*c and e=ρ*(1+c)*(n−1). -/
theorem integer_sign {c d e ρ : ℝ} {m n : ℕ} (hd : 0 ≤ d) (hr : 0 < ρ)
    (hm : 1 ≤ m) (hh : (d+e)*m = ρ*c)
    (he : e = ρ*(1+c)*((n : ℝ)-1)) (hc : 0 < c) :
    e ≤ 0 ∧ (e = 0 ∨ (1+c)*(d+e) ≤ c*d) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < d+e := pos_of_mul_pos_left (by rw [hh]; exact mul_pos hr hc)
    (by positivity : 0 ≤ (m:ℝ))
  have hb : d+e ≤ ρ*c := by
    rw [← hh]
    exact le_mul_of_one_le_right hl.le hm'
  rcases n with (_ | _ | n)
  · norm_num at he
    constructor
    · nlinarith
    · right
      nlinarith [mul_le_mul_of_nonneg_left hb hc.le]
  · norm_num at he
    exact ⟨he.le,Or.inl he⟩
  · have hs : (1:ℝ) ≤ ((n+2:ℕ):ℝ)-1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl' : ρ*(1+c) ≤ e := he.symm ▸ le_mul_of_one_le_right (by positivity) hs
    nlinarith

theorem necessary9 {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hdet : 0 < det9 c d e)
    (hint : 0 < c → e ≤ 0) (h : Orbit (sys9 c d e)) : 0 < d ∧ 0 < 1-c-d := by
  refine ⟨?_,lt_of_not_ge (fun ht => exclude9 hc hd hdet hint ht h)⟩
  rcases hd.eq_or_lt with hd' | hp
  · subst d
    have he : 0 < e := by simpa [det9] using hdet
    have hc' : c = 0 := le_antisymm (le_of_not_gt fun hc'' => (hint hc'').not_gt he) hc
    subst c
    exact (exclude_degenerate he h).elim
  exact hp

theorem necessary10 {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hed : d ≤ e)
    (hdet : 0 < det10 c d e) (h : Orbit (sys10 c d e)) :
    0 < c ∧ 0 < e ∧ 0 < 1-c-e := by
  have hc' : 0 < c := by
    rcases hc.eq_or_lt with h0|hp
    · subst c
      unfold det10 at hdet
      linarith
    exact hp
  have he : 0 < e := by
    rcases (hd.trans hed).eq_or_lt with h0|hp
    · have dz : d = 0 := by linarith
      unfold det10 at hdet
      rw [dz,mul_zero] at hdet
      linarith
    exact hp
  exact ⟨hc',he,lt_of_not_ge (fun ht => exclude10 hc' hdet ht h)⟩

end
end Chemical.Trace
