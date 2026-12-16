import Statements.«ross-macdonald-waning-immunity-global-stability»

/-!
# Global asymptotic stability for the Ross–Macdonald SIRS–SI model

This proof targets the definitions in theopavlove's proposed statement (#38).
The equilibrium calculation is from Sy-Zhang's note (#220, Part 1).
The global argument chooses a weight on the recovered population by the
intermediate value theorem. Two elementary square terms, together with
four- and six-factor inequalities, give a strict Lyapunov estimate.
The proof includes disease-induced mortality zero, allows arbitrary positive
initial populations, and proves both stability and attraction.

Contributed by bigdog69-lab with OpenAI Codex.
-/

open Filter Topology Set Metric
noncomputable section
namespace Bio.ross_macdonald_waning_immunity_global_stability

/- Equilibrium algebra from Sy-Zhang's note in PR 220, Part 1,
   reused against the definitions of the proposed statement in PR 38. -/
/-! ## Equilibrium -/

/-- `R0 > 1` in polynomial form. -/
theorem R0_gt_one_iff (P : Params) (hP : P.Legal) :
    1 < R0 P ↔ P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1) <
      P.betah * P.betav * P.Lamh * P.Lamv := by
  obtain ⟨hLh, hLv, hbh, hbv, hmu, hmv, hdl, hr1, hr2⟩ := hP
  have hden : 0 < P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1) := by positivity
  unfold R0
  rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hden, one_mul]

/-- The infected host level at the endemic equilibrium. -/
noncomputable def Istar (P : Params) : ℝ :=
  (P.r2 + P.muh) * (P.betah * P.betav * P.Lamh * P.Lamv -
      P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1)) /
    (P.betah * (P.betav * P.Lamv * ((P.muh + P.delt + P.r1) * (P.r2 + P.muh) - P.r1 * P.r2) +
      P.muh * (P.muh + P.delt + P.r1) * P.muv * (P.r2 + P.muh)))

/-- The endemic equilibrium, in closed form. -/
noncomputable def endemicPoint (P : Params) : State :=
  ![ (P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
        (P.betav * P.betah * P.Lamv),
     Istar P,
     P.r1 * Istar P / (P.r2 + P.muh),
     P.Lamv / (P.betah * Istar P + P.muv),
     P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv)) ]

theorem Istar_den_pos (P : Params) (hP : P.Legal) :
    0 < P.betah * (P.betav * P.Lamv * ((P.muh + P.delt + P.r1) * (P.r2 + P.muh) - P.r1 * P.r2) +
      P.muh * (P.muh + P.delt + P.r1) * P.muv * (P.r2 + P.muh)) := by
  obtain ⟨hLh, hLv, hbh, hbv, hmu, hmv, hdl, hr1, hr2⟩ := hP
  have h1 : (P.muh + P.delt + P.r1) * (P.r2 + P.muh) - P.r1 * P.r2 =
      P.muh * P.r2 + P.muh ^ 2 + P.delt * P.r2 + P.delt * P.muh + P.r1 * P.muh := by ring
  rw [h1]
  positivity

theorem Istar_pos (P : Params) (hP : P.Legal) (hR : 1 < R0 P) : 0 < Istar P := by
  have hden := Istar_den_pos P hP
  have hR' := (R0_gt_one_iff P hP).mp hR
  obtain ⟨hLh, hLv, hbh, hbv, hmu, hmv, hdl, hr1, hr2⟩ := hP
  unfold Istar
  apply div_pos _ hden
  apply mul_pos (by linarith)
  linarith

theorem Istar_spec (P : Params) (hP : P.Legal) :
    Istar P * (P.betah * (P.betav * P.Lamv *
        ((P.muh + P.delt + P.r1) * (P.r2 + P.muh) - P.r1 * P.r2) +
      P.muh * (P.muh + P.delt + P.r1) * P.muv * (P.r2 + P.muh))) =
    (P.r2 + P.muh) * (P.betah * P.betav * P.Lamh * P.Lamv -
      P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1)) := by
  unfold Istar
  exact div_mul_cancel₀ _ (Istar_den_pos P hP).ne'

/-- The closed-form point is an endemic equilibrium. -/
theorem endemicEq_endemicPoint (P : Params) (hP : P.Legal) (hR : 1 < R0 P) :
    EndemicEq P (endemicPoint P) := by
  have hI := Istar_pos P hP hR
  have hspec := Istar_spec P hP
  obtain ⟨hLh, hLv, hbh, hbv, hmu, hmv, hdl, hr1, hr2⟩ := hP
  have hb : 0 < P.r2 + P.muh := by linarith
  have ha : 0 < P.muh + P.delt + P.r1 := by linarith
  have hk : 0 < P.betah * Istar P + P.muv := by positivity
  constructor
  · funext i
    fin_cases i
    · show P.Lamh - P.betav *
          (P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv))) *
          ((P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
            (P.betav * P.betah * P.Lamv)) -
          P.muh * ((P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
            (P.betav * P.betah * P.Lamv)) + P.r2 * (P.r1 * Istar P / (P.r2 + P.muh)) = 0
      field_simp
      linear_combination -hspec
    · show P.betav * (P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv))) *
          ((P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
            (P.betav * P.betah * P.Lamv)) - (P.muh + P.delt + P.r1) * Istar P = 0
      field_simp
      ring
    · show P.r1 * Istar P - (P.r2 + P.muh) * (P.r1 * Istar P / (P.r2 + P.muh)) = 0
      field_simp
      ring
    · show P.Lamv - P.betah * (P.Lamv / (P.betah * Istar P + P.muv)) * Istar P -
          P.muv * (P.Lamv / (P.betah * Istar P + P.muv)) = 0
      field_simp
      ring
    · show P.betah * (P.Lamv / (P.betah * Istar P + P.muv)) * Istar P -
          P.muv * (P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv))) = 0
      field_simp
      ring
  · intro i
    fin_cases i
    · show 0 < (P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
        (P.betav * P.betah * P.Lamv)
      positivity
    · exact hI
    · show 0 < P.r1 * Istar P / (P.r2 + P.muh)
      positivity
    · show 0 < P.Lamv / (P.betah * Istar P + P.muv)
      positivity
    · show 0 < P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv))
      positivity

/-- The five equilibrium equations, unpacked. -/
theorem EndemicEq.eqs {P : Params} {e : State} (he : EndemicEq P e) :
    P.Lamh - P.betav * e 4 * e 0 - P.muh * e 0 + P.r2 * e 2 = 0 ∧
    P.betav * e 4 * e 0 - (P.muh + P.delt + P.r1) * e 1 = 0 ∧
    P.r1 * e 1 - (P.r2 + P.muh) * e 2 = 0 ∧
    P.Lamv - P.betah * e 3 * e 1 - P.muv * e 3 = 0 ∧
    P.betah * e 3 * e 1 - P.muv * e 4 = 0 :=
  ⟨congrFun he.1 0, congrFun he.1 1, congrFun he.1 2, congrFun he.1 3, congrFun he.1 4⟩

/-- Every endemic equilibrium is the closed-form point. -/
theorem EndemicEq.eq_endemicPoint {P : Params} (hP : P.Legal) {e : State}
    (he : EndemicEq P e) : e = endemicPoint P := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := he.eqs
  have hspec := Istar_spec P hP
  have hden := Istar_den_pos P hP
  have e0 := he.2 0
  have e1 := he.2 1
  have e2 := he.2 2
  have e3 := he.2 3
  have e4 := he.2 4
  obtain ⟨hLh, hLv, hbh, hbv, hmu, hmv, hdl, hr1, hr2⟩ := hP
  have hb : 0 < P.r2 + P.muh := by linarith
  have ha : 0 < P.muh + P.delt + P.r1 := by linarith
  -- cancel `e 1` to get the susceptible level from the vector equations
  have hS : P.betav * P.betah * e 3 * e 0 = (P.muh + P.delt + P.r1) * P.muv := by
    have h : e 1 * (P.betav * P.betah * e 3 * e 0) =
        e 1 * ((P.muh + P.delt + P.r1) * P.muv) := by
      linear_combination P.muv * h1 + P.betav * e 0 * h4
    exact mul_left_cancel₀ e1.ne' h
  have hS' : P.betav * P.betah * P.Lamv * e 0 =
      (P.muh + P.delt + P.r1) * P.muv * (P.betah * e 1 + P.muv) := by
    linear_combination (P.betah * e 1 + P.muv) * hS + P.betav * P.betah * e 0 * h3
  -- the linear equation for `e 1`
  have hI : e 1 = Istar P := by
    have h : e 1 * (P.betah * (P.betav * P.Lamv *
        ((P.muh + P.delt + P.r1) * (P.r2 + P.muh) - P.r1 * P.r2) +
        P.muh * (P.muh + P.delt + P.r1) * P.muv * (P.r2 + P.muh))) =
        (P.r2 + P.muh) * (P.betah * P.betav * P.Lamh * P.Lamv -
          P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1)) := by
      linear_combination -((P.r2 + P.muh) * P.betah * P.betav * P.Lamv) * h0 -
        (P.r2 + P.muh) * P.betah * P.betav * P.Lamv * h1 -
        P.r2 * P.betah * P.betav * P.Lamv * h2 - P.muh * (P.r2 + P.muh) * hS'
    have h' := h.trans hspec.symm
    exact mul_right_cancel₀ hden.ne' h'
  have hk : 0 < P.betah * Istar P + P.muv := by
    have := hI ▸ e1
    positivity
  funext i
  fin_cases i
  · show e 0 = (P.muh + P.delt + P.r1) * P.muv * (P.betah * Istar P + P.muv) /
        (P.betav * P.betah * P.Lamv)
    rw [eq_div_iff (by positivity)]
    rw [← hI]
    linear_combination hS'
  · exact hI
  · show e 2 = P.r1 * Istar P / (P.r2 + P.muh)
    rw [eq_div_iff hb.ne', ← hI]
    linear_combination -h2
  · show e 3 = P.Lamv / (P.betah * Istar P + P.muv)
    rw [eq_div_iff hk.ne', ← hI]
    linear_combination -h3
  · show e 4 = P.betah * P.Lamv * Istar P / (P.muv * (P.betah * Istar P + P.muv))
    rw [eq_div_iff (by positivity), ← hI]
    linear_combination -(P.betah * e 1 + P.muv) * h4 - P.betah * e 1 * h3

/-- **First half of the statement.** For legal parameters with `R0 > 1` there is exactly one
endemic equilibrium. -/
theorem endemicEq_existsUnique (P : Params) (hP : P.Legal) (hR : 1 < R0 P) :
    ∃! e : State, EndemicEq P e :=
  ⟨endemicPoint P, endemicEq_endemicPoint P hP hR, fun _ he => he.eq_endemicPoint hP⟩

/-! ## Normalized variables and the Lyapunov function -/

def phi (t : ℝ) := t - 1 - Real.log t

def corr (μ b D J P B v r : ℝ) :=
  (if D = 0 then (phi v + (2 + 1/P)*|v-1|)/μ else phi v / D) + J/B*phi r/b

def sq (B X t : ℝ) := (Real.sqrt X - 1)^2/B + (B-X)*(Real.sqrt X-t)^2/(B*t*X)

structure Rates where
  m : ℝ
  n : ℝ
  a : ℝ
  b : ℝ
  J : ℝ
  P : ℝ
  D : ℝ
  g : ℝ
  h : ℝ
  hm : 0 < m
  hn : 0 < n
  ha : 0 < a
  hb : 0 < b
  hJ : 0 < J
  hP : 0 < P
  hD : 0 ≤ D
  hg : 0 < g
  hh : 0 < h
  hlt : g < a * J

def wt (c : Rates) (q : State) := (q 0 + c.J*q 1 + c.P*q 2)/(1+c.J+c.P)

def val (c : Rates) (q : State) :=
  phi (q 0) + c.J * phi (q 1) + (c.a*c.J/c.h) * phi (q 3) +
    (c.a*c.J/c.n) * phi (q 4) +
    c.g * corr c.m c.b c.D c.J c.P (1+c.J+c.P) (wt c q) (q 2)

def diss (c : Rates) (q : State) :=
  c.m * (q 0-1)^2 / q 0 + (c.a*c.J/c.h)*c.n*(q 3-1)^2 / q 3 +
    (c.a*c.J-c.g) * (1/q 0 + q 0*q 4/q 1 + 1/q 3 + q 3*q 1/q 4 - 4) +
    c.g * sq (1+c.J+c.P) (q 0/wt c q) (q 2/wt c q)

structure Normal (c : Rates) (q : ℝ → State) : Prop where
  pos : ∀ t ∈ Ici (0:ℝ), InInterior (q t)
  cont : ContinuousOn q (Ici 0)
  ds : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => q z 0)
    (c.m*(1-q t 0) + c.a*c.J*(1-q t 0*q t 4) + c.g*(q t 2-1)) t
  di : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => q z 1) (c.a*(q t 0*q t 4-q t 1)) t
  dr : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => q z 2) (c.b*(q t 1-q t 2)) t
  du : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => q z 3)
    (c.n*(1-q t 3) + c.h*(1-q t 3*q t 1)) t
  dy : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => q z 4) (c.n*(q t 3*q t 1-q t 4)) t
  dv : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => wt c (q z))
    ((c.m+c.D)*(1-wt c (q t)) + c.D*(q t 0-q t 2)/(1+c.J+c.P)) t

def scaled (e x : State) : State := fun i => x i / e i

/-! ## The choice of weight and reduction to the normalized equations -/

/-- Split disease-induced mortality in a way that permits a common coefficient on
the infected and recovered coordinates of the weighted population equation. -/
private theorem split_mortality {m d R W J : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) (hR : 0 < R) (hW : 0 < W) (hJ : 0 < J) :
    ∃ p D : ℝ, 0 < p ∧ 0 ≤ D ∧ (W+m)*p = J*(d+R-D) ∧
      (W-D)*p = W*(R*J/(W+m)) + D := by
  let F (y : ℝ) := (d-y)*((W+m)+(R+y)*J) - y*W*J
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : 0 ∈ Icc (F d) (F 0) := by
    constructor
    · simp only [F, sub_self, zero_mul, zero_sub, neg_nonpos]
      positivity
    · simp only [F, sub_zero, add_zero, zero_mul]
      positivity
  obtain ⟨η, hη, heq⟩ := intermediate_value_Icc' hd hc.continuousOn h0
  have hn : 0 ≤ η := hη.1
  have hb : 0 < W+m := by positivity
  refine ⟨(R+η)*J/(W+m),d-η,by positivity,sub_nonneg.mpr hη.2,?_,?_⟩
  · rw [mul_div_cancel₀ _ hb.ne']; ring
  · dsimp [F] at heq
    field_simp
    linear_combination -heq

private theorem weighted_rate {c : Rates} (q : State)
    (hu : c.b*c.P = c.J*(c.a-c.m-c.D))
    (hr : (c.b-c.m-c.D)*c.P = c.g+c.D) :
    (c.m*(1-q 0) + c.a*c.J*(1-q 0*q 4) + c.g*(q 2-1) +
      c.J*(c.a*(q 0*q 4-q 1)) + c.P*(c.b*(q 1-q 2))) / (1+c.J+c.P) =
    (c.m+c.D)*(1-wt c q) + c.D*(q 0-q 2)/(1+c.J+c.P) := by
  have hB : 0 < 1+c.J+c.P := add_pos (add_pos one_pos c.hJ) c.hP
  unfold wt
  field_simp
  linear_combination (q 1-1)*hu + (1-q 2)*hr

private theorem rates_exist {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) :
    ∃ c : Rates, c.m = P.muh ∧ c.n = P.muv ∧ c.a = P.muh + P.delt + P.r1 ∧
      c.b = P.r2 + P.muh ∧ c.J = e 1 / e 0 ∧ c.g = P.r2 * e 2 / e 0 ∧
      c.h = P.betah * e 1 ∧ c.b*c.P = c.J*(c.a-c.m-c.D) ∧
      (c.b-c.m-c.D)*c.P = c.g+c.D := by
  obtain ⟨_, _, hβ, _, hm, hn, hd, hR, hW⟩ := hp
  have e0 := he.2 0
  have e1 := he.2 1
  have e2 := he.2 2
  have hr : P.r1 * e 1 - (P.r2 + P.muh) * e 2 = 0 := congrFun he.1 2
  have hj := div_pos e1 e0
  obtain ⟨p,D,hp',hD,hu,hw⟩ := split_mortality hm hd hR hW hj
  have hb := add_pos hW hm
  have hlt : P.r2 * e 2 / e 0 < (P.muh + P.delt + P.r1) * (e 1/e 0) := by
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_right _ e0
    have h1 := mul_pos hm e2
    have h2 := mul_pos (add_pos_of_pos_of_nonneg hm hd) e1
    linarith only [hr,h1,h2]
  refine ⟨⟨P.muh,P.muv,P.muh+P.delt+P.r1,P.r2+P.muh,e 1/e 0,p,D,
     P.r2 * e 2/e 0,P.betah*e 1,hm,hn,by positivity,hb,hj,hp',hD,by positivity,
     mul_pos hβ e1,hlt⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · dsimp
    rw [hu]
    ring
  · dsimp
    rw [add_sub_cancel_right, hw]
    have haux : P.r1 * (e 1/e 0) / (P.r2+P.muh) = e 2/e 0 := by
      field_simp
      linear_combination hr
    rw [haux, mul_div_assoc]

theorem mk_normal {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) :
    ∃ c : Rates, ∀ x : ℝ → State, ForwardSolution P x → Normal c (fun t => scaled e (x t)) := by
  obtain ⟨c,hm,hn,ha,hb,hJ,hg,hh,hu,hp'⟩ := rates_exist hp he
  refine ⟨c,?_⟩
  intro x hx
  let q : ℝ → State := fun t => scaled e (x t)
  have h0 := he.2 0
  have h1 := he.2 1
  have h2 := he.2 2
  have h3 := he.2 3
  have h4 := he.2 4
  have he0 : P.Lamh - P.betav * e 4 * e 0 - P.muh * e 0 + P.r2 * e 2 = 0 :=
    congrFun he.1 0
  have he1 : P.betav * e 4 * e 0 - (P.muh + P.delt + P.r1) * e 1 = 0 :=
    congrFun he.1 1
  have he2 : P.r1 * e 1 - (P.r2 + P.muh) * e 2 = 0 := congrFun he.1 2
  have he3 : P.Lamv - P.betah * e 3 * e 1 - P.muv * e 3 = 0 := congrFun he.1 3
  have he4 : P.betah * e 3 * e 1 - P.muv * e 4 = 0 := congrFun he.1 4
  have heq (t : ℝ) (i : Fin 5) : x t i = e i*q t i := by
    exact (mul_div_cancel₀ _ (he.2 i).ne').symm
  have hd (t : ℝ) (ht : 0 < t) (i : Fin 5) :
      HasDerivAt (fun z => q z i) (field P (x t) i / e i) t := by
    exact (hasDerivAt_pi.mp ((hx.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)) i).div_const (e i)
  have ds (t : ℝ) (ht : 0 < t) : HasDerivAt (fun z => q z 0)
      (c.m*(1-q t 0) + c.a*c.J*(1-q t 0*q t 4) + c.g*(q t 2-1)) t := by
    apply (hd t ht 0).congr_deriv
    change (P.Lamh - P.betav*x t 4*x t 0 - P.muh*x t 0 + P.r2*x t 2) / e 0 = _
    rw [hm, ha, hJ, hg, heq t 4, heq t 0, heq t 2]
    field_simp
    linear_combination he0 + (1-q t 0*q t 4)*he1
  have di (t : ℝ) (ht : 0 < t) : HasDerivAt (fun z => q z 1)
      (c.a*(q t 0*q t 4-q t 1)) t := by
    apply (hd t ht 1).congr_deriv
    change (P.betav*x t 4*x t 0 - (P.muh+P.delt+P.r1)*x t 1)/e 1 = _
    rw [ha, heq t 4, heq t 0, heq t 1]
    field_simp
    linear_combination q t 0*q t 4*he1
  have dr (t : ℝ) (ht : 0 < t) : HasDerivAt (fun z => q z 2)
      (c.b*(q t 1-q t 2)) t := by
    apply (hd t ht 2).congr_deriv
    change (P.r1 * x t 1 - (P.r2+P.muh)*x t 2)/e 2 = _
    rw [hb, heq t 1, heq t 2]
    field_simp
    linear_combination q t 1*he2
  refine ⟨fun t ht i => div_pos (hx.2 t ht i) (he.2 i),?_,ds,di,dr,?_,?_,?_⟩
  · apply continuousOn_pi.mpr
    intro i
    exact (continuousOn_pi.mp hx.1.continuousOn i).div_const (e i)
  · intro t ht
    apply (hd t ht 3).congr_deriv
    change (P.Lamv - P.betah*x t 3*x t 1 - P.muv*x t 3)/e 3 =
      c.n*(1-q t 3)+c.h*(1-q t 3*q t 1)
    rw [hn,hh,heq t 3,heq t 1]
    field_simp
    linear_combination he3
  · intro t ht
    apply (hd t ht 4).congr_deriv
    change (P.betah*x t 3*x t 1 - P.muv*x t 4)/e 4 = c.n*(q t 3*q t 1-q t 4)
    rw [hn, heq t 3,heq t 1,heq t 4]
    field_simp
    linear_combination q t 3*q t 1*he4
  · intro t ht
    have dv := (((ds t ht).add ((di t ht).const_mul c.J)).add
        ((dr t ht).const_mul c.P)).div_const (1+c.J+c.P)
    exact dv.congr_deriv (weighted_rate (q t) hu hp')

/-! ## Two algebraic estimates -/

/-- A four-factor arithmetic-geometric mean inequality for the cycle of flux ratios. -/
theorem four_pos {x A B1 C : ℝ} (hx : 0 < x) (ha : 0 < A) (hb : 0 < B1)
    (hc : 0 < C) (hm : A * B1 * C = x) :
    0 ≤ 1/x + A + B1 + C - 4 := by
  have hl := congrArg Real.log hm
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne'] at hl
  have hi := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at hi
  rw [one_div]
  linarith only [hl, hi, Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc]

/-- Vanishing of the four-term gap forces equality of all flux ratios. -/
theorem four_eq {x A B1 C : ℝ} (hx : 0 < x) (ha : 0 < A) (hb : 0 < B1)
    (hc : 0 < C) (hm : A * B1 * C = x) (heq : 1/x + A + B1 + C - 4 = 0) :
    A = 1 ∧ B1 = 1 ∧ C = 1 := by
  have hl := congrArg Real.log hm
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne'] at hl
  have hi := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at hi
  rw [one_div] at heq
  have ha' := Real.log_le_sub_one_of_pos ha
  have hb' := Real.log_le_sub_one_of_pos hb
  have hc' := Real.log_le_sub_one_of_pos hc
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    linarith only [heq, hl, hi, Real.log_lt_sub_one_of_pos ha h, hb', hc']
  · by_contra h
    linarith only [heq, hl, hi, ha', Real.log_lt_sub_one_of_pos hb h, hc']
  · by_contra h
    linarith only [heq, hl, hi, ha', hb', Real.log_lt_sub_one_of_pos hc h]

private theorem red_identity {B s t : ℝ} (hB : 0 < B) (hs : 0 < s) (ht : 0 < t) :
    t/s^2 - t - 4 + (1-t)*(B-s^2-(B-1)*t)/(B*t) =
      (s - 1)^2/B + (B-s^2)*(s-t)^2/(B*t*s^2) + 2/s - 6 := by
  field_simp
  ring

/-- Completing two squares and applying the logarithmic inequality to the
six positive factors A, B1, C, 1/v, 1/√X, 1/√X yields a quantitative lower bound. -/
theorem red_pos {B X t v A B1 C : ℝ} (hB : 0 < B) (hX : 0 < X) (ht : 0 < t)
    (hv : 0 < v) (ha : 0 < A) (hb : 0 < B1) (hc : 0 < C) (_hlt : X < B)
    (hm : A * B1 * C = X * v) :
    (Real.sqrt X - 1)^2/B + (B-X)*(Real.sqrt X-t)^2/(B*t*X) ≤
      t/X - t + A + B1 + C + 1/v - 4 + (1-t)*(B-X-(B-1)*t)/(B*t) := by
  have hs := Real.sqrt_pos.2 hX
  have hs2 := Real.sq_sqrt hX.le
  have hl := congrArg Real.log hm
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne',
      Real.log_mul hX.ne' hv.ne'] at hl
  have hi := Real.log_le_sub_one_of_pos (one_div_pos.mpr hv)
  have hj := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  rw [one_div, Real.log_inv] at hi
  rw [one_div, Real.log_inv, Real.log_sqrt hX.le] at hj
  have h := red_identity hB hs ht
  rw [hs2, div_eq_mul_inv (2:ℝ)] at h
  rw [one_div]
  linarith only [h, hl, hi, hj, Real.log_le_sub_one_of_pos ha,
    Real.log_le_sub_one_of_pos hb, Real.log_le_sub_one_of_pos hc]

/-! ## The correction at zero mortality -/

/-- A scalar decay law gives the same decay law for magnitude, including at zero. -/
theorem abs_decay_within {v : ℝ → ℝ} {μ τ : ℝ} {A : Set ℝ}
    (dv : HasDerivWithinAt v (μ * (1 - v τ)) A τ) :
    HasDerivWithinAt (fun z => |v z - 1|) (-μ * |v τ - 1|) A τ := by
  have d := dv.sub_const 1
  rcases lt_trichotomy (v τ - 1) 0 with hn | he | hp
  · apply ((hasDerivAt_abs_neg hn).comp_hasDerivWithinAt τ d).congr_deriv
    rw [abs_of_neg hn]
    ring
  · have h1 : v τ = 1 := sub_eq_zero.mp he
    rw [hasDerivWithinAt_iff_isLittleO] at d ⊢
    simpa [h1, Real.norm_eq_abs] using d.norm_left
  · apply ((hasDerivAt_abs_pos hp).comp_hasDerivWithinAt τ d).congr_deriv
    rw [abs_of_pos hp]
    ring

theorem abs_diff {v : ℝ → ℝ} {μ s : ℝ}
    (dv : HasDerivAt v (μ * (1 - v s)) s) :
    HasDerivAt (fun z => |v z - 1|) (-μ * |v s - 1|) s := by
  exact hasDerivWithinAt_univ.mp (abs_decay_within dv.hasDerivWithinAt)

theorem phi_deriv {f : ℝ → ℝ} {f' t : ℝ} (h : 0 < f t) (hd : HasDerivAt f f' t) :
    HasDerivAt (fun s => phi (f s)) ((1 - 1/f t)*f') t := by
  unfold phi
  apply ((hd.sub_const 1).sub (hd.log h.ne')).congr_deriv
  ring

/-- The contribution from the mean host population. -/
private noncomputable def meanRate (μ D P B x v r : ℝ) :=
  if D = 0 then ((1 - 1/v)*(μ*(1-v)) + (2+1/P)*(-μ*|v-1|))/μ
  else (1 - 1/v)*((μ+D)*(1-v) + D*(x-r)/B)/D

noncomputable def corrRate (J P μ D b x u v r : ℝ) :=
  meanRate μ D P (1+J+P) x v r + J/(1+J+P)*((1-1/r)*(b*(u-r)))/b

theorem corr_diff {J P μ D b x u s : ℝ} {v r : ℝ → ℝ}
    (hv : 0 < v s) (hr : 0 < r s)
    (dv : HasDerivAt v ((μ+D)*(1-v s)+D*(x-r s)/(1+J+P)) s)
    (dr : HasDerivAt r (b*(u-r s)) s) :
    HasDerivAt (fun t => corr μ b D J P (1+J+P) (v t) (r t))
      (corrRate J P μ D b x u (v s) (r s)) s := by
  have drec := ((phi_deriv hr dr).const_mul (J/(1+J+P))).div_const b
  unfold corr corrRate meanRate
  by_cases hd : D = 0
  · subst D
    simp only [add_zero, zero_mul, zero_div, if_true] at dv ⊢
    exact (((phi_deriv hv dv).add ((abs_diff dv).const_mul (2+1/P))).div_const μ).add drec
  · simp only [if_neg hd]
    exact ((phi_deriv hv dv).div_const D).add drec

/-- In the zero mortality case the absolute value term controls the
cross term even at the stationary value of the population. -/
private theorem meanRate_bound {μ D P B x v r : ℝ}
    (hμ : 0 < μ) (hD : 0 ≤ D) (hP : 0 < P) (hB : 0 < B)
    (hx : 0 < x) (hv : 0 < v) (hr : 0 < r)
    (hxb : x < B*v) (hrb : P*r < B*v) :
    meanRate μ D P B x v r ≤ -(v-1)^2/v + (v-1)*(x-r)/(v*B) := by
  unfold meanRate
  split
  · have hab : |x-r| ≤ (2+1/P)*(v*B) := by
      have hr' : r < v*B/P := by
        apply (lt_div_iff₀ hP).mpr
        rwa [mul_comm r, mul_comm v]
      rw [add_mul, one_div, inv_mul_eq_div]
      apply abs_le.mpr
      constructor <;> linarith
    have hu : |(v-1)*(x-r)/(v*B)| ≤ (2+1/P)*|v-1| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hv hB)]
      apply (div_le_iff₀ (mul_pos hv hB)).mpr
      convert mul_le_mul_of_nonneg_left hab (abs_nonneg (v-1)) using 1; ring
    rw [show ((1-1/v)*(μ*(1-v))+(2+1/P)*(-μ*|v-1|))/μ =
        -(v-1)^2/v - (2+1/P)*|v-1| by field_simp; ring]
    linarith [(abs_le.mp hu).1]
  · rename_i hne
    have hd := hD.lt_of_ne (Ne.symm hne)
    rw [show (1-1/v)*((μ+D)*(1-v)+D*(x-r)/B)/D =
       -(v-1)^2/v + (v-1)*(x-r)/(v*B) - μ*(v-1)^2/(D*v) by field_simp; ring]
    exact sub_le_self _ (by positivity)

/-- Collect the two correction terms in ratio coordinates. -/
private theorem corr_identity {J B b x u v r X t A B₁ C : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hX : 0 < X) (ht : 0 < t)
    (ex : x = X*v) (er : r = t*v)
    (eu : J*(u-r) = v*(B-X-(B-1)*t)) :
    r/x-r+(A+B₁+C-3) - (-(v-1)^2/v + (v-1)*(x-r)/(v*B) +
      J/B*((1-1/r)*(b*(u-r)))/b) =
    t/X-t+A+B₁+C+1/v-4+(1-t)*(B-X-(B-1)*t)/(B*t) := by
  rw [show J/B*((1-1/r)*(b*(u-r)))/b = (1-1/r)*(J*(u-r))/B by
    have hr : 0 < r := by rw [er]; positivity
    field_simp, eu, ex, er]
  field_simp
  ring

theorem corr_bound {J P μ D b x u v r A B₁ C : ℝ}
    (hJ : 0<J) (hP : 0<P) (hμ : 0<μ) (hD : 0≤D) (hb : 0<b)
    (hx : 0<x) (hu : 0<u) (hr : 0<r) (hA : 0<A) (hB₁ : 0<B₁) (hC : 0<C)
    (hv : v=(x+J*u+P*r)/(1+J+P)) (hprod : A*B₁*C=x) :
    sq (1+J+P) (x/v) (r/v) ≤ r/x-r+(A+B₁+C-3)-corrRate J P μ D b x u v r := by
  let B := 1+J+P
  have hB : 0 < B := by unfold B; positivity
  have hvp : 0 < v := by rw [hv]; positivity
  have eq : x+J*u+P*r = B*v := by
    rw [hv]
    exact (mul_div_cancel₀ _ hB.ne').symm
  have hxb : x < B*v := by rw [← eq]; linarith [mul_pos hJ hu, mul_pos hP hr]
  have hrb : P*r < B*v := by rw [← eq]; linarith [mul_pos hJ hu]
  have hX := div_pos hx hvp
  have ht := div_pos hr hvp
  have lt := (div_lt_iff₀ hvp).mpr hxb
  have ex := (div_mul_cancel₀ x hvp.ne').symm
  have er := (div_mul_cancel₀ r hvp.ne').symm
  have eu : J*(u-r) = v*(B-x/v-(B-1)*(r/v)) := by
    rw [mul_sub v, mul_sub v, mul_div_cancel₀ _ hvp.ne', mul_left_comm v (B-1),
        mul_div_cancel₀ _ hvp.ne', mul_comm v, ← eq]
    unfold B
    ring
  have hred := red_pos hB hX ht hvp hA hB₁ hC lt (hprod.trans ex)
  rw [← corr_identity hB hb hvp hX ht ex er eu] at hred
  exact hred.trans (sub_le_sub_left (add_le_add
    (meanRate_bound hμ hD hP hB hx hvp hr hxb hrb) (le_refl _)) _)

/-! ## Dissipation of the Lyapunov function -/

/-- Regroup the derivatives of the four individual entropies into a
dissipative sum and the term coming from the return flow. -/
theorem flux_identity {m n a J g h x u r w z : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hx : 0 < x) (hu : 0 < u) (hw : 0 < w) (hz : 0 < z) :
    (1 - 1/x)*(m*(1-x) + a*J*(1-x*z) + g*(r-1)) +
      J*((1 - 1/u)*(a*(x*z-u))) +
      (a*J/h)*((1 - 1/w)*(n*(1-w) + h*(1-w*u))) +
      (a*J/n)*((1 - 1/z)*(n*(w*u-z))) =
    -(m * (x-1)^2 / x + (a*J/h)*n*(w-1)^2 / w +
      (a*J-g) * (1/x + x*z/u + 1/w + w*u/z - 4)) -
      g * (r/x-r+(x*z/u + 1/w + w*u/z - 3)) := by
  field_simp
  ring

/-- Dissipation along all strictly positive normalized trajectories. -/
theorem normal_decrease {c : Rates} {q : ℝ → State} (hq : Normal c q)
    (t : ℝ) (ht : 0 < t) :
    ∃ v : ℝ, HasDerivAt (fun s => val c (q s)) v t ∧ v ≤ - diss c (q t) := by
  have h := hq.pos t (mem_Ici.mpr ht.le)
  have hx := h 0
  have hu := h 1
  have hr := h 2
  have hw := h 3
  have hz := h 4
  have hJ := c.hJ
  have hP := c.hP
  have hv : 0 < wt c (q t) := by
    unfold wt
    positivity
  have dc := corr_diff (v := fun s => wt c (q s)) (r := fun s => q s 2)
     hv hr (hq.dv t ht) (hq.dr t ht)
  have dx := phi_deriv (f := fun s => q s 0) hx (hq.ds t ht)
  have du := phi_deriv (f := fun s => q s 1) hu (hq.di t ht)
  have dw := phi_deriv (f := fun s => q s 3) hw (hq.du t ht)
  have dz := phi_deriv (f := fun s => q s 4) hz (hq.dy t ht)
  refine ⟨_, ((((dx.add (du.const_mul c.J)).add (dw.const_mul (c.a*c.J/c.h))).add
    (dz.const_mul (c.a*c.J/c.n))).add (dc.const_mul c.g)), ?_⟩
  have hp : q t 0*q t 4/q t 1 * (1 / q t 3) * (q t 3*q t 1/q t 4) = q t 0 := by
    field_simp
  have hl := corr_bound (v := wt c (q t)) (u := q t 1) (r := q t 2)
    c.hJ c.hP c.hm c.hD c.hb hx hu hr
    (div_pos (mul_pos hx hz) hu) (one_div_pos.mpr hw)
    (div_pos (mul_pos hw hu) hz) rfl hp
  rw [flux_identity c.hn c.hh hx hu hw hz]
  unfold diss
  linarith only [mul_le_mul_of_nonneg_left hl c.hg.le]

/-! ## Compact sublevels in the positive orthant -/

theorem phi_nn {t : ℝ} (h : 0 < t) : 0 ≤ phi t :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)

theorem phi_zero {t : ℝ} (h : 0 < t) : phi t = 0 ↔ t = 1 := by
  constructor
  · intro he
    by_contra hne
    exact (sub_pos.mpr (Real.log_lt_sub_one_of_pos h hne)).ne' he
  · rintro rfl
    simp [phi]

/-- Explicit bounds keep each coordinate of a sublevel set away from both ends
of the positive half-line. -/
private theorem phi_bounds {t B : ℝ} (ht : 0 < t) (hb : phi t ≤ B) :
    Real.exp (-1-B) ≤ t ∧ t ≤ 2*(B + Real.log 2) := by
  unfold phi at hb
  constructor
  · apply (Real.le_log_iff_exp_le ht).mp
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div ht.ne' (by norm_num)] at h
    linarith

theorem subcompact {e : State} (he : InInterior e) {L : State → ℝ}
    (hc : ContinuousOn L {z | InInterior z})
    (hb : ∀ i : Fin 5, ∃ c : ℝ, 0 < c ∧
      ∀ z : State, InInterior z → c * phi (z i / e i) ≤ L z)
    (K : ℝ) : IsCompact {z : State | InInterior z ∧ L z ≤ K} := by
  choose c cp cb using hb
  let lo : State := fun i => Real.exp (-1 - K/c i) * e i
  let hi : State := fun i => 2*(K/c i + Real.log 2) * e i
  have hbox : Icc lo hi ⊆ {z | InInterior z} := by
    intro z hz i
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (he i)) (hz.1 i)
  have heq : {z : State | InInterior z ∧ L z ≤ K} = Icc lo hi ∩ L ⁻¹' Iic K := by
    ext z
    constructor
    · rintro ⟨hz, hK⟩
      have hg (i : Fin 5) : lo i ≤ z i ∧ z i ≤ hi i := by
        have hv : phi (z i / e i) ≤ K / c i := by
          rw [le_div_iff₀ (cp i), mul_comm]
          exact (cb i z hz).trans hK
        obtain ⟨hl, hu⟩ := phi_bounds (div_pos (hz i) (he i)) hv
        exact ⟨(le_div_iff₀ (he i)).mp hl, (div_le_iff₀ (he i)).mp hu⟩
      exact ⟨⟨fun i => (hg i).1, fun i => (hg i).2⟩, hK⟩
    · exact fun h => ⟨hbox h.1, h.2⟩
  rw [heq]
  exact (hc.mono hbox).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc K

private theorem wt_pos_val (c : Rates) {q : State} (hq : InInterior q) : 0 < wt c q := by
  have := c.hJ
  have := c.hP
  have := hq 0
  have := hq 1
  have := hq 2
  unfold wt
  positivity

theorem val_cont (c : Rates) : ContinuousOn (val c) {q | InInterior q} := by
  intro q hq
  have hp : InInterior q := hq
  have hw : 0 < wt c q := wt_pos_val c hp
  have hφ (j : Fin 5) : ContinuousAt (fun z : State => phi (z j)) q := by
    exact ((continuous_apply j).continuousAt.sub continuousAt_const).sub
      ((continuous_apply j).continuousAt.log (hp j).ne')
  have hv : ContinuousAt (wt c) q := by
    unfold wt
    fun_prop
  have hφv : ContinuousAt (fun z => phi (wt c z)) q :=
    (hv.sub continuousAt_const).sub (hv.log hw.ne')
  have hcorr : ContinuousAt (fun z : State =>
      corr c.m c.b c.D c.J c.P (1+c.J+c.P) (wt c z) (z 2)) q := by
    unfold corr
    by_cases h : c.D = 0
    · simp only [if_pos h]
      exact ((hφv.add (continuousAt_const.mul
        (hv.sub continuousAt_const).abs)).div_const _).add
        ((continuousAt_const.mul (hφ 2)).div_const _)
    · simp only [if_neg h]
      exact (hφv.div_const _).add ((continuousAt_const.mul (hφ 2)).div_const _)
  apply ContinuousAt.continuousWithinAt
  exact ((((hφ 0).add (continuousAt_const.mul (hφ 1))).add
    (continuousAt_const.mul (hφ 3))).add (continuousAt_const.mul (hφ 4))).add
      (continuousAt_const.mul hcorr)

/-- All five coordinates carry a strictly positive weight. -/
private theorem val_weights (c : Rates) (j : Fin 5) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : State, InInterior q → d * phi (q j) ≤ val c q := by
  have hJ := c.hJ
  have hP := c.hP
  have ha := c.ha
  have hg := c.hg
  have hh := c.hh
  have hn := c.hn
  have hb := c.hb
  have hd : 0 < 1 + c.J + c.P := by positivity
  let d : State := ![1, c.J, c.g*(c.J/(1+c.J+c.P))/c.b, c.a*c.J/c.h, c.a*c.J/c.n]
  refine ⟨d j, ?_, ?_⟩
  · fin_cases j <;> norm_num [d] <;> positivity
  intro q hq
  have h0 := phi_nn (hq 0)
  have h1 := mul_nonneg hJ.le (phi_nn (hq 1))
  have h2 := mul_nonneg (show 0 ≤ c.g*(c.J/(1+c.J+c.P))/c.b by positivity) (phi_nn (hq 2))
  have h3 := mul_nonneg (show 0 ≤ c.a*c.J/c.h by positivity) (phi_nn (hq 3))
  have h4 := mul_nonneg (show 0 ≤ c.a*c.J/c.n by positivity) (phi_nn (hq 4))
  have ht : 0 ≤ (if c.D = 0 then
      (phi (wt c q) + (2 + 1/c.P)*|wt c q - 1|)/c.m else phi (wt c q) / c.D) := by
    have hφ := phi_nn (wt_pos_val c hq)
    have hm := c.hm
    have hD := c.hD
    split <;> positivity
  have hv := mul_nonneg hg.le ht
  unfold val corr
  rw [mul_add c.g, show c.g*(c.J/(1+c.J+c.P)*phi (q 2)/c.b) =
      c.g*(c.J/(1+c.J+c.P))/c.b*phi (q 2) by ring]
  fin_cases j
  · change 1 * phi (q 0) ≤ _
    linarith only [h1, h2, h3, h4, hv]
  · change c.J * phi (q 1) ≤ _
    linarith only [h0, h2, h3, h4, hv]
  · change c.g*(c.J/(1+c.J+c.P))/c.b * phi (q 2) ≤ _
    linarith only [h0, h1, h3, h4, hv]
  · change c.a*c.J/c.h * phi (q 3) ≤ _
    linarith only [h0, h1, h2, h4, hv]
  · change c.a*c.J/c.n * phi (q 4) ≤ _
    linarith only [h0, h1, h2, h3, hv]

theorem val_nn (c : Rates) {q : State} (hq : InInterior q) : 0 ≤ val c q := by
  obtain ⟨d, hd, h⟩ := val_weights c 0
  exact (mul_nonneg hd.le (phi_nn (hq 0))).trans (h q hq)

theorem val_eq (c : Rates) {q : State} (hq : InInterior q) (h : val c q = 0) : q = 1 := by
  funext j
  obtain ⟨d, hd, hbound⟩ := val_weights c j
  apply (phi_zero (hq j)).mp
  apply le_antisymm _ (phi_nn (hq j))
  exact nonpos_of_mul_nonpos_right ((hbound q hq).trans h.le) hd

theorem val_one (c : Rates) : val c 1 = 0 := by
  have hJ := c.hJ
  have hP := c.hP
  have hw : wt c 1 = 1 := by
    simp [wt, div_self (by positivity : 1 + c.J + c.P ≠ 0)]
  simp [val, corr, hw, phi]

theorem val_compact (c : Rates) (L : ℝ) : IsCompact {q : State | InInterior q ∧ val c q ≤ L} := by
  apply subcompact (e := 1) (by intro j; exact zero_lt_one) (val_cont c) _ L
  intro j
  simpa using val_weights c j

/-! ## Equality in the dissipation estimate -/

private theorem dwt_bounds (c : Rates) {q : State} (hq : InInterior q) :
    0 < wt c q ∧ q 0 / wt c q < 1 + c.J + c.P := by
  have hJ := c.hJ
  have hP := c.hP
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have hv : 0 < wt c q := by unfold wt; positivity
  refine ⟨hv, (div_lt_iff₀ hv).mpr ?_⟩
  unfold wt
  rw [mul_div_cancel₀ _ (show 1 + c.J + c.P ≠ 0 by positivity)]
  linarith only [mul_pos hJ h1, mul_pos hP h2]

theorem diss_cont (c : Rates) : ContinuousOn (diss c) {q | InInterior q} := by
  intro q hq
  change InInterior q at hq
  have hv := (dwt_bounds c hq).1
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  have hJ := c.hJ
  have hP := c.hP
  have hw : ContinuousAt (wt c) q := by unfold wt; fun_prop
  have ha (i : Fin 5) : ContinuousAt (fun z : State => z i) q :=
    (continuous_apply i).continuousAt
  have hX : ContinuousAt (fun z => z 0 / wt c z) q := (ha 0).div hw hv.ne'
  have ht : ContinuousAt (fun z => z 2 / wt c z) q := (ha 2).div hw hv.ne'
  have hB : 0 < 1 + c.J + c.P := by positivity
  have hc : ContinuousAt (fun z : State => 1 / z 0 + z 0*z 4/z 1 + 1/z 3 +
      z 3*z 1/z 4 - 4) q :=
    ((((continuousAt_const.div (ha 0) h0.ne').add
      (((ha 0).mul (ha 4)).div (ha 1) h1.ne')).add
      (continuousAt_const.div (ha 3) h3.ne')).add
      (((ha 3).mul (ha 1)).div (ha 4) h4.ne')).sub continuousAt_const
  have hs : ContinuousAt (fun z => sq (1+c.J+c.P) (z 0/wt c z) (z 2/wt c z)) q :=
    (((hX.sqrt.sub continuousAt_const).pow 2).div_const _).add
      (((continuousAt_const.sub hX).mul ((hX.sqrt.sub ht).pow 2)).div
        ((continuousAt_const.mul ht).mul hX)
        (mul_pos (mul_pos hB (div_pos h2 hv)) (div_pos h0 hv)).ne')
  apply ContinuousAt.continuousWithinAt
  exact ((((continuousAt_const.mul (((ha 0).sub continuousAt_const).pow 2)).div
    (ha 0) h0.ne').add ((continuousAt_const.mul
    (((ha 3).sub continuousAt_const).pow 2)).div (ha 3) h3.ne')).add
    (continuousAt_const.mul hc)).add (continuousAt_const.mul hs)

private theorem flux_prod {q : State} (hq : InInterior q) :
    q 0 * q 4 / q 1 * (1 / q 3) * (q 3 * q 1 / q 4) = q 0 := by
  have h1 := hq 1
  have h3 := hq 3
  have h4 := hq 4
  field_simp

private theorem diss_parts (c : Rates) {q : State} (hq : InInterior q) :
    0 ≤ c.m * (q 0-1)^2 / q 0 ∧
    0 ≤ (c.a*c.J/c.h)*c.n*(q 3-1)^2 / q 3 ∧
    0 ≤ (c.a*c.J-c.g) * (1/q 0 + q 0*q 4/q 1 + 1/q 3 + q 3*q 1/q 4 - 4) ∧
    0 ≤ c.g * sq (1+c.J+c.P) (q 0/wt c q) (q 2/wt c q) := by
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  have hJ := c.hJ
  have hP := c.hP
  have hm := c.hm
  have hn := c.hn
  have ha := c.ha
  have hh := c.hh
  obtain ⟨hv, hX⟩ := dwt_bounds c hq
  refine ⟨by positivity, by positivity, mul_nonneg (sub_nonneg.mpr c.hlt.le) ?_,
    mul_nonneg c.hg.le ?_⟩
  · exact four_pos h0 (div_pos (mul_pos h0 h4) h1) (one_div_pos.mpr h3)
      (div_pos (mul_pos h3 h1) h4) (flux_prod hq)
  · have hBX := sub_pos.mpr hX
    unfold sq
    positivity

theorem diss_nn (c : Rates) {q : State} (hq : InInterior q) : 0 ≤ diss c q := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := diss_parts c hq
  exact add_nonneg (add_nonneg (add_nonneg h₀ h₁) h₂) h₃

private theorem sq_zero {B X t : ℝ} (hb : 0 < B) (hx : 0 < X) (ht : 0 < t)
    (hbx : X < B) (h : sq B X t = 0) : X = 1 ∧ t = 1 := by
  have hb' := sub_pos.mpr hbx
  have hd : 0 < B * t * X := by positivity
  unfold sq at h
  rw [add_eq_zero_iff_of_nonneg (div_nonneg (sq_nonneg _) hb.le)
    (div_nonneg (mul_nonneg hb'.le (sq_nonneg _)) hd.le)] at h
  obtain ⟨h₁,h₂⟩ := h
  have hr : Real.sqrt X = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h₁).resolve_right hb.ne'))
  have hr' : Real.sqrt X = t := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp h₂).resolve_right hd.ne')).resolve_left hb'.ne'))
  exact ⟨by simpa only [hr, one_pow] using (Real.sq_sqrt hx.le).symm, hr'.symm.trans hr⟩

/-- Every component must be at equilibrium when dissipation vanishes. -/
theorem diss_eq (c : Rates) {q : State} (hq : InInterior q) (h : diss c q = 0) :
    q = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := diss_parts c hq
  unfold diss at h
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h₀ h₁) h₂) h₃,
    add_eq_zero_iff_of_nonneg (add_nonneg h₀ h₁) h₂, add_eq_zero_iff_of_nonneg h₀ h₁] at h
  obtain ⟨⟨⟨u,w⟩,a⟩,s⟩ := h
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  have hJ := c.hJ
  have hP := c.hP
  have hc := mul_pos (div_pos (mul_pos c.ha c.hJ) c.hh) c.hn
  have e0 : q 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp u).resolve_right h0.ne')).resolve_left c.hm.ne'))
  have e3 : q 3 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp w).resolve_right h3.ne')).resolve_left hc.ne'))
  have hab := (mul_eq_zero.mp a).resolve_left (sub_pos.mpr c.hlt).ne'
  have eA := (four_eq h0 (div_pos (mul_pos h0 h4) h1) (one_div_pos.mpr h3)
    (div_pos (mul_pos h3 h1) h4) (flux_prod hq) hab).1
  obtain ⟨hv, hX⟩ := dwt_bounds c hq
  obtain ⟨es,er⟩ := sq_zero (add_pos (add_pos one_pos hJ) hP) (div_pos h0 hv) (div_pos h2 hv)
    hX ((mul_eq_zero.mp s).resolve_left c.hg.ne')
  have ev : wt c q = 1 := ((div_eq_one_iff_eq hv.ne').mp es).symm.trans e0
  have e2 : q 2 = 1 := ((div_eq_one_iff_eq hv.ne').mp er).trans ev
  have e1 : q 1 = 1 := by
    unfold wt at ev
    have e := (div_eq_one_iff_eq (show 1 + c.J + c.P ≠ 0 by positivity)).mp ev
    rw [e0, e2] at e
    exact mul_left_cancel₀ hJ.ne' (show c.J * q 1 = c.J * 1 by linarith only [e])
  have e4 : q 4 = 1 := by simpa only [e0, e1, mul_one, one_mul, div_one] using eA
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-! ## Convergence and stability on compact sublevels -/

/-- A derivative bound in the open time interval makes a closed sublevel invariant. -/
theorem sublevel_aux {x : ℝ → State} {V : State → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), InInterior (x t))
    (hc : ContinuousOn (fun t => V (x t)) (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → ∃ v : ℝ, HasDerivAt (fun s => V (x s)) v t ∧ v ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ {z | InInterior z ∧ V z ≤ V (x 0)} := by
  have hm : AntitoneOn (fun t => V (x t)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨_, hv, _⟩ := hd t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨_, hv, hv0⟩ := hd t ht
      exact hv.deriv.trans_le hv0
  exact fun t ht => ⟨hx t ht, hm self_mem_Ici ht ht⟩

/-- On a compact tail, strict Lyapunov dissipation away from a single point
forces convergence. The proof uses only the real mean value theorem. -/
theorem attract_aux {K : Set (Fin 5 → ℝ)} {x : ℝ → Fin 5 → ℝ} {q : Fin 5 → ℝ}
    {V D : (Fin 5 → ℝ) → ℝ} (hK : IsCompact K)
    (hx : ∀ᶠ t in atTop, x t ∈ K) (hV : ContinuousOn V K) (hD : ContinuousOn D K)
    (hV0 : ∀ z ∈ K, 0 ≤ V z) (hD0 : ∀ z ∈ K, 0 ≤ D z)
    (hu : ∀ z ∈ K, (D z = 0 ∨ V z = 0) → z = q) (hvq : V q = 0)
    (hd : ∀ᶠ t in atTop, ∃ v : ℝ, HasDerivAt (fun s => V (x s)) v t ∧ v ≤ - D (x t)) :
    Tendsto x atTop (𝓝 q) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hx.and hd)
  let f : ℝ → ℝ := fun t => V (x t)
  have hf : DifferentiableOn ℝ f (Ici T) := by
    intro t ht
    obtain ⟨_, hv, _⟩ := (hT t ht).2
    exact hv.differentiableAt.differentiableWithinAt
  have hdf : ∀ t ∈ interior (Ici T), deriv f t ≤ - D (x t) := by
    intro t ht
    obtain ⟨_, hv, hv0⟩ := (hT t (interior_subset ht)).2
    exact hv.deriv.trans_le hv0
  have hm : AntitoneOn f (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuousOn (hf.mono interior_subset)
    intro t ht
    exact (hdf t ht).trans (neg_nonpos.mpr (hD0 _ (hT t (interior_subset ht)).1))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hKo : IsCompact (K ∩ {z | ε ≤ dist z q}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨δ, hδ, hδV⟩ := hKo.exists_forall_le' (hV.mono inter_subset_left) (a := 0) (by
    intro z hz
    apply lt_of_le_of_ne (hV0 z hz.1)
    intro hzero
    have he := hu z hz.1 (Or.inr hzero.symm)
    have hh : ε ≤ dist z q := hz.2
    rw [he, dist_self] at hh
    exact hε.not_ge hh)
  have hit : ∃ t : ℝ, T ≤ t ∧ f t < δ := by
    by_contra! hmiss
    have hp : ∀ z ∈ K, 0 < max (D z) (δ - V z) := by
      intro z hz
      rcases (hD0 z hz).eq_or_lt with hd0 | hdpos
      · have he := hu z hz (Or.inl hd0.symm)
        apply lt_of_lt_of_le _ (le_max_right _ _)
        rwa [he, hvq, sub_zero]
      · exact hdpos.trans_le (le_max_left _ _)
    obtain ⟨η, hη, hηD⟩ := hK.exists_forall_le' (hD.sup (continuousOn_const.sub hV)) hp
    have hde : ∀ t ∈ interior (Ici T), deriv f t ≤ -η := by
      intro t ht
      have ht' : T ≤ t := interior_subset ht
      apply (hdf t ht).trans
      apply neg_le_neg
      rcases le_max_iff.mp (hηD _ (hT t ht').1) with hh | hh
      · exact hh
      · exact False.elim (hη.not_ge (hh.trans (sub_nonpos.mpr (hmiss t ht'))))
    let U := T + (f T + 1) / η
    have hfT : 0 ≤ f T := hV0 _ (hT T le_rfl).1
    have hTU : T ≤ U := le_add_of_nonneg_right (by positivity)
    have hdec := (convex_Ici T).image_sub_le_mul_sub_of_deriv_le hf.continuousOn
      (hf.mono interior_subset) hde T self_mem_Ici U hTU hTU
    have hEq : η * (U - T) = f T + 1 := by
      dsimp [U]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hη.ne']
    have hfU : 0 ≤ f U := hV0 _ (hT U hTU).1
    linarith only [hEq, hdec, hfU]
  obtain ⟨t, ht, hlt⟩ := hit
  refine eventually_atTop.mpr ⟨t, fun u hu' => ?_⟩
  have hTu := ht.trans hu'
  by_contra! hfar
  exact ((hm ht hTu hu').trans_lt hlt).not_ge (hδV _ ⟨(hT u hTu).1, hfar⟩)

/-- A sufficiently small initial Lyapunov value excludes the whole exterior
of the prescribed ball, by compactness of the unit sublevel. -/
theorem stable_aux {e : State} (he : InInterior e) {V : State → ℝ}
    (hK : IsCompact {z | InInterior z ∧ V z ≤ 1})
    (hc : ContinuousOn V {z | InInterior z})
    (hn : ∀ z, InInterior z → 0 ≤ V z)
    (hu : ∀ z, InInterior z → V z = 0 → z = e) (hz : V e = 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ d : ℝ, 0 < d ∧ ∀ z y : State, InInterior z → InInterior y →
      dist z e < d → V y ≤ V z → dist y e < eps := by
  have hKo : IsCompact ({z | InInterior z ∧ V z ≤ 1} ∩ {z | eps ≤ dist z e}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨η, hη, hηV⟩ := hKo.exists_forall_le' (hc.mono (fun _ hm => hm.1.1)) (a := 0) (by
    intro z h
    apply lt_of_le_of_ne (hn z h.1.1)
    intro hz0
    have heq := hu z h.1.1 hz0.symm
    have hfar : eps ≤ dist z e := h.2
    rw [heq, dist_self] at hfar
    exact heps.not_ge hfar)
  obtain ⟨d, hd, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hc e he)
    (min 1 η) (lt_min one_pos hη)
  refine ⟨d, hd, ?_⟩
  intro z y hz' hy hze hyz
  have hv := hsmall hz' hze
  rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (hn z hz')] at hv
  obtain ⟨hy1, hyη⟩ := lt_min_iff.mp (hyz.trans_lt hv)
  by_contra! hfar
  exact hyη.not_ge (hηV y ⟨⟨hy, hy1.le⟩, hfar⟩)

/-! ## Return to the original coordinates -/

theorem normal_le {c : Rates} {q : ℝ → State} (h : Normal c q) :
    ∀ t ∈ Ici (0:ℝ), q t ∈ {z | InInterior z ∧ val c z ≤ val c (q 0)} := by
  apply sublevel_aux h.pos ((val_cont c).comp h.cont (fun t ht => h.pos t ht))
  intro t ht
  obtain ⟨v, hv, hd⟩ := normal_decrease h t ht
  exact ⟨v, hv, hd.trans (neg_nonpos.mpr (diss_nn c (h.pos t ht.le)))⟩

theorem normal_limit {c : Rates} {q : ℝ → State} (h : Normal c q) :
    Tendsto q atTop (𝓝 1) := by
  refine attract_aux (D := diss c) (val_compact c (val c (q 0)))
    ((eventually_ge_atTop (0:ℝ)).mono (normal_le h))
    ((val_cont c).mono fun _ hz => hz.1) ((diss_cont c).mono fun _ hz => hz.1)
    (fun _ hz => val_nn c hz.1) (fun _ hz => diss_nn c hz.1)
    (fun _ hz hh => hh.elim (diss_eq c hz.1) (val_eq c hz.1)) (val_one c) ?_
  exact (eventually_gt_atTop (0:ℝ)).mono (normal_decrease h)

def restore (e z : State) : State := fun i => z i * e i

theorem unscale {e : State} (he : InInterior e) (x : State) :
    restore e (scaled e x) = x := by
  funext i
  exact div_mul_cancel₀ _ (he i).ne'

theorem restore_one (e : State) : restore e 1 = e := by
  funext i
  exact one_mul (e i)

theorem scale_eq {e : State} (he : InInterior e) : scaled e e = 1 := by
  funext i
  exact div_self (he i).ne'

theorem normal_stability (c : Rates) (eps : ℝ) (heps : 0 < eps) :
    ∃ d : ℝ, 0 < d ∧ ∀ q, Normal c q → dist (q 0) 1 < d →
      ∀ t ∈ Ici (0:ℝ), dist (q t) 1 < eps := by
  have h1 : InInterior 1 := fun _ => zero_lt_one
  obtain ⟨d,hd,huse⟩ := stable_aux h1 (val_compact c 1) (val_cont c)
    (fun _ h => val_nn c h) (fun _ h => val_eq c h) (val_one c) eps heps
  refine ⟨d,hd,fun q hq h0 t ht => ?_⟩
  exact huse _ _ (hq.pos 0 self_mem_Ici) (hq.pos t ht) h0 (normal_le hq t ht).2

/-- The stability and convergence statements use the original five coordinates. -/
theorem stable_endemic {P : Params} {e : State} (hp : P.Legal) (he : EndemicEq P e) :
    GloballyAsymptoticallyStable P e := by
  obtain ⟨c, hn⟩ := mk_normal hp he
  have hc : Continuous (restore e) := by unfold restore; fun_prop
  have hs : Continuous (scaled e) := by unfold scaled; fun_prop
  constructor
  · intro eps heps
    obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (1:State))) eps heps
    obtain ⟨d,hd,hd'⟩ := normal_stability c η hη
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hs.continuousAt (x := e)) d hd
    refine ⟨δ,hδ,?_⟩
    intro x hx h0 t ht
    have hinit : dist (scaled e (x 0)) 1 < d := by
      rw [← scale_eq he.2]
      exact hδ' h0
    have hw := hh (hd' _ (hn x hx) hinit t ht)
    simpa only [unscale he.2, restore_one] using hw
  · intro x hx
    have hh := (hc.tendsto 1).comp (normal_limit (hn x hx))
    simpa only [Function.comp_def, unscale he.2, restore_one] using hh

theorem proof : ∀ P : Params, P.Legal → 1 < R0 P →
    (∃! e : State, EndemicEq P e) ∧ ∀ e : State, EndemicEq P e → GloballyAsymptoticallyStable P e := by
  intro P hp hR
  exact ⟨endemicEq_existsUnique P hp hR, fun _ he => stable_endemic hp he⟩

end Bio.ross_macdonald_waning_immunity_global_stability
end
