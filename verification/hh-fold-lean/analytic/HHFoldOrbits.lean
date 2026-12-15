import HHFoldReturn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# From one closed first return segment to a periodic HH solution

Only a finite interval of flow is used. The proof explicitly glues copies
of the segment across each seam and verifies the ODE there. The first
upward return gives a least period and distinguishes the two orbits
without choosing an absolute time origin.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

abbrev Phase := ℝ × Gates

/-- Removable singularity convention at the gate rate thresholds. -/
def psi (z : ℝ) := if z = 0 then 1 else z / (Real.exp z - 1)

/-- Space-clamped 1952 equations at 6.3°C in depolarization coordinates.
The order is voltage followed by the m,n,h gates. -/
def rhs (J : ℝ) (x : Phase) : Phase :=
  let u := x.1
  let m := x.2 0
  let n := x.2 1
  let h := x.2 2
  (J - 120 * m^3 * h * (u - 115) - 36 * n^4 * (u + 12) -
    (3/10)*(u - 10613/1000),
   vec (psi ((25-u)/10) * (1-m) - 4 * Real.exp (-u/18) * m)
       (psi ((10-u)/10) / 10 * (1-n) - Real.exp (-u/80) / 8 * n)
       ((7/100) * Real.exp (-u/20) * (1-h) - h / (Real.exp ((30-u)/10) + 1)))

def rising (J : ℝ) (x : Phase) := x.1 = 20 ∧ 0 < (rhs J x).1

/-- The physically relevant first return. No periodicity is assumed. -/
def ReturnSegment (P : Point → Gates) (x : Point) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Phase, γ 0 = (20, x.1) ∧ γ T = (20, P x) ∧
    rising x.2 (γ 0) ∧ rising x.2 (γ T) ∧
    (∀ s ∈ Icc 0 T, HasDerivAt γ (rhs x.2 (γ s)) s) ∧
    ∀ s ∈ Ioo 0 T, ¬rising x.2 (γ s)

/-- A nonstationary full solution with least period T and an unambiguous
rising section point. -/
structure Firing (x : Point) (γ : ℝ → Phase) (T : ℝ) : Prop where
  start : γ 0 = (20, x.1)
  ode : ∀ t, HasDerivAt γ (rhs x.2 (γ t)) t
  pos : 0 < T
  periodic : ∀ t, γ (t + T) = γ t
  least : ∀ d : ℝ, 0 < d → (∀ t, γ (t + d) = γ t) → T ≤ d
  transversal : rising x.2 (γ 0)
  only : ∀ t, rising x.2 (γ t) → γ t = γ 0

def wrap (T t : ℝ) : ℝ := t - (⌊t / T⌋ : ℝ)*T

theorem wrap_range {T : ℝ} (hT : 0 < T) (t : ℝ) : wrap T t ∈ Ico 0 T := by
  unfold wrap
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (t/T)))
  · linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t/T))]

theorem wrap_period {T : ℝ} (hT : 0 < T) (t : ℝ) : wrap T (t+T) = wrap T t := by
  unfold wrap
  rw [add_div, div_self hT.ne', Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

variable {T : ℝ} {γ : ℝ → Phase}

theorem lap_eq (hT : 0 < T) (close : γ T = γ 0) (k : ℤ) (t : ℝ)
    (ht : t - (k : ℝ)*T ∈ Icc 0 T) : γ (wrap T t) = γ (t - (k : ℝ)*T) := by
  rcases ht.2.eq_or_lt with e|l
  · have te : t = (k + 1 : ℝ) * T := by linarith
    rw [e, te, wrap, mul_div_cancel_right₀ _ hT.ne', Int.floor_add_one, Int.floor_intCast,
      Int.cast_add, Int.cast_one, sub_self,close]
  · have hk : ⌊t/T⌋ = k :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr (by linarith [ht.1]),
        (div_lt_iff₀ hT).mpr (by linarith)⟩
    rw [wrap,hk]

theorem lap_deriv (J : ℝ) (hT : 0 < T) (close : γ T = γ 0)
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt γ (rhs J (γ s)) s) (k : ℤ) (t : ℝ)
    {S : Set ℝ} (ht : t - (k : ℝ)*T ∈ Icc 0 T)
    (hS : ∀ᶠ u in 𝓝[S] t, u - (k : ℝ)*T ∈ Icc 0 T) :
    HasDerivWithinAt (γ ∘ wrap T) (rhs J (γ (wrap T t))) S t := by
  have d := (ode _ ht).scomp t ((hasDerivAt_id' t).sub_const ((k:ℝ)*T))
  rw [one_smul] at d
  rw [lap_eq hT close k t ht]
  exact d.hasDerivWithinAt.congr_of_eventuallyEq (hS.mono (lap_eq hT close k))
    (lap_eq hT close k t ht)

/-- Tiling the real line, checking both one-sided derivatives at each seam. -/
theorem all_time (J : ℝ) (hT : 0 < T) (close : γ T = γ 0)
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt γ (rhs J (γ s)) s) (t : ℝ) :
    HasDerivAt (γ ∘ wrap T) (rhs J (γ (wrap T t))) t := by
  let k := ⌊t / T⌋
  have h : t - (k : ℝ)*T ∈ Ico 0 T := wrap_range hT t
  have r : HasDerivWithinAt (γ ∘ wrap T) (rhs J (γ (wrap T t))) (Ici t) t := by
    apply lap_deriv J hT close ode k t ⟨h.1,h.2.le⟩
    filter_upwards [Ico_mem_nhdsGE (show t < ↑k*T + T by linarith [h.2])] with u hu
    exact ⟨by linarith [h.1,hu.1], by linarith [hu.2]⟩
  have l : HasDerivWithinAt (γ ∘ wrap T) (rhs J (γ (wrap T t))) (Iic t) t := by
    obtain ⟨j,hj⟩ : ∃ j : ℤ, t - (j:ℝ)*T ∈ Ioc 0 T := by
      rcases h.1.eq_or_lt with e|p
      · refine ⟨k-1, ?_⟩
        rw [Int.cast_sub, Int.cast_one]
        exact ⟨by linarith, by linarith⟩
      · exact ⟨k,p,h.2.le⟩
    apply lap_deriv J hT close ode j t ⟨hj.1.le,hj.2⟩
    filter_upwards [Ioc_mem_nhdsLE (show (j:ℝ)*T < t by linarith [hj.1])] with u hu
    exact ⟨by linarith [hu.1], by linarith [hj.2,hu.2]⟩
  exact (l.union r).hasDerivAt (Eventually.of_forall (fun u => le_total u t))

theorem fire {P : Point → Gates} {x : Point} (s : ReturnSegment P x)
    (fixed : P x = x.1) : ∃ γ T, Firing x γ T := by
  obtain ⟨T,pos,g,start,finish,cross0,_,ode,first⟩ := s
  have closed : g T = g 0 := by rw [finish,start,fixed]
  have g0 : (g ∘ wrap T) 0 = g 0 := by simp [wrap]
  refine ⟨g ∘ wrap T, T, g0.trans start, all_time x.2 pos closed ode, pos, ?_, ?_,
    g0.symm ▸ cross0, ?_⟩
  · intro t
    rw [Function.comp_apply,wrap_period pos]; rfl
  · intro d pd period
    by_contra! lt
    have e := period 0
    rw [zero_add, g0] at e
    have ed := lap_eq pos closed 0 d (by simpa using And.intro pd.le lt.le)
    simp only [Int.cast_zero,zero_mul,sub_zero] at ed
    exact first d ⟨pd,lt⟩ (by rw [← ed]; change rising x.2 ((g ∘ wrap T) d); rw [e]; exact cross0)
  · intro t rise
    change rising x.2 (g (wrap T t)) at rise
    have h := wrap_range pos t
    rcases h.1.eq_or_lt with e|p
    · rw [Function.comp_apply,← e,g0]
    · exact (first _ ⟨p,h.2⟩ rise).elim

/-- Equal-current orbits with different section gates cannot be phase shifts. -/
theorem distinct {x y : Point} {η : ℝ → Phase} {U : ℝ}
    (h : Firing x γ T) (k : Firing y η U) (same : x.2 = y.2) (ne : x ≠ y) :
    ∀ d, ¬ ∀ t, γ (t + d) = η t := by
  intro d eq
  have e := eq 0
  rw [zero_add] at e
  have r : rising x.2 (γ d) := by rw [e,same]; exact k.transversal
  have p := h.only d r
  rw [e,k.start,h.start] at p
  exact ne (Prod.ext (congrArg Prod.snd p.symm) same)

end HHFold
