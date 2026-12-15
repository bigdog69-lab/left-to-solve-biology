import HHGlobalBox

/-!
# Arbitrary forward durations for space-clamped Hodgkin–Huxley

Compactness gives a uniform Picard time on the invariant box. Gluing
successive solutions is legitimate because both derivatives at each
joining time are given by the same autonomous vector field.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

variable {J T U : ℝ} {x : Phase} {γ δ : ℝ → Phase}

theorem Step.initial (h : Step J T γ) (hu : 0 < U) (hle : U ≤ T) : Step J U γ :=
  ⟨hu,fun s hs => h.ode s ⟨hs.1,hs.2.trans hle⟩⟩

theorem Step.join (h : Step J T γ) (k : Step J U δ) (e : γ T = δ 0) :
    ∃ ζ : ℝ → Phase, ζ 0 = γ 0 ∧ Step J (T+U) ζ ∧ ζ (T+U) = δ U := by
  let ζ := fun t => if t ≤ T then γ t else δ (t-T)
  have low (t : ℝ) (ht : t ≤ T) : ζ t = γ t := if_pos ht
  have high (t : ℝ) (ht : T ≤ t) : ζ t = δ (t-T) := by
    rcases ht.eq_or_lt with ht|ht
    · subst t
      rw [low _ le_rfl, e, sub_self]
    · exact if_neg ht.not_ge
  have tail_d (t : ℝ) (ht : T ≤ t) (hl : t ≤ T+U) :
      HasDerivAt (fun u => δ (u-T)) (rhs J (ζ t)) t := by
    have g := (k.ode (t-T) ⟨sub_nonneg.mpr ht,by linarith⟩).scomp t ((hasDerivAt_id' t).sub_const T)
    rw [one_smul] at g
    rw [high t ht]
    exact g
  refine ⟨ζ,low _ h.pos.le,⟨add_pos h.pos k.pos, ?_⟩,?_⟩
  · intro t ht
    rcases lt_trichotomy t T with lt|eq|gt
    · rw [low t lt.le]
      apply (h.ode t ⟨ht.1,lt.le⟩).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds lt] with v hv
      exact low _ hv.le
    · subst t
      have dl : HasDerivWithinAt ζ (rhs J (ζ T)) (Iic T) T := by
        rw [low _ le_rfl]
        apply (h.ode T (right_mem_Icc.mpr h.pos.le)).hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact low _ hv
        · exact low _ le_rfl
      have dr : HasDerivWithinAt ζ (rhs J (ζ T)) (Ici T) T := by
        apply (tail_d T le_rfl ht.2).hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact high _ hv
        · exact high _ le_rfl
      exact (dl.union dr).hasDerivAt (Eventually.of_forall (fun v => le_total v T))
    · apply (tail_d t gt.le ht.2).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds gt] with v hv
      exact high _ hv.le
  · rw [high _ (le_add_of_nonneg_right k.pos.le),add_sub_cancel_left]

private theorem uniform_time (J : ℝ) :
    ∃ r > 0, ∀ y : Phase, InBox y → ∃ f, f 0 = y ∧ Step J r f := by
  let P := fun s : Set Phase => ∃ r > 0, ∀ y ∈ s, ∃ f, f 0 = y ∧ Step J r f
  apply compact_box.induction_on (p:=P)
  · exact ⟨1,zero_lt_one,fun y hy => False.elim hy⟩
  · rintro s t hst ⟨r,hr,h⟩
    exact ⟨r,hr,fun y hy => h y (hst hy)⟩
  · rintro s t ⟨r,hr,h⟩ ⟨q,hq,k⟩
    have pos := lt_min hr hq
    refine ⟨min r q,pos,?_⟩
    rintro y (ys|yt)
    · obtain ⟨f,init,step⟩ := h y ys
      exact ⟨f,init,step.initial pos (min_le_left _ _)⟩
    · obtain ⟨f,init,step⟩ := k y yt
      exact ⟨f,init,step.initial pos (min_le_right _ _)⟩
  · intro y _
    have h : ContDiffAt ℝ 1 (rhs J) y := (smooth_at_current J).contDiffAt
    obtain ⟨r,hr,ε,hε,sol⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall y r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ hr),
      ε/2,half_pos hε,?_⟩
    intro z hz
    obtain ⟨f,init,df⟩ := sol z hz
    exact ⟨f,init,half_pos hε,fun t ht => df t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

/-- Every initial point in the indicated box gives a physical HH trajectory
up to any prescribed positive time, two-sided derivative at both ends included. -/
theorem step_exists (hJ : 6 ≤ J ∧ J ≤ 7) (hx : InBox x) (hT : 0 < T) :
    ∃ γ : ℝ → Phase, γ 0 = x ∧ Step J T γ ∧ ∀ t ∈ Icc 0 T, InBox (γ t) := by
  obtain ⟨r,hr,h⟩ := uniform_time J
  have iter (n : ℕ) : ∃ f, f 0 = x ∧ Step J (((n:ℝ)+1)*r) f := by
    induction n with
    | zero => simpa using h x hx
    | succ n ih =>
      obtain ⟨f,init,step⟩ := ih
      have hin := step.in_box hJ (init.symm ▸ hx) _ (right_mem_Icc.mpr step.pos.le)
      obtain ⟨g,ge,gs⟩ := h _ hin
      obtain ⟨k,ke,ks,_⟩ := step.join gs ge.symm
      rw [Nat.cast_succ,add_one_mul]
      exact ⟨k,ke.trans init,ks⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/r)
  obtain ⟨γ,init,s⟩ := iter n
  have le : T ≤ ((n:ℝ)+1)*r :=
    ((div_lt_iff₀ hr).mp (hn.trans (lt_add_one _))).le
  have ss := s.initial hT le
  exact ⟨γ,init,ss,ss.in_box hJ (init.symm ▸ hx)⟩

theorem step_unique (h : Step J T γ) (k : Step J T δ) (he : γ 0 = δ 0) :
    EqOn γ δ (Icc 0 T) := ode_unique h.ode k.ode he

#print axioms HHFold.step_exists
#print axioms HHFold.step_unique
end HHFold
