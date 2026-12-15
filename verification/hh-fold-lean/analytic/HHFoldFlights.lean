import HHFoldOrbits
import HHShooting

/-!
# Composition of the 48 first-return shooting arcs

A flight requires a positive-duration segment of the unmodified vector
field, and rules out upward crossings strictly in its interior. Endpoints
are handled separately. Its composition lemma checks the derivative at
the seam. Neither periodicity nor a fixed point is assumed.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

def Flight (J : ℝ) (a b : Phase) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Phase, γ 0 = a ∧ γ T = b ∧
    (∀ s ∈ Icc 0 T, HasDerivAt γ (rhs J (γ s)) s) ∧
    ∀ s ∈ Ioo 0 T, ¬ rising J (γ s)

/-- Both one-sided derivatives at the joining time are the given vector
field there, so this is a genuine solution across the join. -/
theorem Flight.append {a b c : Phase} {J : ℝ}
    (left : Flight J a b) (right : Flight J b c) (mid : ¬ rising J b) : Flight J a c := by
  obtain ⟨T,tp,g,gs,ge,dg,ng⟩ := left
  obtain ⟨U,up,f,fs,fe,df,nf⟩ := right
  let h : ℝ → Phase := fun t => if t ≤ T then g t else f (t-T)
  have low (t : ℝ) (ht : t ≤ T) : h t = g t := if_pos ht
  have high (t : ℝ) (ht : T ≤ t) : h t = f (t-T) := by
    rcases ht.eq_or_lt with e|l
    · subst t; rw [low _ le_rfl,ge,sub_self,fs]
    · exact if_neg l.not_ge
  have df' (t : ℝ) (ht : T ≤ t) (ht' : t ≤ T + U) :
      HasDerivAt (fun u => f (u-T)) (rhs J (h t)) t := by
    have m := (df (t-T) ⟨by linarith,by linarith⟩).scomp t ((hasDerivAt_id' t).sub_const T)
    rw [one_smul] at m
    rw [high t ht]
    exact m
  refine ⟨T+U,add_pos tp up,h,(low 0 tp.le).trans gs, ?_, ?_, ?_⟩
  · rw [high _ (by linarith), add_sub_cancel_left, fe]
  · intro t ht
    rcases lt_trichotomy t T with lt|eq|gt
    · rw [low t lt.le]
      exact (dg t ⟨ht.1,lt.le⟩).congr_of_eventuallyEq
        (show ∀ᶠ u in 𝓝 t, h u = g u from
          (eventually_lt_nhds lt).mono fun u hu => low u hu.le)
    · subst t
      have dl : HasDerivWithinAt h (rhs J (h T)) (Iic T) T := by
        rw [low _ le_rfl]
        apply (dg T (right_mem_Icc.mpr tp.le)).hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact low u hu
        · exact low T le_rfl
      have dr : HasDerivWithinAt h (rhs J (h T)) (Ici T) T := by
        apply (df' T le_rfl ht.2).hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact high u hu
        · exact high T le_rfl
      exact (dl.union dr).hasDerivAt (Eventually.of_forall (fun u => le_total u T))
    · exact (df' t gt.le ht.2).congr_of_eventuallyEq
        (show ∀ᶠ u in 𝓝 t, h u = f (u-T) from
          (eventually_gt_nhds gt).mono fun u hu => high u hu.le)
  · intro t ht
    rcases lt_trichotomy t T with lt|eq|gt
    · rw [low _ lt.le]; exact ng _ ⟨ht.1,lt⟩
    · subst t; rw [low _ le_rfl,ge]; exact mid
    · rw [high _ gt.le]; exact nf _ ⟨sub_pos.mpr gt, by linarith [ht.2]⟩

open HHShooting (Arcs orbit returnMap)

/-- Arc-level obligations for a neighborhood of section initial conditions. -/
structure ArcPhysical (A : Arcs) (p : Point) : Prop where
  flow : ∀ k : ℕ, k < 48 →
    Flight p.2 (orbit A p.2 k p.1) (orbit A p.2 (k+1) p.1)
  interior : ∀ k : ℕ, 0 < k → k < 48 → ¬ rising p.2 (orbit A p.2 k p.1)
  stop : rising p.2 (orbit A p.2 48 p.1)

theorem first_return {A : Arcs} {p : Point} (input : ArcPhysical A p)
    (init : rising p.2 (20,p.1)) : ReturnSegment (returnMap A) p := by
  have chain (k : ℕ) (hk : k < 48) :
      Flight p.2 (20,p.1) (orbit A p.2 (k+1) p.1) := by
    induction k with
    | zero => exact input.flow 0 hk
    | succ k ih =>
      exact (ih (by omega)).append (input.flow (k+1) hk)
        (input.interior (k+1) (by omega) hk)
  obtain ⟨T,pos,g,start,finish,ode,avoid⟩ := chain 47 (by decide)
  have finish' : g T = orbit A p.2 48 p.1 := finish
  exact ⟨T,pos,g,start,finish'.trans (Prod.ext input.stop.1 rfl),
    by rw [start]; exact init, by rw [finish']; exact input.stop,ode,avoid⟩

end HHFold
