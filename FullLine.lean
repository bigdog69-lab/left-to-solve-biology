import Transfer

/-!
# Extending a shooting return and a positive minor vector

Extend the physical state to the entire real line using its return. Solve
the signed-minor system on this extension. The forward and extended flows
agree on nonnegative times. This provides local formulas at every phase
in terms of a strictly positive time, where smooth dependence is available.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Function Filter Topology

structure FullLine (m b : ℝ) (p : State) (k T r : ℝ) (w : State) (f g : ℝ → State) : Prop where
  fp : Periodic f T
  gp : ∀ t, g (t+T) = r • g t
  fwd : ∀ t, 0 ≤ t → f t = flow b m p (k*t)
  lift : ∀ t, 0 ≤ t → g t = transfer b m p (k*t) w
  df : ∀ t, HasDerivAt f (k • field m b (f t)) t
  dg : ∀ t, HasDerivAt g (k • minor b (f t).1 (g t)) t
  pos : ∀ t, 0 < (g t).1
  hr : 0 < r

theorem FullLine.shift {m b k T r : ℝ} {p w : State} {f g : ℝ → State}
    (h : FullLine m b p k T r w f g) (u : ℝ) (n : ℕ) (hu : 0 ≤ u+n*T) :
    f u = flow b m p (k*(u+n*T)) ∧ g u = (r^n)⁻¹ • transfer b m p (k*(u+n*T)) w := by
  have jump (j : ℕ) : g (u+j*T) = r^j • g u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h.gp,ih,pow_succ',mul_smul]
  rw [← h.fwd _ hu,← h.lift _ hu,h.fp.nat_mul n u,jump,inv_smul_smul₀ (pow_ne_zero n h.hr.ne')]
  exact ⟨rfl,rfl⟩

private theorem extend_physical {m b T : ℝ} {f : ℝ → State} (hf : Forward m b f)
    (ht : 0 < T) (he : f T = f 0) :
    ∃ F : ℝ → State, Periodic F T ∧ (∀ t, 0 ≤ t → F t = f t) ∧
      ∀ t, HasDerivAt F (field m b (F t)) t := by
  have per : ∀ t, 0 ≤ t → f (t+T) = f t :=
    (hf.shift ht.le).eq_on hf (by simpa using he)
  have jump (t : ℝ) (hs : 0 ≤ t) (k : ℕ) : f (t+k*T) = f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,per _ (by positivity),ih]
  have ex (t : ℝ) : ∃ n : ℕ, 0 < t+n*T := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    exact ⟨n,by linarith only [(div_lt_iff₀ ht).mp hn]⟩
  choose n hn using ex
  let F := fun t => f (t+n t*T)
  have val (t : ℝ) (k : ℕ) (hs : 0 < t+k*T) : F t = f (t+k*T) := by
    unfold F
    rw [← jump _ (hn t).le k,← jump _ hs.le (n t),add_right_comm]
  refine ⟨F,?_,fun t hs => jump t hs (n t),?_⟩
  · intro t
    rw [val (t+T) (n t) (by linarith only [hn t,ht]),add_right_comm,per _ (hn t).le]
  intro t
  apply ((hf _ (hn t).le).comp_add_const t (n t*T)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun u : ℝ => u+n t*T) t := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (hn t))] with u hu
  exact val u (n t) hu

/-- The coefficient on negative times comes from the periodic extension.
On the positive half-line it gives exactly the forward transfer map. -/
private theorem extend_transfer {m b : ℝ} {p w : State} {F : ℝ → State}
    (hf : Forward m b (flow b m p)) (he : ∀ t, 0 ≤ t → F t = flow b m p t)
    (hc : Continuous (fun u => (F u).1)) (s : ℝ) (hs : 0 ≤ s) :
    transition b (fun u => (F u).1) s w = transfer b m p s w := by
  apply minor_eqOn (T := s) hc (g := fun u => transfer b m p u w)
    (fun t _ => transition_deriv b hc w t) _
    ((transition_zero b hc w).trans (transfer_zero hf w).symm) (right_mem_Icc.mpr hs)
  intro t ht
  rw [he t ht.1]
  exact transfer_deriv hf w ht.1

#print axioms FullLine.shift

theorem full_line {m b k T r : ℝ} {p w : State} (hm : 1 < m) (hb : 0 < b)
    (hb' : b < 1) (hp : Positive m b p) (hk : 0 < k) (ht : 0 < T)
    (he : flow b m p (k*T) = p) (hr : 0 < r) (hw : Perron.Pos w)
    (hw' : transfer b m p (k*T) w = r • w) :
    ∃ f g : ℝ → State, FullLine m b p k T r w f g := by
  have hT := mul_pos hk ht
  obtain ⟨hf,h₀⟩ := flow_exists hm hb hb' hp
  obtain ⟨F,pF,eF,dF⟩ := extend_physical hf hT (he.trans h₀.symm)
  let X : Path := fun t => (F t).1
  have posX (t : ℝ) : 0 < X t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/(k*T))
    have hu : 0 ≤ t+n*(k*T) := by linarith only [(div_lt_iff₀ hT).mp hn]
    unfold X
    rw [← pF.nat_mul n t,eF _ hu]
    exact (hf.positive hb hb' (h₀.symm ▸ hp) _ hu).1
  have per : Periodic X (k*T) := fun t => congrArg Prod.fst (pF t)
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun t => (dF t).continuousAt.fst
  let G : ℝ → State := fun t => transition b X t w
  have dG (t : ℝ) : HasDerivAt G (minor b (X t) (G t)) t := transition_deriv b hc w t
  have eG (t : ℝ) (h : 0 ≤ t) : G t = transfer b m p t w := extend_transfer hf eF hc t h
  have hG : G 0 = w := transition_zero b hc w
  have ret : G (k*T) = r • G 0 := by rw [eG _ hT.le,hG,hw']
  obtain ⟨posG,pG⟩ := FloquetPower.extend hb hb' posX hc hT per hr G dG
    (by rw [hG]; exact hw.nonneg) (by rw [hG]; exact hw.ne_zero) ret
  refine ⟨fun t => F (k*t),fun t => G (k*t),?_,?_,
    fun t hy => eF _ (mul_nonneg hk.le hy),fun t hy => eG _ (mul_nonneg hk.le hy),?_,?_,
    fun t => (posG (k*t)).1,hr⟩
  · intro t
    change F (k*(t+T)) = F (k*t)
    rw [mul_add,pF]
  · intro t
    rw [mul_add,pG]
  · intro t
    apply ((dF (k*t)).scomp t ((hasDerivAt_id' t).const_mul k)).congr_deriv
    rw [mul_one]
  intro t
  apply ((dG (k*t)).scomp t ((hasDerivAt_id' t).const_mul k)).congr_deriv
  rw [mul_one]

#print axioms full_line
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
