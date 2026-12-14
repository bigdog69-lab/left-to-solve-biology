import Omega
import Exclusion

/-!
# The section and its limit sets

Exclusion removes a full neighborhood of the equilibrium. A cycle in the
remaining omega-limit set forces attraction to that cycle whenever all cycles
have already been shown to attract.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

theorem section_positive {m b : ℝ} (hm : 1 < m) (hb : 0 < b) {p : ℝ × ℝ}
    (hp : p ∈ plane m b) : Positive m b (start p) := by
  have hx : m < p.1 := hp.1
  have ha : p.2 < b*m := hp.2
  have h0 : 0 < m := zero_lt_one.trans hm
  simp only [Positive,start,sub_zero]
  exact ⟨h0.trans hx,h0,sub_pos.mpr ((div_lt_iff₀ hb).mpr (by rwa [mul_comm]))⟩

theorem section_limit {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    {p : ℝ × ℝ} (hp : p ∈ plane m b) :
    ∃ (w : ℝ → State) (K : Set State), Forward m b w ∧ w 0 = start p ∧ IsCompact K ∧
      (∀ q ∈ K, Positive m b q) ∧ (m,0,0) ∉ K ∧
      (∀ q ∈ K, ∃ g : ℝ → State, g 0 = q ∧ (∀ t, g t ∈ K) ∧
        (∀ t, HasDerivAt g (field m b (g t)) t)) ∧
      K.Nonempty ∧
      (∀ q ∈ K, ∀ U : Set State, IsOpen U → q ∈ U → ∃ t : ℝ, 0 ≤ t ∧ w t ∈ U) := by
  let w := flow b m (start p)
  obtain ⟨hw,iw⟩ := flow_exists hm hb hb' (section_positive hm hb hp)
  have pos : Positive m b (w 0) := by rw [show w 0 = start p from iw]; exact section_positive hm hb hp
  obtain ⟨S,hS,hpS,hwS⟩ := hw.persistent hm hb hb' pos
  obtain ⟨δ,hd,sep⟩ := hw.separated hm hb hb' (by rw [iw]; rfl)
    (by rw [iw]; exact hp.1) (fun t ht => (hw.positive hb hb' pos t ht).1)
  let D := S ∩ {q : State | δ ≤ dist q (m,0,0)}
  have hD : IsCompact D :=
    hS.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨K,sub,compact,ne,visit,full⟩ := hw.omega hm hb hb' hD (fun q hq => hpS q hq.1)
    (fun t ht => ⟨hwS t ht,sep t ht⟩)
  refine ⟨w,K,hw,iw,compact,fun q hq => hpS q (sub hq).1,?_,full,ne,visit⟩
  intro he
  have bad : δ ≤ dist ((m,0,0) : State) (m,0,0) := (sub he).2
  exact hd.not_ge (by simpa only [dist_self] using bad)

/-- Only one cycle in each compact invariant limit set is needed.
Attraction and a single visit to an open neighborhood complete the argument. -/
theorem smith {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (pb : ∀ K : Set State, IsCompact K → (∀ p ∈ K, Positive m b p) → (m,0,0) ∉ K →
      (∀ p ∈ K, ∃ g : ℝ → State, g 0 = p ∧ (∀ t, g t ∈ K) ∧
        (∀ t, HasDerivAt g (field m b (g t)) t)) →
      K.Nonempty → ∃ c : Cycle m b, ∃ t, c.state t ∈ K)
    (attracts : ∀ c : Cycle m b, Attracts c) :
    ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
      Forward m b w ∧ w 0 = start p ∧ Tends w c := by
  intro p hp
  obtain ⟨w,K,hw,iw,compact,pos,away,full,ne,visit⟩ := section_limit hm hb hb' hp
  obtain ⟨c,s,hs⟩ := pb K compact pos away full ne
  obtain ⟨U,hU,hc,attracted⟩ := attracts c
  obtain ⟨T,hT,hTU⟩ := visit (c.state s) hs U hU (hc ⟨s,rfl⟩)
  have tail := attracted _ (hw.shift hT) (by simpa only [zero_add] using hTU)
  refine ⟨w,c,hw,iw,?_⟩
  intro V hV hv
  obtain ⟨u,hu⟩ := eventually_atTop.mp (tail V hV hv)
  apply eventually_atTop.mpr
  refine ⟨u+T,fun t ht => ?_⟩
  simpa only [sub_add_cancel] using hu (t-T) (le_sub_iff_add_le.mpr ht)

/-- A repeated state on a complete trajectory gives a genuine physical cycle
as soon as the first coordinate varies. -/
theorem cycle_of_repeat {m b : ℝ} {K : Set State} (hc : IsCompact K)
    (hp : ∀ p ∈ K, Positive m b p) (hb : 0 < b) (g : ℝ → State)
    (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t)
    (hn : ∃ u v, (g u).1 ≠ (g v).1) (rep : ∃ u v, u < v ∧ g u = g v) :
    ∃ c : Cycle m b, ∃ t, c.state t ∈ K := by
  obtain ⟨s,t,lt,eq⟩ := rep
  obtain ⟨_,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hc (field_lipschitz m b).locallyLipschitzOn
  have he : g (s+(t-s)) = g s := by rw [add_sub_cancel,eq]
  have pe := ODE_solution_unique_univ (v := fun _ => field m b) (s := fun _ => K)
    (f := fun u => g (u+(t-s))) (g := g) (fun _ => hL)
    (fun u => ⟨(dg _).comp_add_const u (t-s),hg _⟩) (fun u => ⟨dg u,hg u⟩) he
  let x := fun u => (g u).1
  let v := fun u => (g u).2.1
  let a := fun u => (g u).2.2
  have cyc : ScalarCycle m b b 1 (1-b) x v a := by
    refine ⟨?_,?_,⟨t-s,sub_pos.mpr lt,?_⟩,?_⟩
    · intro u
      obtain ⟨px,py,pz⟩ := hp _ (hg u)
      refine ⟨px,sub_pos.mp py,?_⟩
      rw [mul_comm]
      exact (div_lt_iff₀ hb).mp (sub_pos.mp pz)
    · intro u
      have d := (dg u).hasFDerivAt
      refine ⟨d.fst.hasDerivAt.congr_deriv ?_,d.snd.fst.hasDerivAt.congr_deriv ?_,
        d.snd.snd.hasDerivAt.congr_deriv ?_⟩
      · simp [field,x,v]
      · simp [field,a]
      · simp [field,x,v,a]
        ring
    · intro u
      have e : g (u+(t-s)) = g u := congrFun pe u
      simp only [x,v,a,e,and_self]
    · obtain ⟨u,w,neq⟩ := hn
      exact ⟨u,w,Or.inl neq⟩
  exact ⟨⟨x,v,a,cyc⟩,0,hg 0⟩

#print axioms smith
#print axioms cycle_of_repeat
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
