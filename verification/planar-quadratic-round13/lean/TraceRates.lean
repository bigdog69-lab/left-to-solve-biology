import ThreeSharp

/-!
# A single effective parameter for arbitrary rate changes

Write A,B,C for the new rates divided by the reference rates, in order of
sources 2X, X+Y, and either Y or ∅. The only effective ratio is B/A.
An entire half-line has no positive periodic orbit, and a nonempty interval
immediately below its endpoint has a positive isolated cycle.
-/
namespace Chemical.Three.Rates
open FourCycles Trace Filter Set
open scoped Topology
noncomputable section

def multiplier (a b a' b' : Reaction) := (b'.rate/b.rate)/(a'.rate/a.rate)

theorem multiplier_pos (a b a' b' : Reaction) : 0 < multiplier a b a' b' :=
  div_pos (div_pos b'.pos b.pos) (div_pos a'.pos a.pos)

/-- Coefficient identity for the three monomials. -/
theorem gauge {a b u a' b' u' : Reaction}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .y ∨ u.src = .empty)
    (he : skeleton [a',b',u'] = skeleton [a,b,u]) :
    ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ ∀ x y : ℝ,
      flow [a',b',u'] (x,y) =
      T • flow [a,b,u] (α*x,α*multiplier a b a' b'*y) := by
  simp only [skeleton,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at he
  obtain ⟨⟨ha',hda⟩,⟨hb',hdb⟩,hu',hdu⟩ := he
  let A := a'.rate/a.rate
  let B := b'.rate/b.rate
  let C := u'.rate/u.rate
  let l := B/A
  have hA := div_pos a'.pos a.pos
  have hB := div_pos b'.pos b.pos
  have hC := div_pos u'.pos u.pos
  change 0 < A at hA
  change 0 < B at hB
  change 0 < C at hC
  have eqA : a'.rate = A*a.rate := (div_mul_cancel₀ _ a.pos.ne').symm
  have eqB : b'.rate = B*b.rate := (div_mul_cancel₀ _ b.pos.ne').symm
  have eqC : u'.rate = C*u.rate := (div_mul_cancel₀ _ u.pos.ne').symm
  obtain ⟨α,hα,hT⟩ : ∃ α : ℝ, 0 < α ∧
      ((u.src = .y ∧ C = A/α^2*(α*l)) ∨ (u.src = .empty ∧ C = A/α^2)) := by
    rcases hu with hu|hu
    · refine ⟨B/C,by positivity,Or.inl ⟨hu,?_⟩⟩
      unfold l
      field_simp
    · refine ⟨Real.sqrt (A/C),by positivity,Or.inr ⟨hu,?_⟩⟩
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  refine ⟨α,A/α^2,hα,by positivity,?_⟩
  intro x y
  have ec : term a' (x,y) = (A/α^2) • term a (α*x,α*l*y) := by
    apply Prod.ext <;> simp only [term,ha',ha,counts,hda,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,eqA] <;>
      field_simp
  have ed : term b' (x,y) = (A/α^2) • term b (α*x,α*l*y) := by
    apply Prod.ext <;> simp only [term,hb',hb,counts,hdb,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,eqB,l] <;>
      field_simp
  have ee : term u' (x,y) = (A/α^2) • term u (α*x,α*l*y) := by
    rcases hT with ⟨hu,hc⟩|⟨hu,hc⟩ <;> apply Prod.ext <;>
      simp only [term,hu',hu,counts,hdu,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,eqC,hc] <;> ring
  simp only [flow,ec,ed,ee,smul_add,add_zero]
  rfl

/-- Multiply the second component only, in normalized coordinates. -/
def stretch (g : Plane → Plane) (l : ℝ) (z : Plane) := ((g z).1,l*(g z).2)

theorem rescale {a b u a' b' u' : Reaction} {g : Plane → Plane} {x y k : ℝ}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .y ∨ u.src = .empty)
    (he : skeleton [a',b',u'] = skeleton [a,b,u])
    (h : Scale [a,b,u] g x y k) :
    ∃ X Y K, Scale [a',b',u'] (stretch g (multiplier a b a' b')) X Y K := by
  obtain ⟨α,T,hα,hT,hg⟩ := gauge ha hb hu he
  let l := multiplier a b a' b'
  have hl : 0 < l := multiplier_pos a b a' b'
  refine ⟨x/α,y/(α*l),k*T*α,div_pos h.hx hα,div_pos h.hy (mul_pos hα hl),
    mul_pos (mul_pos h.hk hT) hα,?_⟩
  intro z
  rw [hg]
  have ex : α*(x/α*z.1) = x*z.1 := by field_simp
  have ey : α*l*(y/(α*l)*z.2) = y*z.2 := by field_simp
  rw [ex,ey,h.rel]
  apply Prod.ext <;> simp only [stretch,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp
  ring

theorem stretch9 (c d e l : ℝ) : stretch (sys9 c d e) l = sys9 c (l*d) (l*e) := by
  funext z
  apply Prod.ext <;> simp only [stretch,sys9,affineY]
  ring

theorem stretch10 (c d e l : ℝ) : stretch (sys10 c d e) l = sys10 c (l*d) (l*e) := by
  funext z
  apply Prod.ext <;> simp only [stretch,sys10,affineY]
  ring

theorem det9_pos {c d e l : ℝ} (h : 0 < det9 c d e) (hl : 0 < l) :
    0 < det9 c (l*d) (l*e) := by
  rw [show det9 c (l*d) (l*e) = l*det9 c d e by unfold det9; ring]
  exact mul_pos hl h

theorem det10_pos {c d e l : ℝ} (h : 0 < det10 c d e) (hl : 0 < l) :
    0 < det10 c (l*d) (l*e) := by
  rw [show det10 c (l*d) (l*e) = l*det10 c d e by unfold det10; ring]
  exact mul_pos hl h

def Near (g : Plane → Plane) (L : ℝ) :=
  ∀ᶠ ℓ in 𝓝[<] L, ∀ (rs : List Reaction) (x y k : ℝ), Scale rs (stretch g ℓ) x y k →
    (positiveCycles (flow rs)).Nonempty

private theorem near {L q R : ℝ} {p : Trace.Params} {F : Plane → Plane}
    (hL' : 0 < L) (hq : 0 < q) (hR : 0 < R) (hδ : 0 < p.δ) (hN : 0 < p.N)
    (he : ∀ z, ((F (chart 1 1 q R z)).1, R*(F (chart 1 1 q R z)).1-q*L*(F (chart 1 1 q R z)).2) = p.field z) :
    Near F L := by
  have hC : Continuous (chart 1 1 q R) := by unfold chart; fun_prop
  have hp : ∀ᶠ z in 𝓝 (0:Plane), 0 < (chart 1 1 q R z).1 ∧ 0 < (chart 1 1 q R z).2 :=
    (continuousAt_const.eventually_lt hC.fst.continuousAt (by simp [chart])).and
    (continuousAt_const.eventually_lt hC.snd.continuousAt (by simp [chart]))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hp
  have ht : Tendsto (fun ℓ => ℓ/L) (𝓝[<] L) (𝓝[<] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : ContinuousAt (fun ℓ => ℓ/L) L := by fun_prop
      simpa [hL'.ne'] using (hh.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] L ≤ 𝓝 L))
    · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      exact (div_lt_one hL').mpr hℓ
  unfold Near
  filter_upwards [ht.eventually (p.bifurcate R hδ hN hR hε)] with ℓ hc
  obtain ⟨Γ,hΓ,_,hsub⟩ := hc
  intro rs x y k hs
  have rel : ∀ z, flow rs (chart x y q R z) =
      k • linear x y q R ((p.family R (ℓ/L)).eval z) := by
    intro z
    have aux : chart x y q R z = (x*(chart 1 1 q R z).1,y*(chart 1 1 q R z).2) := by simp [chart]
    rw [aux,hs.rel,Trace.Params.family_eval,← he]
    apply Prod.ext <;> simp only [stretch,linear,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp
    ring
  exact Trace.transport hs.hx hs.hy hq hs.hk rel hΓ (fun z hz => hb (hsub hz))

theorem near9 {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hR : 0 < 1-c)
    (hdet : 0 < det9 c d e) : Near (sys9 c d e) ((1-c)/d) := by
  have hL := div_pos hR hd
  refine near (p := par9 c d e ((1-c)/d)) hL zero_lt_one hR (mul_pos hL hdet) ?_ ?_
  · simp only [Trace.Params.N,par9]
    positivity
  intro z
  apply Prod.ext <;> simp only [Trace.Params.field,Trace.Params.U,Trace.Params.V,par9,det9,
    sys9,affineY,chart] <;> field_simp <;> ring

theorem near10 {c d e : ℝ} (hc : 0 < c) (he : 0 < e) (hR : 0 < 1-c)
    (hdet : 0 < det10 c d e) : Near (sys10 c d e) ((1-c)/e) := by
  have hL := div_pos hR he
  have hq : 0 < 1+c := by positivity
  refine near (p := par10 c d e ((1-c)/e)) hL hq hR (mul_pos (by positivity) hdet) ?_ ?_
  · simp only [Trace.Params.N,par10]
    positivity
  intro z
  apply Prod.ext <;> simp only [Trace.Params.field,Trace.Params.U,Trace.Params.V,par10,det10,
    sys10,affineY,chart] <;> field_simp <;> ring

/-- Sharp upper endpoint of the effective ratios at which any positive
periodic orbit can occur. In a one-sided neighbourhood below the endpoint
there is an isolated cycle for *every* choice of rates with that ratio. -/
def Sharp (a b u : Reaction) (L : ℝ) :=
  (∀ a' b' u', skeleton [a',b',u'] = skeleton [a,b,u] →
    L ≤ multiplier a b a' b' → ¬ Trace.Orbit (flow [a',b',u'])) ∧
  (∀ᶠ ℓ in 𝓝[<] L, ∀ a' b' u', skeleton [a',b',u'] = skeleton [a,b,u] →
    multiplier a b a' b' = ℓ → (positiveCycles (flow [a',b',u'])).Nonempty)

private theorem sharp {a b u : Reaction} {F : Plane → Plane} {x y k L : ℝ}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .y ∨ u.src = .empty)
    (h : Scale [a,b,u] F x y k) (hn : Near F L)
    (hnone : ∀ ℓ, 0 < ℓ → L ≤ ℓ → ¬ Trace.Orbit (stretch F ℓ)) : Sharp a b u L := by
  constructor
  · intro a' b' u' hs hl ho
    obtain ⟨X,Y,K,hg⟩ := rescale ha hb hu hs h
    exact hnone _ (multiplier_pos a b a' b') hl (hg.orbit ho)
  unfold Near at hn
  filter_upwards [hn] with ℓ hh
  intro a' b' u' hs he
  obtain ⟨X,Y,K,hg⟩ := rescale ha hb hu hs h
  rw [he] at hg
  exact hh _ _ _ _ hg

theorem sharp9 {a b u : Reaction} {c d e x y k : ℝ}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .y)
    (h : Scale [a,b,u] (sys9 c d e) x y k)
    (hc : 0 ≤ c) (hd : 0 < d) (hR : 0 < 1-c)
    (hdet : 0 < det9 c d e) (hi : 0 < c → e ≤ 0) : Sharp a b u ((1-c)/d) := by
  refine sharp ha hb (Or.inl hu) h (near9 hc hd hR hdet) ?_
  intro ℓ hl hL ho
  rw [stretch9] at ho
  have H := necessary9 hc (mul_pos hl hd).le (det9_pos hdet hl)
    (fun hc' => mul_nonpos_of_nonneg_of_nonpos hl.le (hi hc')) ho
  linarith only [(div_le_iff₀ hd).mp hL,H.2]

theorem sharp10 {a b u : Reaction} {c d e x y k : ℝ}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .empty)
    (h : Scale [a,b,u] (sys10 c d e) x y k)
    (hc : 0 < c) (hd : 0 ≤ d) (hed : d ≤ e) (he : 0 < e) (hR : 0 < 1-c)
    (hdet : 0 < det10 c d e) : Sharp a b u ((1-c)/e) := by
  refine sharp ha hb (Or.inr hu) h (near10 hc he hR hdet) ?_
  intro ℓ hl hL ho
  rw [stretch10] at ho
  have H := necessary10 hc.le (mul_nonneg hl.le hd)
    (mul_le_mul_of_nonneg_left hed hl.le) (det10_pos hdet hl) ho
  linarith only [(div_le_iff₀ he).mp hL,H.2.2]
