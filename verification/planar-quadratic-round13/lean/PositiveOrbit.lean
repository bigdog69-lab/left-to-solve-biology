import PositiveClock

/-!
The Liénard coordinate change as an embedding on sets of isolated orbits.
The map (x,y) ↦ (x,(x²+b)/(p*x-r)-y) is an involution. Its time scaling
and the inverse time scaling are handled explicitly by removeClock.
-/

namespace Chemical.Positive
open QuadraticODE Set Function Filter Trace
open scoped Topology
noncomputable section

def lienard (f g : ℝ → ℝ) (z : Point) : Point := (z.2, -g z.1 - f z.1 * z.2)

/-- Isolated closed orbits of the unscaled Liénard ODE on its natural open strip.
Only other closed orbits within the strip are relevant to isolation. -/
def stripCycles (r : ℝ) (f g : ℝ → ℝ) : Set (Set Point) :=
  {Γ | closedOrbit (lienard f g) Γ ∧ (∀ z ∈ Γ, r < z.1) ∧
    ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
      ∀ Γ', closedOrbit (lienard f g) Γ' → (∀ z ∈ Γ', r < z.1) →
        (Γ' ∩ U).Nonempty → Γ' = Γ}

def chart (p r b : ℝ) (z : Point) : Point := (z.1, (z.1^2+b)/(p*z.1-r)-z.2)
def newF (p r b : ℝ) (E : ℝ → ℝ) (x : ℝ) := damp p r b E x / (p*x-r)^2
def newG (p r b : ℝ) (D E : ℝ → ℝ) (x : ℝ) := restore p r b D E x / (p*x-r)^2

private theorem invol (p r b : ℝ) : Involutive (chart p r b) := by
  intro z
  simp [chart]

private theorem changeBoth {z : ℝ → Point} {t : ℝ} {X Y : ℝ}
    (hz : HasDerivAt z (X,Y) t) {p r b : ℝ} (hp : 0 < p*(z t).1-r) :
    HasDerivAt (chart p r b ∘ z)
      (X, ((2*(z t).1*X)*(p*(z t).1-r)-((z t).1^2+b)*(p*X))/(p*(z t).1-r)^2-Y) t := by
  have h₁ : HasDerivAt (fun u => (z u).1) X t := by
    simpa using hz.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun u => (z u).2) Y t := by
    simpa using hz.hasFDerivAt.snd.hasDerivAt
  have hA := (h₁.const_mul p).sub_const r
  have hB := (h₁.fun_pow 2).add_const b
  have h := h₁.prodMk ((hB.fun_div hA hp.ne').fun_sub h₂)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_def, chart] using h

variable {p r b : ℝ} {D E : ℝ → ℝ}

private theorem forwardDiff {z : ℝ → Point} {t : ℝ}
    (hz : HasDerivAt z (affineY p r b D E (z t)) t) (hp : 0 < p*(z t).1-r) :
    HasDerivAt (chart p r b ∘ z) ((p*(z t).1-r) •
      lienard (newF p r b E) (newG p r b D E) ((chart p r b ∘ z) t)) t := by
  unfold affineY at hz
  convert changeBoth (b:=b) hz hp using 1
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, lienard,
    newF, newG, Function.comp_apply, chart, damp, restore] <;> field_simp; ring

private theorem backwardDiff {z : ℝ → Point} {t : ℝ}
    (hz : HasDerivAt z (lienard (newF p r b E) (newG p r b D E) (z t)) t)
    (hp : 0 < p*(z t).1-r) :
    HasDerivAt (chart p r b ∘ z) ((p*(z t).1-r)⁻¹ •
      affineY p r b D E ((chart p r b ∘ z) t)) t := by
  unfold lienard at hz
  convert changeBoth (b:=b) hz hp using 1
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, affineY,
    newF, newG, Function.comp_apply, chart, damp, restore] <;> field_simp <;> ring

private theorem forward {Γ : Set Point}
    (hz : closedOrbit (affineY p r b D E) Γ) (hA : ∀ z ∈ Γ, 0 < p*z.1-r) :
    closedOrbit (lienard (newF p r b E) (newG p r b D E)) (chart p r b '' Γ) := by
  obtain ⟨z,hd,⟨s,t,hst⟩,⟨T,hT,per⟩,rfl⟩ := hz
  have ha (u : ℝ) := hA (z u) ⟨u,rfl⟩
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  rw [← range_comp]
  refine removeClock (A := fun u => p*(z u).1-r) ?_ ha (fun u => forwardDiff (hd u) (ha u))
    ⟨s,t,fun he => hst ((invol p r b).injective he)⟩ hT (per.comp _) ?_
  · exact (continuous_const.mul hc.fst).sub continuous_const
  · intro u
    simp only [per u]

private theorem backward {Γ : Set Point}
    (hz : closedOrbit (lienard (newF p r b E) (newG p r b D E)) Γ)
    (hA : ∀ z ∈ Γ, 0 < p*z.1-r) :
    closedOrbit (affineY p r b D E) (chart p r b '' Γ) := by
  obtain ⟨z,hd,⟨s,t,hst⟩,⟨T,hT,per⟩,rfl⟩ := hz
  have ha (u : ℝ) := hA (z u) ⟨u,rfl⟩
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  rw [← range_comp]
  refine removeClock (A := fun u => (p*(z u).1-r)⁻¹) ?_ (fun u => inv_pos.mpr (ha u))
    (fun u => backwardDiff (hd u) (ha u)) ⟨s,t,fun he => hst ((invol p r b).injective he)⟩
    hT (per.comp _) ?_
  · exact ((continuous_const.mul hc.fst).sub continuous_const).inv₀ (fun u => (ha u).ne')
  · intro u
    simp only [per u]

private theorem inStrip {Γ : Set Point}
    (hp : 0 < p) (hb : 0 ≤ b) (hz : closedOrbit (affineY p r b D E) Γ)
    (hpos : ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2) : ∀ z ∈ Γ, 0 < p*z.1-r := by
  obtain ⟨z,hd,_,⟨T,hT,per⟩,rfl⟩ := hz
  let x : ℝ → ℝ := fun t => (z t).1
  have hc : Continuous x := (continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)).fst
  have px : Periodic x T := per.comp Prod.fst
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  have low : ∀ t, x u ≤ x t := by
    intro t
    obtain ⟨s,hs,he⟩ := px.exists_mem_Ico₀ hT t
    rw [he]
    exact hu (Ico_subset_Icc_self hs)
  have hl : IsLocalMin x u := IsMinOn.isLocalMin (s := univ) (fun t _ => low t)
    Filter.univ_mem
  have dx : HasDerivAt x (x u^2+b - (p*x u-r)*(z u).2) u := by
    simpa [affineY,x] using (hd u).hasFDerivAt.fst.hasDerivAt
  have hz' := hl.hasDerivAt_eq_zero dx
  have pos : 0 < (p*x u-r)*(z u).2 :=
    by linarith only [hz',hb,sq_pos_of_pos (show 0 < x u from (hpos _ ⟨u,rfl⟩).1)]
  have h := pos_of_mul_pos_left pos (hpos _ ⟨u,rfl⟩).2.le
  rintro _ ⟨t,rfl⟩
  change 0 < p*x t-r
  linarith only [h,mul_le_mul_of_nonneg_left (low t) hp.le]

private theorem transfer {V W : Point → Point} {Γ : Set Point}
    (hz : closedOrbit V Γ) (heq : ∀ z ∈ Γ, V z = W z) : closedOrbit W Γ := by
  obtain ⟨z,hd,hn,hT,rfl⟩ := hz
  exact ⟨z,fun t => by rw [← heq _ ⟨t,rfl⟩]; exact hd t,hn,hT,rfl⟩

private theorem chartOpen {U : Set Point} (ho : IsOpen U) (p r b : ℝ) :
    IsOpen {z : Point | 0 < p*z.1-r ∧ chart p r b z ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hp,hU⟩
  have h₁ : ContinuousAt (fun z : Point => p*z.1-r) z :=
    (continuousAt_const.mul continuousAt_fst).sub continuousAt_const
  have h₂ : ContinuousAt (chart p r b) z :=
    continuousAt_fst.prodMk (((((continuousAt_fst.pow 2).add continuousAt_const).div
      h₁ hp.ne')).sub continuousAt_snd)
  exact inter_mem (h₁.eventually (lt_mem_nhds hp)) (h₂ (ho.mem_nhds hU))

theorem injectCycles {f g : ℝ → ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    (hf : ∀ x, r/p < x → newF p r b E x = f x)
    (hg : ∀ x, r/p < x → newG p r b D E x = g x) :
    (positiveCycles (affineY p r b D E)).encard ≤ (stripCycles (r/p) f g).encard := by
  have hT : ∀ z : Point, r/p < z.1 →
      lienard (newF p r b E) (newG p r b D E) z = lienard f g z := by
    intro z hz
    unfold lienard
    rw [hf _ hz,hg _ hz]
  apply Set.encard_le_encard_of_injOn (f := Set.image (chart p r b)) _
    (Set.image_injective.mpr (invol p r b).injective).injOn
  rintro Γ ⟨⟨hz,U,ho,hs,hu⟩,hpos⟩
  have ha := inStrip hp hb hz hpos
  have hr : ∀ z ∈ chart p r b '' Γ, r/p < z.1 := by
    rintro _ ⟨z,hz',rfl⟩
    exact (div_lt_iff₀ hp).mpr (by change r < z.1*p; linarith only [ha z hz'])
  refine ⟨transfer (forward hz ha) (fun z hz' => hT z (hr z hz')), hr,
    _, chartOpen ho p r b, ?_, ?_⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact ⟨ha z hz', by rw [invol p r b z]; exact hs hz'⟩
  · rintro Γ' hz' hr' ⟨z,hz₁,_,hz₂⟩
    have ha' : ∀ y ∈ Γ', 0 < p*y.1-r := by
      intro y hy
      linarith only [(div_lt_iff₀ hp).mp (hr' y hy)]
    have he := hu _ (backward (transfer hz' (fun z hz'' => (hT z (hr' z hz'')).symm)) ha')
      ⟨chart p r b z,mem_image_of_mem _ hz₁,hz₂⟩
    rw [← he, image_image]
    rw [show (fun z => chart p r b (chart p r b z)) = id from funext (invol p r b), image_id]

end
#print axioms injectCycles
end Chemical.Positive
