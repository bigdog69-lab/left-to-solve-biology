import FourCycles.PositiveDirections
import FourCycles.CycleIsolation
import FourCycles.PuncturedDisk
import FourCycles.Transit

/-!
# A common positive chart without perturbing the field

We adapt the normalization in Gerko's PositiveDirections,
OppositeChart and TwoCharts at revision 01071278. Two steps avoid
genericity assumptions. First, if the damping polynomial vanishes
identically, a horizontal return has P(x) P'(x) = x. All points
between an isolated periodic orbit and its equilibrium then return
to themselves, a contradiction. Second, an angular direction with
q = 1 can be exchanged directly for the oblique root -C/B.
-/
namespace Chemical
open FourCycles Perko Set Filter Confinement
open scoped Topology
noncomputable section
namespace WeakChart

private theorem identity {P : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ Ioc 0 b, 0 < P x ∧ DifferentiableAt ℝ P x ∧ deriv P x * P x = x)
    (hf : P b = b) {x : ℝ} (hx : x ∈ Ioc 0 b) : P x = x := by
  rcases hx.2.eq_or_lt with he | he
  · rwa [he]
  let U := fun t : ℝ => P t ^ 2 - t^2
  have hd (t : ℝ) (ht : t ∈ Icc x b) : HasDerivAt U 0 t := by
    obtain ⟨_,hp,hh⟩ := h t ⟨hx.1.trans_le ht.1,ht.2⟩
    refine ((hp.hasDerivAt.pow 2).sub ((hasDerivAt_id' t).pow 2)).congr_deriv ?_
    dsimp
    linarith only [hh]
  obtain ⟨t,_,hu⟩ := exists_hasDerivAt_eq_slope U (fun _ => 0) he
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr he.ne'))
  simp [U,hf] at hh
  nlinarith only [hh,(h x hx).1,hx.1]

theorem noDamping {c : Chart} (hB : c.B = 0) (hd : c.d = 0) (hg : c.g = 0)
    {m : Plane} (hm : m ∈ c.field.marks) : False := by
  obtain ⟨Γ,hΓ,he,hs⟩ := hm
  obtain ⟨⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩,U,hU,hsub,hiso⟩ :=
    (c.field.mem_cycles_iff_pointIsolated Γ).mp hΓ
  let L : Loop c.field := ⟨z,hz,hne,T,hT,hp⟩
  have ho : c.field.PeriodicOrbit (range L.z) := ⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩
  have ht : c.field.T (1,0) = 0 := by simp [Field.T,Field.quad,Poly.quad,Poly.eval,Chart.field]
  obtain ⟨r⟩ := NestAnnulus.radius L ht he hs
  have hits := disk_return ho hs he ht r.pos r.hit
  let P := rayReturn c.field m
  have pf : P r.r = r.r := periodic_fixed ho hs he ht r.pos r.hit
  have all (x : ℝ) (hx : x ∈ Ioc 0 r.r) : P x = x := by
    refine identity (P := P) ?_ pf hx
    intro u hu
    have h := hits u hu
    obtain ⟨S,hS,g,ha,hb,hsln,hno⟩ := h.hit
    obtain ⟨hana,_,hder⟩ := rayReturn_arc he hu.1 h.pos' h.start h.stop hS ha hb hsln hno
    refine ⟨h.pos',hana.differentiableAt,?_⟩
    have hch : g 0 ∈ Chart.frame.chords L := ha ▸ (r.interval u hu.1.le).mpr hu.2
    have hy (t : ℝ) (ht' : t ∈ Icc 0 S) : (g t).2 ≠ 0 := by
      obtain ⟨l,_,heq,_⟩ := (Chart.frame.arc_chords_iff ht L hsln ht').mpr hch
      rw [Chart.height,Chart.height] at heq
      exact heq ▸ Chart.y_ne_zero L l
    let W := fun t => (1+2*c.q) * Real.log (g t).2
    have hw (t : ℝ) (ht' : t ∈ Icc 0 S) :
        HasDerivAt W (c.field.trace (g t)) t := by
      have hyt := hy t ht'
      have hvel : HasDerivAt (fun r => (g r).2) (c.field.eval (g t)).2 t := (hsln t ht').snd
      refine ((hvel.log hyt).const_mul _).congr_deriv ?_
      simp [Field.trace, Field.eval, Poly.eval, Poly.dx, Poly.dy, Chart.field, hB, hd, hg]
      field_simp
      ring
    have hc : ContinuousOn (fun t => c.field.trace (g t)) (Icc 0 S) := by
      have hG : ContinuousOn g (Icc 0 S) :=
        fun t htm => (hsln t htm).continuousAt.continuousWithinAt
      have hC : Continuous c.field.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
      exact hC.comp_continuousOn hG
    have hz' : (∫ t in 0..S, c.field.trace (g t)) = 0 := by
      rw [← uIcc_of_le hS.le] at hw hc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hw hc.intervalIntegrable]
      simp [W,ha,hb]
    have eq (x : ℝ) : (c.field.eval (launch m x)).2 = x * m.2 := by
      have heq := congrArg Prod.snd he
      simp [Chart.field, Field.eval, Poly.eval] at heq
      simp [Chart.field, Field.eval, Poly.eval]
      linear_combination heq
    have ne := h.start
    rw [eq] at ne
    rw [hz', Real.exp_zero, one_mul, ha, hb, eq, eq, ← mul_assoc] at hder
    exact mul_right_cancel₀ (right_ne_zero_of_mul ne) hder
  have near : ∀ᶠ x in 𝓝[<] r.r, launch m x ∈ U :=
    ((launch_analytic m).continuous.continuousAt.eventually
      (hU.mem_nhds (hsub r.hit))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hxu,hx⟩ := (near.and (Ioo_mem_nhdsLT r.pos)).exists
  have hx' : x ∈ Ioc 0 r.r := ⟨hx.1,hx.2.le⟩
  have hh := (hits x hx').hit
  rw [show rayReturn c.field m x = x from all x hx'] at hh
  obtain ⟨Λ,hΛ,hi⟩ := hh.periodic ⟨x,hx.1,rfl⟩
  have hmem : launch m x ∈ Λ := (show launch m x ∈ Λ ∩ markRay m by rw [hi]; rfl).1
  have heq : Λ = range L.z := hiso Λ hΛ ⟨_,hmem,hxu⟩
  exact hx.2.ne (NestAnnulus.unique_hit L ht he hs hx.1 r.pos (heq ▸ hmem) r.hit)

theorem two_roots {c : Chart} (hq : 0 < c.q)
    {a b : Plane} (ha : a ∈ c.field.marks) (hb : b ∈ c.field.marks)
    (hn : a ≠ b) : Nonempty c.Roots := by
  have hab := Chart.opposite ha hb hn
  obtain ⟨u, hu, eu⟩ := Chart.mark_root ha
  obtain ⟨v, hv, ev⟩ := Chart.mark_root hb
  have huv : u*v < 0 := neg_of_mul_pos_left
    (by rw [mul_mul_mul_comm]; exact mul_pos hu hv) hab.le
  obtain ⟨r,s,hr,hs,he,hf⟩ : ∃ r s : ℝ, 0 < r ∧ s < 0 ∧
      c.B*r^2 + c.d*r - (1+2*c.q)*c.g = 0 ∧ c.B*s^2 + c.d*s - (1+2*c.q)*c.g = 0 := by
    rcases mul_neg_iff.mp huv with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · exact ⟨u,v,hu',hv',eu,ev⟩
    · exact ⟨v,u,hv',hu',ev,eu⟩
  have hdiff : r - s ≠ 0 := by linarith
  have hsum : c.B*(r+s) + c.d = 0 :=
    (mul_eq_zero.mp (show (r-s)*(c.B*(r+s) + c.d) = 0 by
      linear_combination he - hf)).resolve_left hdiff
  have hprod : (1+2*c.q)*c.g = c.B*(-s)*r := by linear_combination r*hsum - he
  have hB : c.B ≠ 0 := by
    intro h
    rw [h] at hsum hprod
    have hd : c.d = 0 := by simpa using hsum
    have hg : c.g = 0 := (mul_eq_zero.mp (by simpa only [zero_mul] using hprod)).resolve_left
      (show 1+2*c.q ≠ 0 by linarith)
    exact noDamping h hd hg ha
  exact ⟨⟨r,-s,hr,neg_pos.mpr hs,hB,by linarith only [hsum],hprod⟩⟩

theorem positive_saddle (F : FourCycles.Field) {a b : Plane}
    (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hne : a ≠ b) (hp : F.positiveDefinite) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) ∧ 0 < c.q ∧ c.q < 1 ∧ c.C < 0 := by
  obtain ⟨c, ⟨e⟩⟩ := Horizontal.scalar_exists F ha hb hne
  obtain ⟨hq,hC⟩ := c.positive_coefficients (e.positiveDefinite hp)
  rcases lt_or_ge c.q 1 with hl | hu
  · exact ⟨c, ⟨e⟩, hq, hl, hC⟩
  obtain ⟨r,hr,hd⟩ : ∃ r, c.angularRoot r ∧ 0 < r * c.D r := by
    rcases hu.eq_or_lt with he|he
    · obtain ⟨w⟩ := two_roots hq (e.toConjugacy.mark ha) (e.toConjugacy.mark hb)
        (e.map.injective.ne hne)
      have hB := w.B_ne
      let r := -c.C / c.B
      have hr : r * c.B = -c.C := div_mul_cancel₀ _ hB
      refine ⟨r,?_,?_⟩
      · unfold Chart.angularRoot
        rw [← he]
        linarith only [hr]
      · simpa [Chart.D, ← he, hr] using (neg_pos.mpr hC)
    · exact c.saddle_of_large he hC
  obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
  let f := e.trans (c.obliqueChange hr hnz)
  exact ⟨c.oblique r, ⟨f⟩, h₁,h₂, ((c.oblique r).positive_coefficients (f.positiveDefinite hp)).2⟩

theorem larger_saddle (F : FourCycles.Field) {a b : Plane}
    (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hne : a ≠ b) (hp : F.positiveDefinite) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) ∧ 0 < c.q ∧ c.q < 1 ∧ c.score ≤ 0 := by
  obtain ⟨c,⟨e⟩,hq,hk,hC⟩ := positive_saddle F ha hb hne hp
  rcases le_or_gt c.score 0 with hn | hu
  · exact ⟨c,⟨e⟩,hq,hk,hn⟩
  have hprod : 0 < (1+2*c.q)^2 * c.gap := by
    linarith only [c.score_gap, sq_nonneg c.B, hu]
  have hg := pos_of_mul_pos_right hprod (sq_nonneg _)
  obtain ⟨r,hr,hd⟩ := c.other_root hg (mul_neg_of_pos_of_neg (sub_pos.mpr hk) hC)
  obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
  exact ⟨c.oblique r, ⟨e.trans (c.obliqueChange hr hnz)⟩, h₁,h₂, (c.switch_score hq hk hr hd hu).le⟩

end WeakChart

theorem weak_chart {F : FourCycles.Field} {a b : Plane}
    (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hne : a ≠ b) (hp : F.positiveDefinite) :
    ∃ (p : Params) (e : FourCycles.Conjugacy F p.field),
      0 < p.q ∧ p.q < 1 ∧ 0 < p.A ∧ p.θ ≤ 0 ∧ (e.map a).2 * (e.map b).2 < 0 := by
  obtain ⟨c,⟨e⟩,hq,hk,hsc⟩ := WeakChart.larger_saddle F ha hb hne hp
  have ha' := e.toConjugacy.mark ha
  have hb' := e.toConjugacy.mark hb
  have hn := e.map.injective.ne hne
  obtain ⟨w⟩ := WeakChart.two_roots hq ha' hb' hn
  refine ⟨w.params, e.toConjugacy.trans w.change, hq, hk, div_pos w.hr w.hs,
    w.theta_nonpos hq hk hsc, ?_⟩
  change (w.change.map (e.map a)).2 * (w.change.map (e.map b)).2 < 0
  rw [w.ordinate, w.ordinate, div_mul_div_comm]
  exact div_neg_of_neg_of_pos (Chart.opposite ha' hb' hn) (mul_pos w.hs w.hs)

end
end Chemical
