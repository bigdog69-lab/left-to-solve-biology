import ThreeFlux
import WeakPersistence

/-!
# A weighted return argument in a strip

This is the horizontal flux argument of ThreeFlux restricted to 0 < y < R.
Gerko's chord confinement lets us use weights that vanish at y = R.
-/

namespace Chemical.Nests
open Set Filter FourCycles Confinement Chemical.Three
open scoped Topology
noncomputable section

private theorem flat {P w W : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ x, 0 ≤ x → HasDerivAt W (w x) x)
    (hw : ∀ x, 0 < x → 0 < w x)
    (hp : ∀ x ∈ Ioc 0 b, 0 < P x ∧ DifferentiableAt ℝ P x ∧
      w x ≤ w (P x) * deriv P x)
    (hf : P b = b) : ∀ x ∈ Ioc 0 b, P x = x := by
  have hm : StrictMonoOn W (Ici 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := w) (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · simpa using hw
  let D := fun x => W (P x) - W x
  have hD (x : ℝ) (hx : x ∈ Ioc 0 b) :
      HasDerivAt D (w (P x) * deriv P x - w x) x :=
    ((hd _ (hp x hx).1.le).comp x (hp x hx).2.1.hasDerivAt).sub (hd x hx.1.le)
  have hmono : MonotoneOn D (Ioc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => w (P x) * deriv P x - w x)
      (convex_Ioc _ _) (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hp x (interior_subset hx)).2.2)
  intro x hx
  have hup : D x ≤ 0 := by simpa [D,hf] using hmono hx ⟨hb,le_rfl⟩ hx.2
  have hlo : 0 ≤ D x := by
    have lim : Tendsto (fun y => W 0 - W y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := W 0)).sub
        ((hd 0 le_rfl).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    apply le_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
    have hmem : y ∈ Ioc 0 b := ⟨hy.1,hy.2.trans hx.2⟩
    exact le_trans (sub_le_sub_right (hm (show 0 ∈ Ici (0:ℝ) from le_refl (0:ℝ))
      (hp y hmem).1.le (hp y hmem).1).le (W y)) (hmono hmem hx hy.2)
  exact hm.injOn (hp x hx).1.le hx.1.le (sub_eq_zero.mp (le_antisymm hup hlo))


/-- A weight that grows sufficiently slowly on the strip excludes any
isolated cycle in it around m, including cycles of higher multiplicity. -/
theorem stripExclusion {F : FourCycles.Field} {m : Plane} {R : ℝ}
    (hxx : F.Y.xx = 0) (hm : Pos m ∧ m.2 < R)
    {Γ : Orbit} (hc : Γ ∈ F.nest m) (hpos : ∀ z ∈ Γ, Pos z ∧ z.2 < R)
    (w : Plane → ℝ) (hw : ∀ p, Pos p ∧ p.2 < R → 0 < w p)
    (primitive : ∃ W : ℝ → ℝ, ∀ x, 0 ≤ x →
      HasDerivAt W (x / w (launch m x)) x)
    (bound : ∀ {z : ℝ → Plane} {T : ℝ}, 0 < T →
      F.ArcODE z 0 T → (∀ t ∈ Icc 0 T, Pos (z t) ∧ (z t).2 < R) →
      Real.log (w (z T)) - Real.log (w (z 0)) ≤ ∫ t in 0..T, F.trace (z t)) :
    False := by
  have hs := hc.2.2
  have hg := hc.2.1
  obtain ⟨⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩,U,hU,hsub,hiso⟩ :=
    (F.mem_cycles_iff_pointIsolated Γ).mp hc.1
  let L : Loop F := ⟨z,hz,hne,T,hT,hp⟩
  have ho : F.PeriodicOrbit (range L.z) := ⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩
  have ht : F.T (1,0) = 0 := by simp [Field.T,Field.quad,Poly.quad,Poly.eval,hxx]
  obtain ⟨r⟩ := NestAnnulus.radius L ht hg hs
  have hits := disk_return ho hs hg ht r.pos r.hit
  let P := rayReturn F m
  have pf : P r.r = r.r := periodic_fixed ho hs hg ht r.pos r.hit
  obtain ⟨W,hW⟩ := primitive
  have pl (x : ℝ) (hx : 0 < x) : 0 < w (launch m x) :=
    hw _ (by simpa [Pos] using And.intro (And.intro (add_pos hm.1.1 hx) hm.1.2) hm.2)
  have all : ∀ x ∈ Ioc 0 r.r, P x = x := by
    apply flat (w := fun x => x / w (launch m x)) r.pos hW
      (fun x hx => div_pos hx (pl x hx)) _ pf
    intro x hx
    have h := hits x hx
    obtain ⟨S,hS,g,ha,hb,hd,hno⟩ := h.hit
    obtain ⟨hana,_,hder⟩ := rayReturn_arc hg hx.1 h.pos' h.start h.stop hS ha hb hd hno
    refine ⟨h.pos',hana.differentiableAt,?_⟩
    have hch : g 0 ∈ Perko.Chart.frame.chords L := ha ▸ (r.interval x hx.1.le).mpr hx.2
    have hgood (t : ℝ) (ht' : t ∈ Icc 0 S) : Pos (g t) ∧ (g t).2 < R := by
      obtain ⟨u,v,he,_,hle,_⟩ := (Perko.Chart.frame.arc_chords_iff ht L hd ht').mpr hch
      rw [Perko.Chart.height,Perko.Chart.height] at he
      rw [NestAnnulus.abscissa,NestAnnulus.abscissa] at hle
      have hu := hpos _ (mem_range_self u)
      exact ⟨⟨hu.1.1.trans_le hle,he ▸ hu.1.2⟩,he ▸ hu.2⟩
    have hx' : 0 < P x := h.pos'
    have hI := Real.exp_le_exp.mpr (bound hS hd hgood)
    rw [ha,hb,Real.exp_sub,Real.exp_log (pl _ hx'),Real.exp_log (pl _ hx.1)] at hI
    have eq (a : ℝ) : (F.eval (launch m a)).2 = a * F.Y.dx m := by
      have he := congrArg Prod.snd hg
      simp [Field.eval,Poly.eval,hxx] at he
      simp [Field.eval,Poly.eval,Poly.dx,hxx]
      linear_combination he
    have ne := h.start
    rw [eq] at ne
    rw [ha,hb,eq,eq,←mul_assoc,←mul_assoc] at hder
    have hid : deriv P x * P x = Real.exp (∫ t in 0..S, F.trace (g t)) * x :=
      mul_right_cancel₀ (right_ne_zero_of_mul ne) hder
    change x / w (launch m x) ≤ P x / w (launch m (P x)) * deriv P x
    rw [div_mul_eq_mul_div, mul_comm (P x),hid]
    rw [div_le_div_iff₀ (pl _ hx.1) (pl _ hx')]
    have hu := (div_le_iff₀ (pl _ hx.1)).mp hI
    exact (mul_le_mul_of_nonneg_left hu hx.1.le).trans_eq (by ring)
  have near : ∀ᶠ x in 𝓝[<] r.r, launch m x ∈ U :=
    ((launch_analytic m).continuous.continuousAt.eventually
      (hU.mem_nhds (hsub r.hit))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hxu,hx⟩ := (near.and (Ioo_mem_nhdsLT r.pos)).exists
  have hx' : x ∈ Ioc 0 r.r := ⟨hx.1,hx.2.le⟩
  have hh := (hits x hx').hit
  rw [show rayReturn F m x = x from all x hx'] at hh
  obtain ⟨Λ,hΛ,hi⟩ := hh.periodic ⟨x,hx.1,rfl⟩
  have hmem : launch m x ∈ Λ := (show launch m x ∈ Λ ∩ markRay m by rw [hi]; rfl).1
  have heq : Λ = range L.z := hiso Λ hΛ ⟨_,hmem,hxu⟩
  exact hx.2.ne (NestAnnulus.unique_hit L ht hg hs hx.1 r.pos (heq ▸ hmem) r.hit)

variable {F : FourCycles.Field}

theorem stripIntegrated {z : ℝ → Plane} {T : ℝ} {w : Plane → ℝ}
    {E : ℝ → ℝ} (hT : 0 < T) (hd : F.ArcODE z 0 T)
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Real.log (w (z s))) (E t) t)
    (he : ContinuousOn E (Icc 0 T)) (hle : ∀ t ∈ Icc 0 T, E t ≤ F.trace (z t)) :
    Real.log (w (z T)) - Real.log (w (z 0)) ≤ ∫ t in 0..T, F.trace (z t) := by
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hc : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have ht := hc.comp_continuousOn hz
  rw [← uIcc_of_le hT.le] at he ht hE
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hE he.intervalIntegrable]
  exact intervalIntegral.integral_mono_on hT.le he.intervalIntegrable ht.intervalIntegrable hle


#print axioms Chemical.Nests.stripExclusion
end
end Chemical.Nests
