import Sparse
import FourCycles.PuncturedDisk
import FourCycles.Horizontal
import FourCycles.Transit

/-!
# A weighted return argument for positive cycles

For a horizontal radial direction, Gerko's punctured disk theorem supplies a
first return from each point between the center and the orbit. In transversal
coordinates obtained by integrating the weighted flux, the displacement is
monotone if the modified divergence has constant sign. The center and the
outer fixed point then force all displacements to vanish. This excludes an
isolated orbit, including the case of identically zero modified divergence.
-/

namespace Chemical.Three
open Set Filter FourCycles Confinement
open scoped Topology
noncomputable section

abbrev Pos (p : Plane) := 0 < p.1 ∧ 0 < p.2
abbrev HasCycle (F : FourCycles.Field) := (positiveCycles F.eval).Nonempty

theorem mark {F : FourCycles.Field} {Γ : Orbit}
    (hc : Γ ∈ positiveCycles F.eval) :
    ∃ m ∈ F.good, Pos m ∧ Surrounds Γ m := by
  obtain ⟨m, hm, hs, _⟩ := periodic_orbit_mark (F := F) (Γ := Γ) hc.1.1
  have hy : 0 < m.2 := by
    obtain ⟨z, hz, hne, ⟨T,hT,hp⟩, he⟩ := hc.1.1
    let L : Loop F := ⟨z,hz,hne,T,hT,hp⟩
    have hs' : Surrounds (range L.z) m := he.symm ▸ hs
    obtain ⟨r,_,hr⟩ := NestAnnulus.ray_hit L hs' 1 (by norm_num)
    have hr2 : launch m (1 * r) ∈ Γ := by rw [← he]; exact hr
    simpa using (hc.2 _ hr2).2
  exact ⟨m,hm,⟨insideX hc.2 hs,hy⟩,hs⟩

theorem transport {F G : FourCycles.Field} (e : Conjugacy F G)
    (hp : ∀ p, Pos p → Pos (e.map p)) (hc : HasCycle F) : HasCycle G := by
  obtain ⟨Γ, ⟨hΓ, U, hU, hsub, hi⟩, hpos⟩ := hc
  refine ⟨_,⟨e.periodic hΓ,e.map '' U,e.map.isOpenMap U hU,image_mono hsub,?_⟩,?_⟩
  · rintro Λ hΛ ⟨p,hp',q,hq,rfl⟩
    have he : e.map.symm '' Λ = Γ := hi _ (e.symm.periodic hΛ)
      ⟨q,⟨e.map q,hp',e.map.symm_apply_apply _⟩,hq⟩
    rw [← he, image_image]
    simp
  · rintro _ ⟨p,hp',rfl⟩
    exact hp _ (hpos _ hp')

theorem swap {F : FourCycles.Field} (hc : HasCycle F) : HasCycle (Horizontal.swap F) := by
  apply transport (Horizontal.swapChange F).toConjugacy _ hc
  intro p hp
  change Pos (Perko.Mat.apply ⟨0,1,1,0⟩ p + 0)
  simpa [Perko.Mat.apply,Pos] using And.intro hp.2 hp.1

theorem reverse {F : FourCycles.Field} (hc : HasCycle F) : HasCycle F.reverse := by
  let e : Conjugacy F F.reverse := {
    map := Homeomorph.refl Plane
    scale := -1
    nz := by norm_num
    df := differentiable_id
    db := differentiable_id
    velocity z := by
      change F.reverse.eval z = (-1:ℝ) • fderiv ℝ id z (F.eval z)
      simp }
  exact transport e (fun _ h => h) hc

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

/-- Dulac criterion on the positive quadrant. The integrated divergence
of F must dominate the logarithmic growth of the weight w along all
positive arcs. W is a primitive of the horizontal weighted flux at m. -/
theorem noCycle {F : FourCycles.Field} (hxx : F.Y.xx = 0)
    (w : Plane → ℝ) (hw : ∀ p, Pos p → 0 < w p)
    (primitive : ∀ m, Pos m → ∃ W : ℝ → ℝ, ∀ x, 0 ≤ x →
      HasDerivAt W (x / w (launch m x)) x)
    (bound : ∀ {z : ℝ → Plane} {T : ℝ}, 0 < T →
      F.ArcODE z 0 T → (∀ t ∈ Icc 0 T, Pos (z t)) →
      Real.log (w (z T)) - Real.log (w (z 0)) ≤ ∫ t in 0..T, F.trace (z t)) :
    ¬ HasCycle F := by
  rintro ⟨Γ,hΓ⟩
  obtain ⟨m,hg,hm,hs⟩ := mark hΓ
  obtain ⟨⟨⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩,U,hU,hsub,hiso⟩,hpos⟩ := hΓ
  let L : Loop F := ⟨z,hz,hne,T,hT,hp⟩
  have ho : F.PeriodicOrbit (range L.z) := ⟨z,hz,hne,⟨T,hT,hp⟩,rfl⟩
  have ht : F.T (1,0) = 0 := by simp [Field.T,Field.quad,Poly.quad,Poly.eval,hxx]
  obtain ⟨r⟩ := NestAnnulus.radius L ht hg.1 hs
  have hits := disk_return ho hs hg.1 ht r.pos r.hit
  let P := rayReturn F m
  have pf : P r.r = r.r := periodic_fixed ho hs hg.1 ht r.pos r.hit
  obtain ⟨W,hW⟩ := primitive m hm
  have pl (x : ℝ) (hx : 0 < x) : 0 < w (launch m x) :=
    hw _ (by simpa [Pos] using And.intro (add_pos hm.1 hx) hm.2)
  have all : ∀ x ∈ Ioc 0 r.r, P x = x := by
    apply flat (w := fun x => x / w (launch m x)) r.pos hW
      (fun x hx => div_pos hx (pl x hx)) _ pf
    intro x hx
    have h := hits x hx
    obtain ⟨S,hS,g,ha,hb,hd,hno⟩ := h.hit
    obtain ⟨hana,_,hder⟩ := rayReturn_arc hg.1 hx.1 h.pos' h.start h.stop hS ha hb hd hno
    refine ⟨h.pos',hana.differentiableAt,?_⟩
    have hch : g 0 ∈ Perko.Chart.frame.chords L := ha ▸ (r.interval x hx.1.le).mpr hx.2
    have hgood (t : ℝ) (ht' : t ∈ Icc 0 S) : Pos (g t) := by
      obtain ⟨u,v,he,_,hle,_⟩ := (Perko.Chart.frame.arc_chords_iff ht L hd ht').mpr hch
      rw [Perko.Chart.height,Perko.Chart.height] at he
      rw [NestAnnulus.abscissa,NestAnnulus.abscissa] at hle
      exact ⟨(hpos _ (mem_range_self u)).1.trans_le hle, he ▸ (hpos _ (mem_range_self u)).2⟩
    have hx' : 0 < P x := h.pos'
    have hI := Real.exp_le_exp.mpr (bound hS hd hgood)
    rw [ha,hb,Real.exp_sub,Real.exp_log (pl _ hx'),Real.exp_log (pl _ hx.1)] at hI
    have eq (a : ℝ) : (F.eval (launch m a)).2 = a * F.Y.dx m := by
      have he := congrArg Prod.snd hg.1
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
  exact hx.2.ne (NestAnnulus.unique_hit L ht hg.1 hs hx.1 r.pos (heq ▸ hmem) r.hit)

variable {F : FourCycles.Field}

private theorem integrated {z : ℝ → Plane} {T : ℝ} {w : Plane → ℝ}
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

/-- With horizontal radial direction, a factor y common to both
components makes the field orbitally affine in the positive quadrant. -/
private theorem affinePos
    (hxx : F.X.xx = 0) (hyx : F.Y.xx = 0)
    (hx : F.X.x = 0) (hy : F.Y.x = 0)
    (hc : F.X.c = 0) (hc' : F.Y.c = 0) (hs : 0 ≤ F.X.xy + F.Y.yy) :
    ¬ HasCycle F := by
  apply noCycle hyx Prod.snd (fun _ h => h.2)
  · intro m hm
    refine ⟨fun x => x^2 / (2 * m.2), fun x hx => ?_⟩
    refine (((hasDerivAt_id' x).pow 2).div_const (2*m.2)).congr_deriv ?_
    simp only [NestAnnulus.launch_y, Nat.cast_ofNat]
    have hy := hm.2
    field_simp
    ring
  intro z T hT hz hp
  have hs' : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  apply integrated (E := fun t => (F.eval (z t)).2 / (z t).2) hT hz
  · exact fun t ht => (show HasDerivAt (fun s => (z s).2) (F.eval (z t)).2 t from (hz t ht).snd).log (hp t ht).2.ne'
  · exact (F.smooth.continuous.comp_continuousOn hs').snd.div hs'.snd (fun t ht => (hp t ht).2.ne')
  intro t ht
  apply (div_le_iff₀ (hp t ht).2).mpr
  simp [Field.eval,Poly.eval,Field.trace,Poly.dx,Poly.dy,hxx,hyx,hx,hy,hc,hc']
  linarith only [mul_nonneg hs (sq_nonneg (z t).2)]

theorem affine
    (hxx : F.X.xx = 0) (hyx : F.Y.xx = 0)
    (hx : F.X.x = 0) (hy : F.Y.x = 0)
    (hc : F.X.c = 0) (hc' : F.Y.c = 0) :
    ¬ HasCycle F := by
  rcases le_total 0 (F.X.xy + F.Y.yy) with h|h
  · exact affinePos hxx hyx hx hy hc hc' h
  intro hf
  apply affinePos (F := F.reverse) _ _ _ _ _ _ _ (reverse hf)
  all_goals simp [Field.reverse,Poly.negative,hxx,hyx,hx,hy,hc,hc']
  linarith

/-- Coefficients of monomials not containing the component in question. -/
structure FaceSigns (F : FourCycles.Field) : Prop where
  xx : 0 ≤ F.Y.xx
  x : 0 ≤ F.Y.x
  X : 0 ≤ F.Y.c
  yy : 0 ≤ F.X.yy
  y : 0 ≤ F.X.y
  Y : 0 ≤ F.X.c

theorem FaceSigns.swap (h : FaceSigns F) : FaceSigns (Horizontal.swap F) :=
  ⟨h.yy,h.y,h.Y,h.xx,h.x,h.X⟩

/-- The 1/(xy) Dulac exclusion when Y.xx vanishes. -/
theorem dulac (h : FaceSigns F) (hf : HasCycle F)
    (hx : F.X.xx ≤ 0) (hy : F.Y.yy ≤ 0) (hr : F.Y.xx = 0) : False := by
  apply noCycle (F := F.reverse) (by simp [Field.reverse,Poly.negative,hr])
    (fun z => z.1*z.2) (fun z hz => mul_pos hz.1 hz.2) _ _ (reverse hf)
  · intro m hm
    refine ⟨fun x => (x - m.1 * Real.log (m.1 + x))/m.2, fun x hx => ?_⟩
    have hp := add_pos_of_pos_of_nonneg hm.1 hx
    have hd := ((hasDerivAt_id' x).const_add m.1).log hp.ne'
    refine (((hasDerivAt_id' x).sub (hd.const_mul m.1)).div_const m.2).congr_deriv ?_
    simp only [NestAnnulus.launch_x,NestAnnulus.launch_y]
    have hy' := hm.2
    field_simp
    ring
  · intro z T hT hz hp
    have hs : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
    have hv := F.reverse.smooth.continuous.comp_continuousOn hs
    apply integrated (w := fun p => p.1*p.2) (E := fun t => ((F.reverse.eval (z t)).1 * (z t).2 +
      (z t).1 * (F.reverse.eval (z t)).2) / ((z t).1 * (z t).2)) hT hz
    · exact fun t ht => ((show HasDerivAt (fun s => (z s).1) (F.reverse.eval (z t)).1 t from (hz t ht).fst).mul
        (show HasDerivAt (fun s => (z s).2) (F.reverse.eval (z t)).2 t from (hz t ht).snd)).log
        (mul_pos (hp t ht).1 (hp t ht).2).ne'
    · exact ((hv.fst.mul hs.snd).add (hs.fst.mul hv.snd)).div (hs.fst.mul hs.snd)
        (fun t ht => (mul_pos (hp t ht).1 (hp t ht).2).ne')
    intro t ht
    obtain ⟨a,b⟩ := hp t ht
    apply (div_le_iff₀ (mul_pos a b)).mpr
    simp [Field.reverse,Poly.negative,Field.eval,Poly.eval,Field.trace,Poly.dx,Poly.dy]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hx (mul_nonneg (sq_nonneg (z t).1) b.le),
      mul_nonpos_of_nonpos_of_nonneg hy (mul_nonneg (sq_nonneg (z t).2) a.le),
      mul_nonneg h.xx (pow_nonneg a.le 3),mul_nonneg h.yy (pow_nonneg b.le 3),
      mul_nonneg h.x (sq_nonneg (z t).1),mul_nonneg h.y (sq_nonneg (z t).2),
      mul_nonneg h.X a.le,mul_nonneg h.Y b.le]

/-- The mixed term is necessary. Without it both off-diagonal
entries of the derivative are nonnegative at a positive equilibrium. -/
theorem mixed (h : FaceSigns F) (hf : HasCycle F) :
    F.X.xy ≠ 0 ∨ F.Y.xy ≠ 0 := by
  obtain ⟨Γ,hΓ⟩ := hf
  obtain ⟨m,hm,⟨a,b⟩,_⟩ := mark hΓ
  by_contra! ha
  have h₁ : 0 ≤ F.X.dy m := by
    simp [Poly.dy,ha.1]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.yy) b.le) h.y
  have h₂ : 0 ≤ F.Y.dx m := by
    simp [Poly.dx,ha.2]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.xx) a.le) h.x
  have hs := hm.2
  unfold Field.trace Field.det at hs
  nlinarith only [hs,sq_nonneg (F.X.dx m - F.Y.dy m),mul_nonneg h₁ h₂]

theorem nonhomogeneous (hf : HasCycle F)
    (hx : F.X.x = 0) (hy : F.Y.x = 0) (hx' : F.X.y = 0) (hy' : F.Y.y = 0)
    (hc : F.X.c = 0) (hc' : F.Y.c = 0) : False := by
  obtain ⟨Γ,hΓ⟩ := hf
  obtain ⟨m,hm,⟨a,_⟩,_⟩ := mark hΓ
  have ev := hm.1
  have e₁ : F.X.dx m * m.1 + F.X.dy m * m.2 = 0 := by
    have he := congrArg Prod.fst ev
    simp [Field.eval,Poly.eval,hx,hx',hc] at he
    simp [Poly.dx,Poly.dy,hx,hx']
    linear_combination 2 * he
  have e₂ : F.Y.dx m * m.1 + F.Y.dy m * m.2 = 0 := by
    have he := congrArg Prod.snd ev
    simp [Field.eval,Poly.eval,hy,hy',hc'] at he
    simp [Poly.dx,Poly.dy,hy,hy']
    linear_combination 2 * he
  have hd : F.det m * m.1 = 0 := by
    unfold Field.det
    linear_combination (F.Y.dy m) * e₁ - (F.X.dy m) * e₂
  have hn := (mul_eq_zero.mp hd).resolve_right a.ne'
  linarith [hm.2,sq_nonneg (F.trace m)]

end
end Chemical.Three
