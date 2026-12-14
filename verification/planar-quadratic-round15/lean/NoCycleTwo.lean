import WedgeFlux
import SearchTwo

/-!
# No positive limit cycle under the two-molecule product cap

The Dulac multiplier 1/(xy) has nonpositive modified divergence
under nonpositive pure-square coefficients and the kinetic face
conditions. A nonnegative shear aligns a radial direction with the
positive horizontal axis. The resulting wedge is closed to the right,
so the weighted return argument applies even at zero divergence.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three Set
noncomputable section
variable {F : FourCycles.Field}

private theorem positive_shear (hg : 0 < F.Y.xx) (hc : 0 < F.X.yy) :
    ∃ t : ℝ, 0 ≤ t ∧ (Horizontal.shear F.reverse t).Y.xx = 0 := by
  let f := fun s : ℝ => F.T (1-s,s)
  have hf : Continuous f := by
    unfold f Field.T Poly.eval
    fun_prop
  have hf₀ : 0 < f 0 := by simpa [f,Field.T,Field.quad,Poly.quad,Poly.eval] using hg
  have hf₁ : f 1 < 0 := by simpa [f,Field.T,Field.quad,Poly.quad,Poly.eval] using hc
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨hf₁.le,hf₀.le⟩
  have hn : s < 1 := hs.2.lt_of_ne (fun h => hf₁.ne (h ▸ he))
  have hd := sub_pos.mpr hn
  refine ⟨s/(1-s),div_nonneg hs.1 hd.le,?_⟩
  change F.T (1-s,s) = 0 at he
  rw [Field.T_apply] at he
  dsimp [Horizontal.shear,Horizontal.pull,Horizontal.mix,Field.reverse,Poly.negative]
  field_simp
  linear_combination -he

private def restore (a : ℝ) (v : Plane) : Plane := (v.1,v.2+a*v.1)

private theorem restore_eval (a : ℝ) (v : Plane) :
    restore a ((Horizontal.shear F a).eval v) = F.eval (restore a v) := by
  apply Prod.ext <;>
    dsimp [restore,Field.eval,Horizontal.shear,Horizontal.pull,Horizontal.mix,Poly.eval] <;> ring

private theorem restore_trace (a : ℝ) (v : Plane) :
    (Horizontal.shear F a).trace v = F.trace (restore a v) := by
  dsimp [restore,Field.trace,Horizontal.shear,Horizontal.pull,Horizontal.mix,Poly.dx,Poly.dy]
  ring

private theorem weighted_bound (h : FaceSigns F) (hx : F.X.xx ≤ 0) (hy : F.Y.yy ≤ 0)
    {v : Plane} (hv : Pos v) :
    ((F.reverse.eval v).1 * v.2 + v.1 * (F.reverse.eval v).2) / (v.1*v.2) ≤
      F.reverse.trace v := by
  obtain ⟨a,b⟩ := hv
  apply (div_le_iff₀ (mul_pos a b)).mpr
  simp [Field.reverse,Poly.negative,Field.eval,Poly.eval,Field.trace,Poly.dx,Poly.dy]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hx (mul_nonneg (sq_nonneg v.1) b.le),
    mul_nonpos_of_nonpos_of_nonneg hy (mul_nonneg (sq_nonneg v.2) a.le),
    mul_nonneg h.xx (pow_nonneg a.le 3),mul_nonneg h.yy (pow_nonneg b.le 3),
    mul_nonneg h.x (sq_nonneg v.1),mul_nonneg h.y (sq_nonneg v.2),
    mul_nonneg h.X a.le,mul_nonneg h.Y b.le]

private theorem weighted_arc (h : FaceSigns F) (hx : F.X.xx ≤ 0) (hy : F.Y.yy ≤ 0)
    (a : ℝ) {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hu : (Horizontal.shear F.reverse a).ArcODE z 0 T)
    (hp : ∀ t ∈ Icc 0 T, Pos (restore a (z t))) :
    Real.log ((restore a (z T)).1*(restore a (z T)).2) -
      Real.log ((restore a (z 0)).1*(restore a (z 0)).2) ≤
      ∫ t in 0..T, (Horizontal.shear F.reverse a).trace (z t) := by
  let v := fun t => restore a (z t)
  have hs : ContinuousOn z (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc 0 T) :=
    (show Continuous (restore a) by unfold restore; fun_prop).comp_continuousOn hs
  have hf := F.reverse.smooth.continuous.comp_continuousOn hv
  apply stripIntegrated (w := fun u => (restore a u).1*(restore a u).2)
    (E := fun t => ((F.reverse.eval (v t)).1*(v t).2 +
      (v t).1*(F.reverse.eval (v t)).2) / ((v t).1*(v t).2)) hT hu
  · intro t ht
    have hz : HasDerivAt v (F.reverse.eval (v t)) t := by
      unfold v
      rw [← restore_eval]
      have h₁ : HasDerivAt (fun s => (z s).1) ((Horizontal.shear F.reverse a).eval (z t)).1 t :=
        (hu t ht).fst
      have h₂ : HasDerivAt (fun s => (z s).2) ((Horizontal.shear F.reverse a).eval (z t)).2 t :=
        (hu t ht).snd
      exact h₁.prodMk (h₂.add (h₁.const_mul a))
    have h₁ : HasDerivAt (fun s => (v s).1) (F.reverse.eval (v t)).1 t := hz.fst
    have h₂ : HasDerivAt (fun s => (v s).2) (F.reverse.eval (v t)).2 t := hz.snd
    exact (h₁.mul h₂).log (mul_pos (hp t ht).1 (hp t ht).2).ne'
  · exact ((hf.fst.mul hv.snd).add (hv.fst.mul hf.snd)).div (hv.fst.mul hv.snd)
      (fun t ht => (mul_pos (hp t ht).1 (hp t ht).2).ne')
  intro t ht
  rw [restore_trace]
  exact weighted_bound h hx hy (hp t ht)

theorem no_cycle_squares (h : FaceSigns F) (hx : F.X.xx ≤ 0) (hy : F.Y.yy ≤ 0) :
    ¬ HasCycle F := by
  intro hc
  rcases h.xx.eq_or_lt with he|hg
  · exact dulac h hc hx hy he.symm
  rcases h.yy.eq_or_lt with he|hc'
  · exact dulac h.swap (swap hc) hy hx he.symm
  obtain ⟨a,ha,he⟩ := positive_shear hg hc'
  let e := (Horizontal.shearChange F.reverse a).toConjugacy
  have hm (p : Plane) : restore a (e.map p) = p := by
    change restore a (Perko.Mat.apply ⟨1,0,-a,1⟩ p + 0) = p
    ext <;> simp [restore,Perko.Mat.apply]
  obtain ⟨Γ,hΓ⟩ := reverse hc
  obtain ⟨p,hp,hpos,hs⟩ := Three.mark hΓ
  have hn : Γ ∈ F.reverse.nest p := ⟨positive_internal_cycle hΓ,hp.1,hs⟩
  apply wedgeExclusion (D := fun v => Pos (restore a v)) he _ _ (e.nest hn) _
    (fun v => (restore a v).1*(restore a v).2) (fun _ hz => mul_pos hz.1 hz.2)
    (by unfold restore; fun_prop) (weighted_arc h hx hy a)
  · rwa [hm]
  · intro u v hu h₁ h₂
    refine ⟨hu.1.trans_le h₁,hu.2.trans_le ?_⟩
    exact add_le_add h₂.le (mul_le_mul_of_nonneg_left h₁ ha)
  · rintro _ ⟨v,hv,rfl⟩
    rw [hm]
    exact hΓ.2 _ hv

#print axioms Chemical.Nests.no_cycle_squares
end
end Chemical.Nests

namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem two_cap_empty (rs : List Channel) (hs : productBound rs 2) :
    positiveLimitCycles rs = ∅ := by
  have h : ∀ r ∈ rs.map lift, r.dst.1+r.dst.2 ≤ 2 := by
    intro r hr
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hr
    exact hs s hs'
  obtain ⟨hx,hy⟩ := two_cap_coeff _ h
  rw [← of_field (lift_field rs),← Three.network_eval]
  exact Set.not_nonempty_iff_eq_empty.mp (no_cycle_squares (Three.signs _) hx hy)

#print axioms PlanarOrderTwo.two_cap_empty
end PlanarOrderTwo
