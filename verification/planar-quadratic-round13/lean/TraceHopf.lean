import TraceBifurcate
import FourCycles.PerkoChart
import FourCycles.Transport
import FourCycles.Statement

/-!
# Cycles in the original network

Transfer the small cycle through the explicit affine chart back to the
strictly positive quadrant. The output is isolation among all periodic images,
in the same sense as the registered quadratic theorem.
-/
namespace Chemical.Trace
open FourCycles Filter Set
open scoped Topology
noncomputable section

def mat (x y q R : ℝ) : Perko.Mat := ⟨x,0,y*R/q,-y/q⟩

theorem mat_apply (x y q R : ℝ) (z : Plane) :
    (mat x y q R).apply z = linear x y q R z := by
  apply Prod.ext <;> dsimp [mat,Perko.Mat.apply,linear] <;> ring

theorem mat_affine (x y q R : ℝ) (h : (mat x y q R).det ≠ 0) (z : Plane) :
    (mat x y q R).affine h (x,y) z = chart x y q R z := by
  change (mat x y q R).apply z + (x,y) = _
  rw [mat_apply]
  apply Prod.ext <;> simp [linear,chart] <;> ring

theorem transport {F : FourCycles.Field} {rs : List Reaction} {x y q k R : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (hk : 0 < k)
    (h : ∀ z, flow rs (chart x y q R z) = k • linear x y q R (F.eval z))
    {Γ : FourCycles.Orbit} (hc : Γ ∈ F.cycles)
    (hp : ∀ z ∈ Γ, 0 < (chart 1 1 q R z).1 ∧ 0 < (chart 1 1 q R z).2) :
    (positiveCycles (flow rs)).Nonempty := by
  obtain ⟨G,hG⟩ := reprFlow rs
  have hm : (mat x y q R).det ≠ 0 := by
    simp [mat,Perko.Mat.det, hx.ne',hy.ne',hq.ne']
  let e : Conjugacy F G := {
    map := (mat x y q R).affine hm (x,y)
    scale := k
    nz := hk.ne'
    df := fun z => ((mat x y q R).affine_deriv hm (x,y) z).differentiableAt
    db := (mat x y q R).affine_symm_diff hm (x,y)
    velocity := by
      intro z
      rw [hG,((mat x y q R).affine_deriv hm (x,y) z).fderiv,mat_affine,h]
      exact congrArg (k • ·) (mat_apply x y q R (F.eval z)).symm }
  rw [← hG]
  refine ⟨e.map '' Γ,(G.mem_cycles_iff_pointIsolated _).mp (e.cycle hc),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change 0 < ((mat x y q R).affine hm (x,y) z).1 ∧ 0 < ((mat x y q R).affine hm (x,y) z).2
  rw [mat_affine]
  have hb := hp z hz
  simp only [chart,one_mul] at hb ⊢
  exact ⟨mul_pos hx hb.1,mul_pos hy hb.2⟩

theorem Crossing.nearby {rs : List Reaction} (h : Crossing rs) :
    ∃ L : ℝ, 1 < L ∧ ∀ᶠ ℓ in 𝓝[<] L, ∃ hℓ : 0 < ℓ,
      (positiveCycles (flow (rs.map (tune ℓ hℓ)))).Nonempty := by
  obtain ⟨p,R,x,y,q,k,L,hδ,hN,hR,hx,hy,hq,hk,hL,he⟩ := h
  have hL' : 0 < L := by linarith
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
  refine ⟨L,hL,?_⟩
  filter_upwards [ht.eventually (p.bifurcate R hδ hN hR hε),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hL')] with ℓ hc hℓ
  have hℓ' : 0 < ℓ := hℓ
  obtain ⟨Γ,hΓ,_,hsub⟩ := hc
  have ht' : L*(ℓ/L) = ℓ := mul_div_cancel₀ _ hL'.ne'
  have hpos : 0 < L*(ℓ/L) := ht'.symm ▸ hℓ'
  have heq : tune (L*(ℓ/L)) hpos = tune ℓ hℓ' := by congr 1
  have rel := he (ℓ/L) hpos
  rw [heq,ht'] at rel
  exact ⟨hℓ',transport hx (div_pos hy hℓ') hq hk rel hΓ
    (fun z hz => hb (hsub hz))⟩

theorem Crossing.attain {rs : List Reaction} (h : Crossing rs) :
    ∃ (ℓ : ℝ) (hℓ : 0 < ℓ), (positiveCycles (flow (rs.map (tune ℓ hℓ)))).Nonempty := by
  obtain ⟨_,_,he⟩ := h.nearby
  exact he.exists

end
end Chemical.Trace
