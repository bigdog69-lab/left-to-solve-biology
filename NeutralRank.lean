import AdjointFlow
import PhysicalFlow
import Transfer

/-!
# Rank at a neutral return

Fix the initial concentration at an upward crossing of v = 0.
A variation that also fixes the endpoint residual has a jump equal to
minus the period variation times the tangent. Uniqueness propagates
that jump from the endpoints to the whole trajectory. The adjoint
and the kernel test then force all variations to vanish.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Neutral
open Set Filter Function Topology Orientation

private def lin (b X v : ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => (v*y.1 + X*y.2.1, y.2.2, b*(1-b)*(0-y.2.1-y.1)-y.2.2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro r x; ext <;> simp <;> ring }

def Var {m b : ℝ} (c : Cycle m b) (d : ℝ) (y : ℝ → State) : Prop :=
  ∀ t, HasDerivAt y (c.v t*(y t).1 + c.x t*(y t).2.1,
    (y t).2.2,b*(1-b)*(d-(y t).2.1-(y t).1)-(y t).2.2) t

private theorem tangent {m b : ℝ} (c : Cycle m b) :
    Var c 0 (fun t => field m b (c.state t)) := by
  intro t
  obtain ⟨dx,dv,da⟩ := c.eqs.2.1 t
  apply ((dv.mul dx).prodMk (da.prodMk ((((dv.const_sub m).sub dx).const_mul
    (b*(1-b))).sub da))).congr_deriv
  ext <;> simp [field,Cycle.state] <;> ring

theorem jump {m b T d s : ℝ} {c : Cycle m b}
    (hT : Shooting.fundamental c T) {y : ℝ → State} (dy : Var c d y)
    (endpt : y T + s • field m b (c.state 0) = y 0) (t : ℝ) :
    y (t+T) = y t + (-s) • field m b (c.state t) := by
  let A := fun u => lin b (c.x u) (c.v u)
  have hc : Continuous A := by
    have hx : Continuous c.x :=
      continuous_iff_continuousAt.mpr fun u => (c.eqs.2.1 u).1.continuousAt
    have hv : Continuous c.v :=
      continuous_iff_continuousAt.mpr fun u => (c.eqs.2.1 u).2.1.continuousAt
    apply continuous_clm_apply.mpr
    intro w
    change Continuous (fun u => (c.v u*w.1 + c.x u*w.2.1, w.2.2,
      b*(1-b)*(0-w.2.1-w.1)-w.2.2))
    exact ((hv.mul continuous_const).add (hx.mul continuous_const)).prodMk continuous_const
  let f := fun u => y (u+T) - y u
  let g := fun u => (-s) • field m b (c.state u)
  have df (u : ℝ) : HasDerivAt f (A u (f u)) u := by
    apply (((dy (u+T)).comp_add_const u T).sub (dy u)).congr_deriv
    change _ = (c.v u*(f u).1 + c.x u*(f u).2.1, (f u).2.2,
      b*(1-b)*(0-(f u).2.1-(f u).1)-(f u).2.2)
    rw [(hT.2.1 u).1,(hT.2.1 u).2.1]
    ext <;> simp [f] <;> ring
  have dg (u : ℝ) : HasDerivAt g (A u (g u)) u := by
    apply ((tangent c u).const_smul (-s)).congr_deriv
    exact (map_smul (A u) (-s) (field m b (c.state u))).symm
  have init : f 0 = g 0 := by
    simp only [f,g,zero_add,neg_smul]
    rw [← endpt]
    abel
  have h := congrFun (LinearTime.unique hc df dg init) t
  exact sub_eq_iff_eq_add'.mp h

theorem kernel {m b T d s : ℝ} {c : Cycle m b}
    (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2) (hT : Shooting.fundamental c T)
    (v0 : c.v 0 = 0) (a0 : 0 < c.a 0) (w : HighGain.Minors b T 1 c.x)
    {y : ℝ → State} (dy : Var c d y) (u : (y 0).1 = 0) (v : (y 0).2.1 = 0)
    (endpt : y T + s • field m b (c.state 0) = y 0) :
    (y 0).2.2 = 0 ∧ s = 0 ∧ d = 0 := by
  have hx := fun t => (c.eqs.1 t).1
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun t => (c.eqs.2.1 t).1.continuousAt
  obtain ⟨A,B,G,pos,per,adj⟩ := AdjointFlow.single hb hb' hx hc hT.1
    (fun t => (hT.2.1 t).1) w
  let q : Sample := ⟨T,-s,fun t => b*(1-b)*c.x t,c.v,c.a,A,B,G,
    fun t => (y t).1/c.x t,fun t => (y t).2.1,fun t => (y t).2.2⟩
  have eq : q.Equations m b 1 d := by
    refine ⟨hb,hb',hm,one_pos,hT.1,v0,a0,
      fun t => mul_pos (mul_pos hb (by linarith only [hb'])) (hx t),
      fun t => (pos t).1, fun t => (pos t).2.1, fun t => (pos t).2.2,?_,
      fun t => (hT.2.1 t).2.1, fun t => (hT.2.1 t).2.2,
      fun t => (per t).1,fun t => (per t).2.1,fun t => (per t).2.2,?_,?_,?_,?_,
      fun t => (c.eqs.2.1 t).2.1,?_,fun t => (adj t).1,
      fun t => (adj t).2.1,fun t => (adj t).2.2,?_,?_,?_⟩
    · intro t
      exact congrArg (fun x => b*(1-b)*x) (hT.2.1 t).1
    · intro t
      simp only [q,jump hT dy endpt t,(hT.2.1 t).1,Prod.fst_add,Prod.smul_fst,
        smul_eq_mul,field,Cycle.state]
      field_simp [(hx t).ne']
    · intro t
      simp [q,jump hT dy endpt t,field,Cycle.state]
    · intro t
      simp only [q,jump hT dy endpt t,field,Cycle.state,Sample.g,Sample.p,
        Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      ring
    · intro t
      apply ((c.eqs.2.1 t).1.const_mul (b*(1-b))).congr_deriv
      simp only [q]
      ring
    · intro t
      apply (c.eqs.2.1 t).2.2.congr_deriv
      simp only [q,Sample.g,Sample.p]
      ring
    · intro t
      apply ((dy t).hasFDerivAt.fst.hasDerivAt.div (c.eqs.2.1 t).1 (hx t).ne').congr_deriv
      simp [q]
      field_simp [(hx t).ne']
      ring
    · intro t
      apply (dy t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
      simp [q]
    · intro t
      apply (dy t).hasFDerivAt.snd.snd.hasDerivAt.congr_deriv
      simp [q,Sample.p]
      field_simp [(hx t).ne']
      ring
  obtain ⟨h₁,h₂,h₃⟩ := eq.injective rfl (by simp [q,u]) v
  exact ⟨h₁,neg_eq_zero.mp h₂,h₃⟩

#print axioms kernel

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Neutral
