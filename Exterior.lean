import RoundNine

/-!
# Signed minors and transverse eigenvalues

The three signed minors, paired with any first variation, give a scalar
solution of y' = −y. In particular the transverse determinant is exp(−T).
A positive minor solution grows strictly faster than exp(−bt), including
the equal-rate endpoint b = 1/2. This identifies its multiplier as the
simple larger root without any spectral-gap assumption.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Exterior
open Set Filter Function Topology Real

/-- Linearization in the coordinates log X, v and a over one return. -/
def Variation (b T : ℝ) (X : Path) (u : ℝ → State) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (u s).1) (u t).2.1 t ∧
    HasDerivAt (fun s => (u s).2.1) (u t).2.2 t ∧
    HasDerivAt (fun s => (u s).2.2)
      (-b*(1-b)*(X t*(u t).1+(u t).2.1) - (u t).2.2) t

def Compound (b T : ℝ) (X : Path) (w : ℝ → State) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (w s).1) ((w t).2.1-b*(w t).1) t ∧
    HasDerivAt (fun s => (w s).2.1) ((w t).2.2-(1-b)*(w t).2.1) t ∧
    HasDerivAt (fun s => (w s).2.2) (b*(1-b)*X t*(w t).1-(w t).2.2) t

def wedge (b : ℝ) (u v : State) : State :=
  (u.1*v.2.1-u.2.1*v.1,
    u.1*v.2.2-u.2.2*v.1+b*(u.1*v.2.1-u.2.1*v.1),
    u.2.1*v.2.2-u.2.2*v.2.1)

theorem wedge_solves {b T : ℝ} {X : Path} {u v : ℝ → State}
    (hu : Variation b T X u) (hv : Variation b T X v) :
    Compound b T X (fun t => wedge b (u t) (v t)) := by
  intro t ht
  obtain ⟨du,dv,dw⟩ := hu t ht
  obtain ⟨dx,dy,dz⟩ := hv t ht
  have d := (du.mul dy).sub (dv.mul dx)
  refine ⟨?_,?_,?_⟩
  · apply d.congr_deriv
    simp only [wedge]
    ring
  · apply (((du.mul dz).sub (dw.mul dx)).add (d.const_mul b)).congr_deriv
    simp only [wedge]
    ring
  · apply ((dv.mul dz).sub (dw.mul dy)).congr_deriv
    simp only [wedge]
    ring

def pair (b : ℝ) (w u : State) : ℝ :=
  w.1*u.2.2 - (w.2.1 - b*w.1)*u.2.1 + w.2.2*u.1

theorem liouville {b T : ℝ} {X : Path} {w u : ℝ → State}
    (ht : 0 < T) (hw : Compound b T X w) (hu : Variation b T X u) :
    pair b (w T) (u T) = exp (-T) * pair b (w 0) (u 0) := by
  let f := fun t => exp t * pair b (w t) (u t)
  have diff (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt f 0 t := by
    obtain ⟨dx,dy,dz⟩ := hw t h
    obtain ⟨da,db,dc⟩ := hu t h
    apply ((hasDerivAt_exp t).mul (((dx.mul dc).sub
      ((dy.sub (dx.const_mul b)).mul db)).add (dz.mul da))).congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (f' := fun _ => (0:ℝ)) (f := f)
    (fun t h => diff t (by rwa [uIcc_of_le ht.le] at h))
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero,f,exp_zero,one_mul] at eq
  rw [exp_neg, ← sub_eq_zero.mp eq.symm,inv_mul_cancel_left₀ (exp_pos _).ne']

def tangent {m b : ℝ} (c : Cycle m b) (t : ℝ) : State :=
  (c.v t,c.a t,b*(1-b)*(m-c.v t-c.x t)-c.a t)

theorem tangent_solves {m b T : ℝ} (c : Cycle m b) :
    Variation b T c.x (tangent c) := by
  intro t _
  obtain ⟨dx,dv,da⟩ := c.eqs.2.1 t
  refine ⟨dv,da.congr_deriv ?_,?_⟩
  · simp only [tangent]
    ring
  · apply ((((dv.const_sub m).sub dx).const_mul (b*(1-b))).sub da).congr_deriv
    simp only [tangent]
    ring

/-- The strict lower bound also works for coincident rates. -/
theorem gap {m b T r : ℝ} {c : Cycle m b} (hb : 0 < b) (hb' : b ≤ 1/2)
    (ht : 0 < T) (w : HighGain.Minors b T r c.x) :
    0 < r ∧ exp (-T) < r ∧ exp (-T) < r^2 := by
  have hr (t : ℝ) : 0 < w.r t := by
    by_contra! hn
    have eq := le_antisymm hn (w.pos t).2.2
    have low : IsLocalMin w.r t := Eventually.of_forall
      (fun s => eq.trans_le (w.pos s).2.2)
    have h := low.hasDerivAt_eq_zero (w.eqs t).2.2
    rw [eq,sub_zero] at h
    have hc : 0 < 1-b := by linarith only [hb']
    exact (mul_pos (mul_pos (mul_pos hb hc) (c.eqs.1 t).1) (w.pos t).1).ne' h
  have hn (t : ℝ) : 0 < w.n t := by
    by_contra! hl
    have eq := le_antisymm hl (w.pos t).2.1
    have low : IsLocalMin w.n t := Eventually.of_forall
      (fun s => eq.trans_le (w.pos s).2.1)
    have h := low.hasDerivAt_eq_zero (w.eqs t).2.1
    rw [eq,mul_zero,sub_zero] at h
    exact (hr t).ne' h
  have mono : StrictMono (fun t => exp (b*t) * w.x t) := by
    apply strictMono_of_deriv_pos
    intro t
    have d : HasDerivAt (fun t => exp (b*t) * w.x t) (exp (b*t) * w.n t) t := by
      apply ((((hasDerivAt_id' t).const_mul b).exp).mul (w.eqs t).1).congr_deriv
      ring
    rw [d.deriv]
    exact mul_pos (exp_pos _) (hn t)
  have h := mono ht
  have he := (w.per 0).1
  rw [zero_add] at he
  simp only [he,mul_zero,exp_zero,one_mul,← mul_assoc] at h
  have hl : exp (-(b*T)) < r := by
    rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    exact (mul_lt_mul_iff_left₀ (w.pos 0).1).mp (by rw [one_mul,mul_comm r]; exact h)
  have hbT := mul_le_mul_of_nonneg_right hb' ht.le
  refine ⟨(exp_pos _).trans hl,(exp_le_exp.mpr (by linarith only [hbT,ht])).trans_lt hl,?_⟩
  calc
    exp (-T) ≤ exp (-(b*T) + -(b*T)) :=
      exp_le_exp.mpr (by linarith only [hbT])
    _ = exp (-(b*T))^2 := by rw [exp_add,sq]
    _ < r^2 := pow_lt_pow_left₀ hl (exp_pos _).le (by decide)


/-- The transverse second coordinate along (0,a,g). -/
def projected (a g : ℝ) (u : State) := u.2.2 - g/a*u.2.1

theorem det_identity (b a g : ℝ) (ha : a ≠ 0) (u v : State) :
    pair b (wedge b u v) (0,a,g) =
      -a * (u.1 * projected a g v - v.1 * projected a g u) := by
  simp only [pair,wedge,projected]
  field_simp
  ring

theorem det {m b T : ℝ} {c : Cycle m b} (hT : Shooting.fundamental c T)
    (hv : c.v 0 = 0) (ha : c.a 0 ≠ 0)
    {u v : ℝ → State} (hu : Variation b T c.x u) (hw : Variation b T c.x v)
    (u₀ : u 0 = (1,0,0)) (v₀ : v 0 = (0,0,1)) :
    let z := projected (c.a 0) (tangent c 0).2.2
    (u T).1*z (v T) - (v T).1*z (u T) = exp (-T) := by
  intro z
  have per : tangent c T = tangent c 0 := by
    obtain ⟨x,y,w⟩ := hT.2.1 0
    rw [zero_add] at x y w
    simp only [tangent,x,y,w]
  have ini : tangent c 0 = (0,c.a 0,(tangent c 0).2.2) := by
    simp only [tangent,hv]
  have h := liouville hT.1 (wedge_solves hu hw) (tangent_solves c)
  rw [per,ini,det_identity _ _ _ ha,det_identity _ _ _ ha,u₀,v₀] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr ha)
  apply h.trans
  simp only [projected]
  ring

theorem characteristic {a d p q δ x z r : ℝ} (hδ : 0 < δ)
    (hdet : a*d-p*q = δ) (hx : 0 < x)
    (h₁ : r*(x*q+z*a) = δ*z) (h₂ : r*(x*d+z*p) = δ*x) :
    r^2-(a+d)*r+(a*d-p*q) = 0 := by
  apply (mul_eq_zero.mp (show (δ*x)*(r^2-(a+d)*r+(a*d-p*q)) = 0 from ?_)).resolve_left
    (mul_pos hδ hx).ne'
  linear_combination (r*a-δ)*h₂ - r*p*h₁ + (δ-r^2)*x*hdet

theorem root {m b T r : ℝ} {c : Cycle m b} (hT : Shooting.fundamental c T)
    (hv : c.v 0 = 0) (ha : c.a 0 ≠ 0)
    {u v : ℝ → State} (hu : Variation b T c.x u) (hw : Variation b T c.x v)
    (u₀ : u 0 = (1,0,0)) (v₀ : v 0 = (0,0,1))
    (w : HighGain.Minors b T r c.x) (hr : exp (-T) < r) :
    let z := projected (c.a 0) (tangent c 0).2.2
    r^2 - ((u T).1+z (v T))*r + ((u T).1*z (v T)-(v T).1*z (u T)) = 0 := by
  intro z
  let W : ℝ → State := fun t => (w.x t,w.n t,w.r t)
  have comp : Compound b T c.x W := fun t _ => w.eqs t
  have fp (y : ℝ → State) (hy : Variation b T c.x y) :
      r*pair b (W 0) (y T) = exp (-T)*pair b (W 0) (y 0) := by
    obtain ⟨x,n,z'⟩ := w.per 0
    rw [zero_add] at x n z'
    rw [← liouville hT.1 comp hy]
    simp only [pair,W,x,n,z']
    ring
  have tan := fp _ (tangent_solves c)
  have per : tangent c T = tangent c 0 := by
    obtain ⟨x,y,h⟩ := hT.2.1 0
    rw [zero_add] at x y h
    simp only [tangent,x,y,h]
  rw [per] at tan
  have zero : pair b (W 0) (tangent c 0) = 0 := by
    exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero]; exact tan :
      (r-exp (-T))*pair b (W 0) (tangent c 0) = 0)).resolve_left (sub_pos.mpr hr).ne'
  have proj (y : State) : pair b (W 0) y = w.x 0 * z y + w.r 0*y.1 := by
    have ini : tangent c 0 = (0,c.a 0,(tangent c 0).2.2) := by
      simp only [tangent,hv]
    rw [ini] at zero
    simp only [pair,W,projected,z] at zero ⊢
    field_simp
    linear_combination y.2.1*zero
  apply characteristic (exp_pos _) (det hT hv ha hu hw u₀ v₀) (w.pos 0).1 (z := w.r 0)
  · rw [← proj,fp _ hu,u₀]
    simp [pair,W]
  · rw [← proj,fp _ hw,v₀]
    simp [pair,W]


/-- Coordinates whose final direction is the time tangent at the crest. -/
def basis (x a g : ℝ) (hx : x ≠ 0) (ha : a ≠ 0) : State ≃L[ℝ] Section × ℝ :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := fun u => ((u.1/x,projected a g u),u.2.1/a)
    invFun := fun y => (x*y.1.1,a*y.2,y.1.2+g*y.2)
    map_add' := by
      intro u v
      simp only [projected,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
      exact ⟨⟨add_div _ _ _,by ring⟩,add_div _ _ _⟩
    map_smul' := by
      intro t u
      simp [projected]
      constructor
      · constructor <;> ring
      · ring
    left_inv := by
      intro u
      apply Prod.ext
      · exact mul_div_cancel₀ _ hx
      · apply Prod.ext
        · exact mul_div_cancel₀ _ ha
        · simp only [projected]
          ring
    right_inv := by
      intro y
      apply Prod.ext
      · apply Prod.ext
        · exact mul_div_cancel_left₀ _ hx
        · simp only [projected]
          field_simp
          ring
      · exact mul_div_cancel_left₀ _ ha
  } : State ≃ₗ[ℝ] Section × ℝ)

/-- Convert a log-coordinate variation to the physical state variation. -/
def lift (x : ℝ) (u : State) : State := (x*u.1,u.2.1,u.2.2)

/-- Smooth dependence at a single return, with the variational equation
on the two transverse columns only. -/
structure Jet {m b : ℝ} (c : Cycle m b) (T : ℝ) where
  φ : State × ℝ → State
  solves : ∀ᶠ p in 𝓝 (c.state 0),
    Forward m b (fun t => φ (p,t)) ∧ φ (p,0) = p
  D : State × ℝ →L[ℝ] State
  deriv : HasStrictFDerivAt φ D (c.state 0,T)
  u : ℝ → State
  v : ℝ → State
  hu : Variation b T c.x u
  hv : Variation b T c.x v
  u₀ : u 0 = (1,0,0)
  v₀ : v 0 = (0,0,1)
  uT : D ((c.x 0,0,0),0) = lift (c.x 0) (u T)
  vT : D ((0,0,1),0) = lift (c.x 0) (v T)

theorem spectral_at {m b T r : ℝ} {c : Cycle m b} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hT : Shooting.fundamental c T)
    (hv : c.v 0 = 0) (ha : c.a 0 ≠ 0)
    (w : HighGain.Minors b T r c.x) (j : Jet c T) :
    ∃ s : SpectralJet c r, s.T = T ∧ s.A*s.D₀ - s.B*s.C = exp (-T) ∧
      s.φ = j.φ ∧ s.D = j.D ∧
      s.e = basis (c.x 0) (c.a 0) (tangent c 0).2.2 (c.eqs.1 0).1.ne' ha := by
  let g := (tangent c 0).2.2
  let z := projected (c.a 0) g
  have hx := (c.eqs.1 0).1.ne'
  let e := basis (c.x 0) (c.a 0) g hx ha
  have dt := det hT hv ha j.hu j.hv j.u₀ j.v₀
  obtain ⟨hr,hd,hs⟩ := gap hb hb' hT.1 w
  have char := root hT hv ha j.hu j.hv j.u₀ j.v₀ w hd
  refine ⟨⟨T,hT.1,?_,j.φ,j.solves,j.D,j.deriv,e,?_,(j.u T).1,(j.v T).1,
    z (j.u T),z (j.v T),?_,hr,dt.symm ▸ exp_pos _,char,?_⟩,rfl,dt,rfl,rfl,rfl⟩
  · simpa only [Cycle.state,Prod.mk.injEq,zero_add] using hT.2.1 0
  · change ((c.v 0*c.x 0/c.x 0,
        (tangent c 0).2.2-g/c.a 0*c.a 0),c.a 0/c.a 0) = ((0,0),1)
    rw [hv,zero_mul,zero_div,div_mul_cancel₀ _ ha,div_self ha]
    exact Prod.ext (Prod.ext rfl (sub_self g)) rfl
  · intro y
    have h : (e.symm (y,0),(0:ℝ)) =
        y.1 • (((c.x 0,0,0),0) : State × ℝ) + y.2 • (((0,0,1),0) : State × ℝ) := by
      change (((c.x 0*y.1,c.a 0*0,y.2+g*0),(0:ℝ)) : State × ℝ) = _
      simp [mul_comm]
    rw [h,map_add,map_smul,map_smul,j.uT,j.vT,map_add,map_smul,map_smul]
    have h₁ (u : State) : (e (lift (c.x 0) u)).1 = (u.1,z u) :=
      Prod.ext (mul_div_cancel_left₀ _ hx) rfl
    simp only [Prod.fst_add,Prod.smul_fst,h₁,Transverse.block]
    simp [mul_comm]
  · apply (mul_lt_mul_iff_left₀ hr).mp
    dsimp only [z,g] at dt char ⊢
    linarith only [char,dt,hs]


theorem at_crest {m b : ℝ} (c : Cycle m b) (hb : 0 < b) (hb' : b < 1) :
    ∃ d : Cycle m b, d.v 0 = 0 ∧ m < d.x 0 ∧ range d.state = range c.state := by
  obtain ⟨p,hp,s,hs⟩ := c.meets_plane hb hb'
  simp only [Cycle.state,start,Prod.mk.injEq] at hs
  obtain ⟨hx,hv,_⟩ := hs
  let X := fun t => c.x (t+s)
  let v := fun t => c.v (t+s)
  let a := fun t => c.a (t+s)
  have eq : ScalarCycle m b b 1 (1-b) X v a := by
    obtain ⟨pos,der,⟨T,hT,per⟩,i,j,h⟩ := c.eqs
    refine ⟨fun t => pos (t+s),?_,⟨T,hT,?_⟩,i-s,j-s,?_⟩
    · intro t
      obtain ⟨x,y,z⟩ := der (t+s)
      exact ⟨x.comp_add_const _ _,y.comp_add_const _ _,z.comp_add_const _ _⟩
    · intro t
      simp only [X,v,a,add_right_comm t T s]
      exact per (t+s)
    · simpa only [X,v,a,sub_add_cancel] using h
  let d : Cycle m b := ⟨X,v,a,eq⟩
  refine ⟨d,?_,?_,?_⟩
  · change c.v (0+s) = 0
    rw [zero_add,hv]
  · change m < c.x (0+s)
    rw [zero_add,hx]
    exact hp.1
  · ext q
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t+s,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t-s,show c.state (t-s+s) = _ by rw [sub_add_cancel]⟩

/-- Bridge the signed-minor criterion to attraction of every physical cycle. -/
theorem stability {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2)
    (multipliers : ∀ (c : Cycle m b) (T : ℝ), Shooting.fundamental c T →
      ∃ r : ℝ, Nonempty (HighGain.Minors b T r c.x))
    (smooth : ∀ (c : Cycle m b) (T : ℝ), Shooting.fundamental c T →
      c.v 0 = 0 → m < c.x 0 → Nonempty (Jet c T))
    (c : Cycle m b) : ∃ r : ℝ, RoundNine.cycles b m r ∧ (r < 1 → Attracts c) := by
  have hb1 : b < 1 := by linarith only [hb']
  obtain ⟨d,hv,hx,he⟩ := at_crest c hb hb1
  obtain ⟨T,ht,p,l⟩ := Cone.exists_least hm hb hb1 d.eqs
  have hT : Shooting.fundamental d T := ⟨ht,p,l⟩
  obtain ⟨r,⟨w⟩⟩ := multipliers d T hT
  obtain ⟨j⟩ := smooth d T hT hv hx
  have ha := ((Cone.crest hm hb hb1 d.eqs hv).resolve_left (fun h => hx.not_ge h.1.le)).2
  obtain ⟨s,_⟩ := spectral_at hb hb' hT hv ha.ne w j
  obtain ⟨f⟩ := s.toFlowJet
  obtain ⟨ch⟩ := f.chart
  refine ⟨r,⟨d,T,hT,⟨w⟩⟩,fun hr => ?_⟩
  have ad := ch.attracts hr
  unfold Attracts Tends at ad ⊢
  rwa [he] at ad

#print axioms gap
#print axioms spectral_at
#print axioms stability
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Exterior
