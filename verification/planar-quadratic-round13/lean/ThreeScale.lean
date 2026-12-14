import Three
import Trace

/-!
# Positive scaling and normal forms of actual three-reaction networks

The change of variables is a conjugacy with constant time rescaling.
All positive isolated orbit images are carried injectively to positive
isolated orbit images. The same normalization works for arbitrary
positive real rates and unrestricted integer product complexes.
-/
namespace Chemical.Three
open FourCycles Set Trace
noncomputable section

theorem countMap {F G : FourCycles.Field} (e : Conjugacy F G)
    (hp : ∀ p, Pos p → Pos (e.map p)) :
    (positiveCycles F.eval).encard ≤ (positiveCycles G.eval).encard := by
  have h : Function.Injective (fun Γ : FourCycles.Orbit => e.map '' Γ) := by
    intro A B he
    exact e.map.injective.image_injective he
  rw [← h.encard_image (positiveCycles F.eval)]
  apply encard_mono
  rintro _ ⟨Γ,⟨⟨hΓ,U,hU,hsub,hi⟩,hpos⟩,rfl⟩
  refine ⟨⟨e.periodic hΓ,e.map '' U,e.map.isOpenMap U hU,image_mono hsub,?_⟩,?_⟩
  · rintro Λ hΛ ⟨p,hp',q,hq,rfl⟩
    have he : e.map.symm '' Λ = Γ := hi _ (e.symm.periodic hΛ)
      ⟨q,⟨e.map q,hp',e.map.symm_apply_apply _⟩,hq⟩
    change Λ = e.map '' Γ
    rw [← he, image_image]
    simp
  · rintro _ ⟨p,hp',rfl⟩
    exact hp _ (hpos _ hp')

theorem orderCount (rs : List Reaction) (b : Bool) :
    (positiveCycles (flow rs)).encard ≤ (positiveCycles (flow (ordered b rs))).encard := by
  cases b
  · exact le_rfl
  · rw [← network_eval rs,← network_eval (ordered true rs)]
    simp only [ordered,ite_true,flipped]
    apply countMap (Horizontal.swapChange _).toConjugacy
    intro p hp
    change Pos (Perko.Mat.apply ⟨0,1,1,0⟩ p + 0)
    simpa [Perko.Mat.apply,Pos] using And.intro hp.2 hp.1

/-- System (9) as a polynomial field. -/
def f9 (c d e : ℝ) : FourCycles.Field :=
  ⟨⟨1,-(1+c),0,0,c,0⟩,⟨d,e,0,0,-(d+e),0⟩⟩

/-- System (10) as a polynomial field. -/
def f10 (c d e : ℝ) : FourCycles.Field :=
  ⟨⟨1,-(1+c),0,0,0,c⟩,⟨d,-e,0,0,0,e-d⟩⟩

theorem f9_eval (c d e : ℝ) : (f9 c d e).eval = sys9 c d e := by
  funext z
  apply Prod.ext <;> simp [f9,sys9,affineY,Field.eval,Poly.eval] <;> ring

theorem f10_eval (c d e : ℝ) : (f10 c d e).eval = sys10 c d e := by
  funext z
  apply Prod.ext <;> simp [f10,sys10,affineY,Field.eval,Poly.eval] <;> ring

/-- Record an explicit change of variables suitable for rate perturbation. -/
structure Scale (rs : List Reaction) (g : Plane → Plane) (x y k : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hk : 0 < k
  rel : ∀ z : Plane, flow rs (x*z.1,y*z.2) = (x*k*(g z).1,y*k*(g z).2)

theorem transfer {rs : List Reaction} {G : FourCycles.Field} {x y k : ℝ}
    (h : Scale rs G.eval x y k)
    {Γ : FourCycles.Orbit} (hΓ : Γ ∈ positiveCycles (network rs).eval) (hs : Surrounds Γ (x,y))
    (hz : G.eval (1,1) = 0) :
    (1,1) ∈ G.good ∧ Trace.Orbit G.eval ∧
    (positiveCycles (flow rs)).encard ≤ (positiveCycles G.eval).encard := by
  let M : Perko.Mat := ⟨x,0,0,y⟩
  have hm : M.det ≠ 0 := by simpa [M,Perko.Mat.det] using (mul_pos h.hx h.hy).ne'
  let e : Conjugacy G (network rs) := {
    map := M.affine hm 0
    scale := k
    nz := h.hk.ne'
    df p := (M.affine_deriv hm 0 p).differentiableAt
    db := M.affine_symm_diff hm 0
    velocity z := by
      rw [(M.affine_deriv hm 0 z).fderiv,network_eval]
      change flow rs (M.apply z + 0) = k • (M.apply (G.eval z))
      apply Prod.ext <;> simp [M,Perko.Mat.apply,h.rel]
      <;> ring }
  have hp : ∀ p, Pos p → Pos (e.symm.map p) := by
    intro p hp
    let q := e.symm.map p
    have he : (x*q.1,y*q.2) = p := by
      have hh : M.apply q + 0 = p := e.map.apply_symm_apply p
      simpa [M,Perko.Mat.apply] using hh
    rw [← he] at hp
    exact ⟨pos_of_mul_pos_right hp.1 h.hx.le,pos_of_mul_pos_right hp.2 h.hy.le⟩
  have he : e.symm.map (x,y) = (1,1) := by
    have hr : e.map (1,1) = (x,y) := by
      change M.apply (1,1) + 0 = _
      simp [M,Perko.Mat.apply]
    rw [← hr]
    exact e.map.symm_apply_apply _
  have ht := Conjugacy.surrounds_map e.symm.map hs
  rw [he] at ht
  obtain ⟨z,hz',hne,⟨T,hT,hper⟩,he'⟩ := e.symm.periodic (Γ := Γ) hΓ.1.1
  have hs' : Surrounds (range z) (1,1) := by rwa [he']
  have hg := enclosed_good (L := ⟨z,hz',hne,T,hT,hper⟩) hs' hz
  refine ⟨hg,⟨_,e.symm.periodic (Γ := Γ) hΓ.1.1,?_⟩,?_⟩
  · rintro _ ⟨p,hp',rfl⟩
    exact hp _ (hΓ.2 _ hp')
  · rw [← network_eval rs]
    exact countMap e.symm hp

structure Nine (c d e : ℝ) : Prop where
  hc : 0 ≤ c
  hd : 0 < d
  trace : 0 < 1-c-d
  focus : (1-c-d)^2 < 4*det9 c d e
  arith : 0 < c → 0 < d+e → e = 0 ∨ (1+c)*(d+e) ≤ c*d
  hint : 0 < c → e ≤ 0

/-- The actual Jacobian determinant in the tenth case is twice det10. -/
structure Ten (c d e : ℝ) : Prop where
  hc : 0 < c
  hd : 0 ≤ d
  hed : d ≤ e
  he : 0 < e
  trace : 0 < 1-c-e
  focus : (1-c-e)^2 < 8*det10 c d e

theorem Nine.det {c d e : ℝ} (h : Nine c d e) : 0 < det9 c d e := by
  linarith only [h.focus,sq_nonneg (1-c-d)]

theorem Ten.det {c d e : ℝ} (h : Ten c d e) : 0 < det10 c d e := by
  linarith only [h.focus,sq_nonneg (1-c-e)]

/-- The numbers B,U are the positive reaction fluxes from the mixed
source and the low-degree source at the equilibrium. The destination
of X+Y is (j,n). The destination of the last reaction is (m,l). -/
private structure Rows (rs : List Reaction) (x y : ℝ) (v : Bool) where
  k : ℝ
  B : ℝ
  D : ℝ
  U : ℝ
  j : ℕ
  n : ℕ
  m : ℕ
  l : ℕ
  hk : 0 < k
  hB : 0 < B
  hD : 0 ≤ D
  hU : 0 < U
  he : ∀ z : Plane, flow rs (x*z.1,y*z.2) =
    (x*k*z.1^2 + B*(j-1:ℝ)*z.1*z.2 + U*m*(if v then z.2 else 1),
     D*z.1^2 + B*(n-1:ℝ)*z.1*z.2 + U*((l:ℝ)-(if v then 1 else 0))*(if v then z.2 else 1))

private theorem rows {a b u : Reaction} {x y : ℝ}
    (ha : a.src = .xx) (hb : b.src = .xy) (hu : u.src = .y ∨ u.src = .empty)
    (hA : 2 < a.dst.1) (hx : 0 < x) (hy : 0 < y) :
    ∃ (v : Bool) (R : Rows [a,b,u] x y v), R.D = a.rate*x^2*a.dst.2 := by
  have har := a.pos
  have hbr := b.pos
  have hur := u.pos
  have ha' : 0 < (a.dst.1:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hA)
  let k := a.rate*x*((a.dst.1:ℝ)-2)
  let B := b.rate*x*y
  let D := a.rate*x^2*a.dst.2
  rcases hu with hu|hu
  · refine ⟨true,⟨k,B,D,u.rate*y,b.dst.1,b.dst.2,u.dst.1,u.dst.2,
      by unfold k; positivity, by unfold B; positivity,by unfold D; positivity,by positivity,?_⟩,rfl⟩
    intro z
    apply Prod.ext <;> simp [flow,term,ha,hb,hu,counts,k,B,D] <;> ring
  · refine ⟨false,⟨k,B,D,u.rate,b.dst.1,b.dst.2,u.dst.1,u.dst.2,
      by unfold k; positivity, by unfold B; positivity,by unfold D; positivity,hur,?_⟩,rfl⟩
    intro z
    apply Prod.ext <;> simp [flow,term,ha,hb,hu,counts,k,B,D] <;> ring

private theorem balance {rs : List Reaction} {x y : ℝ} {v : Bool}
    (R : Rows rs x y v) (hx : 0 < x) (hy : 0 < y) (he : flow rs (x,y) = 0) :
    ∃ c d E : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ R.j = 0 ∧
      R.B = x*R.k*(1+c) ∧ R.D = y*R.k*d ∧ R.B*(R.n-1:ℝ) = y*R.k*E ∧
      R.U*R.m = x*R.k*c ∧
      R.U*((R.l:ℝ)-(if v then 1 else 0)) = -(y*R.k)*(d+E) := by
  have hxk := mul_pos hx R.hk
  have hyk := mul_pos hy R.hk
  let c := R.U*R.m/(x*R.k)
  let d := R.D/(y*R.k)
  let E := R.B*(R.n-1:ℝ)/(y*R.k)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg R.hU.le (Nat.cast_nonneg _)) hxk.le
  have hd : 0 ≤ d := div_nonneg R.hD hyk.le
  have hc' : R.U*R.m = x*R.k*c := (mul_div_cancel₀ _ hxk.ne').symm
  have hd' : R.D = y*R.k*d := (mul_div_cancel₀ _ hyk.ne').symm
  have hE' : R.B*(R.n-1:ℝ) = y*R.k*E := (mul_div_cancel₀ _ hyk.ne').symm
  have h := R.he (1,1)
  simp only [mul_one, one_pow, ite_self, he, Prod.zero_eq_mk, Prod.mk.injEq] at h
  have hj : R.j = 0 := by
    by_contra hn
    have h₁ : (1:ℝ) ≤ R.j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith only [h.1,hxk,mul_nonneg R.hB.le (sub_nonneg.mpr h₁),
      mul_nonneg R.hU.le (Nat.cast_nonneg (α := ℝ) R.m)]
  refine ⟨c,d,E,hc,hd,hj,?_,hd',hE',hc',?_⟩
  · rw [hj,Nat.cast_zero] at h
    linarith only [h.1,hc']
  · linarith only [h.2,hd',hE']

private theorem arithmetic {rs : List Reaction} {x y c d e : ℝ}
    (R : Rows rs x y true) (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (hB : R.B = x*R.k*(1+c)) (hE : R.B*(R.n-1:ℝ) = y*R.k*e)
    (hm : R.U*R.m = x*R.k*c) (hl : R.U*((R.l:ℝ)-1) = -(y*R.k)*(d+e))
    (hc : 0 < c) (hp : 0 < d+e) :
    e ≤ 0 ∧ (e = 0 ∨ (1+c)*(d+e) ≤ c*d) := by
  have h₀ : R.l = 0 := by
    by_contra hn
    have h₁ : (1:ℝ) ≤ R.l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hh := mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hy R.hk)) hp
    exact hh.not_ge (hl ▸ mul_nonneg R.hU.le (sub_nonneg.mpr h₁))
  have h₁ : 1 ≤ R.m := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h₁
    rw [h₁,Nat.cast_zero,mul_zero] at hm
    exact (mul_pos (mul_pos hx R.hk) hc).ne hm
  rw [h₀,Nat.cast_zero] at hl
  have hk := R.hk
  apply integer_sign (ρ := x/y) (n := R.n) hd (div_pos hx hy) h₁ _ _ hc
  · field_simp
    apply mul_left_cancel₀ hk.ne'
    linear_combination (R.m:ℝ) * hl + hm
  · field_simp
    apply mul_left_cancel₀ hk.ne'
    linear_combination ((R.n:ℝ)-1) * hB - hE

/-- The alternatives include the strict trace and focus constraints,
the integral restriction, rate-scale data and the orbit count bound. -/
def Reduced (rs : List Reaction) (N : ℕ∞) : Prop :=
  ∃ c d e x y k : ℝ,
    (Nine c d e ∧ Scale rs (sys9 c d e) x y k ∧
      N ≤ (positiveCycles (sys9 c d e)).encard) ∨
    (Ten c d e ∧ Scale rs (sys10 c d e) x y k ∧
      N ≤ (positiveCycles (sys10 c d e)).encard)

private theorem reduceRows {rs : List Reaction} {x y : ℝ} {v : Bool}
    (R : Rows rs x y v) (hx : 0 < x) (hy : 0 < y)
    (he : (network rs).eval (x,y) = 0)
    {Γ : FourCycles.Orbit} (hΓ : Γ ∈ positiveCycles (network rs).eval) (hs : Surrounds Γ (x,y))
    {N : ℕ∞} (hN : N ≤ (positiveCycles (flow rs)).encard) : 0 < R.D ∧ Reduced rs N := by
  rw [network_eval] at he
  obtain ⟨c,d,E,hc,hd,hj,hB,hD,hE,hm,hl⟩ := balance R hx hy he
  have hk := R.hk
  cases v
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hl
    let e := -E
    have hed : d ≤ e := by
      have hh := (mul_nonneg R.hU.le (Nat.cast_nonneg (α := ℝ) R.l))
      rw [hl] at hh
      have := nonpos_of_mul_nonneg_right hh (neg_neg_of_pos (mul_pos hy hk))
      unfold e
      linarith
    have sc : Scale rs (f10 c d e).eval x y R.k := by
      refine ⟨hx,hy,hk,?_⟩
      intro z
      rw [R.he,f10_eval]
      simp only [Bool.false_eq_true,ite_false,sub_zero,mul_one,hj,Nat.cast_zero,zero_sub,
        mul_neg,hm,hl,hD,hE]
      apply Prod.ext <;> simp [sys10,affineY,e,hB] <;> ring
    obtain ⟨fg,po,bnd⟩ := transfer sc hΓ hs (by simp [f10,Field.eval,Poly.eval]; ring)
    have fc : (1-c-e)^2 < 8 * det10 c d e := by
      have hg := fg.2
      simp [f10,Field.trace,Field.det,Poly.dx,Poly.dy] at hg
      unfold det10
      linarith only [hg]
    have hdet : 0 < det10 c d e := by linarith only [fc,sq_nonneg (1-c-e)]
    rw [f10_eval] at po bnd sc
    obtain ⟨hc',he',ht⟩ := necessary10 hc hd hed hdet po
    have hd' : 0 < d := by
      rcases hd.eq_or_lt with hd'|hd'
      · rw [← hd'] at hdet
        simp [det10] at hdet
        linarith
      exact hd'
    refine ⟨by rw [hD]; positivity, ?_⟩
    exact ⟨c,d,e,x,y,R.k,Or.inr ⟨⟨hc',hd,hed,he',ht,fc⟩,sc,hN.trans bnd⟩⟩
  · simp only [ite_true] at hl
    have sc : Scale rs (f9 c d E).eval x y R.k := by
      refine ⟨hx,hy,hk,?_⟩
      intro z
      rw [R.he,f9_eval]
      simp only [ite_true,hj,Nat.cast_zero,zero_sub,mul_neg,mul_one,hm,hl,hD,hE]
      apply Prod.ext <;> simp [sys9,affineY,hB] <;> ring
    obtain ⟨fg,po,bnd⟩ := transfer sc hΓ hs (by simp [f9,Field.eval,Poly.eval])
    have fc : (1-c-d)^2 < 4 * det9 c d E := by
      have hg := fg.2
      simp [f9,Field.trace,Field.det,Poly.dx,Poly.dy] at hg
      unfold det9
      linarith only [hg]
    have hdet : 0 < det9 c d E := by linarith only [fc,sq_nonneg (1-c-d)]
    have hi := arithmetic R hx hy hd hB hE hm hl
    have hint : 0 < c → E ≤ 0 := by
      intro hc'
      rcases le_or_gt (d+E) 0 with hn|hp
      · linarith
      exact (hi hc' hp).1
    rw [f9_eval] at po bnd sc
    obtain ⟨hd',ht⟩ := necessary9 hc hd hdet hint po
    refine ⟨by rw [hD]; positivity, ?_⟩
    exact ⟨c,d,E,x,y,R.k,Or.inl ⟨⟨hc,hd',ht,fc,fun ha hb => (hi ha hb).2,hint⟩,sc,hN.trans bnd⟩⟩

/-- Starting from only a list of at most three directed channels and
a positive isolated orbit, derive a normalized system satisfying the
strict inequalities, together with a bound for all the original cycles. -/
theorem reduceWithProduct {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) :
    ∃ (b : Bool) (a : Reaction), a ∈ ordered b rs ∧ a.src = .xx ∧ 2 < a.dst.1 ∧
      0 < a.dst.2 ∧ Reduced (ordered b rs) (positiveCycles (flow rs)).encard := by
  obtain ⟨b,a,j,u,hp,ha,hj,hu,hD⟩ := classify hl ho
  have h := ordered_cycle (cycle_network ho) b
  have hn := orderCount rs b
  rw [flow_perm hp] at hn
  rw [network_perm hp] at h
  obtain ⟨Γ,hΓ⟩ := h
  obtain ⟨⟨x,y⟩,hm,⟨hx,hy⟩,hs⟩ := mark hΓ
  obtain ⟨v,R,hR⟩ := rows ha hj hu hD hx hy
  obtain ⟨hpos,core⟩ := reduceRows R hx hy hm.1 hΓ hs hn
  rw [hR] at hpos
  have hpos' : (0:ℝ) < a.dst.2 := pos_of_mul_pos_right hpos
    (mul_nonneg a.pos.le (sq_nonneg _))
  refine ⟨b,a,hp.mem_iff.mpr List.mem_cons_self,ha,hD,by exact_mod_cast hpos',?_⟩
  suffices hh : Reduced [a,j,u] (positiveCycles (flow rs)).encard by
    have replace {g : Plane → Plane} {x y k : ℝ} (hs : Scale [a,j,u] g x y k) :
        Scale (ordered b rs) g x y k :=
      ⟨hs.hx,hs.hy,hs.hk,by rw [flow_perm hp]; exact hs.rel⟩
    obtain ⟨c,d,e,x,y,k,H⟩ := hh
    refine ⟨c,d,e,x,y,k,?_⟩
    rcases H with ⟨hv,ht,hu⟩|⟨hv,ht,hu⟩
    · exact Or.inl ⟨hv,replace ht,hu⟩
    · exact Or.inr ⟨hv,replace ht,hu⟩
  exact core

theorem reduce {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) :
    ∃ b : Bool, Reduced (ordered b rs) (positiveCycles (flow rs)).encard := by
  obtain ⟨b,_,_,_,_,_,h⟩ := reduceWithProduct hl ho
  exact ⟨b,h⟩

/-- Even a single isolated positive cycle needs a fourth channel if
every product contains at most three molecules. -/
theorem boundedFour {rs : List Reaction} (h : ∀ a ∈ rs, a.dst.1 + a.dst.2 ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) : 4 ≤ rs.length := by
  by_contra! hn
  obtain ⟨b,a,ha,_,hx,hy,_⟩ := reduceWithProduct (by omega) ho
  have hh : a.dst.1 + a.dst.2 ≤ 3 := by
    cases b
    · exact h a ha
    · change a ∈ rs.map flip at ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      simpa [flip,add_comm] using h q hq
  omega

#print axioms Chemical.Three.boundedFour
#print axioms Chemical.Three.reduce
end
end Chemical.Three
