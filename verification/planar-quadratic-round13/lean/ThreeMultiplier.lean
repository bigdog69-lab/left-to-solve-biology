import ThreeAnnulus
import ThreeSharp

/-!
# Strictly attracting cycles in the original coordinates

The trace of the velocity derivative transforms by the time scale k.
Changing variables in the trace integral shows that the nontrivial
Floquet multiplier is preserved by the diagonal normalization.
-/
namespace Chemical.Three
open FourCycles Set
noncomputable section

/-- Symmetric finite differences give exact partial derivatives for
quadratic polynomials, so we can use just the velocity identity. -/
theorem Scale.trace {rs : List Reaction} {G : FourCycles.Field} {x y k : ℝ}
    (h : Scale rs G.eval x y k) (z : Plane) :
    (network rs).trace (x*z.1,y*z.2) = k*G.trace z := by
  have rel := h.rel
  rw [←network_eval] at rel
  have a := congrArg Prod.fst (rel (z.1+1,z.2))
  have b := congrArg Prod.fst (rel (z.1-1,z.2))
  have c := congrArg Prod.snd (rel (z.1,z.2+1))
  have d := congrArg Prod.snd (rel (z.1,z.2-1))
  apply mul_left_cancel₀ (show 2*x*y ≠ 0 from (mul_pos (mul_pos zero_lt_two h.hx) h.hy).ne')
  simp only [Field.eval,Field.trace,Poly.eval,Poly.dx,Poly.dy] at a b c d ⊢
  linear_combination y*a - y*b + x*c - x*d

theorem Scale.attracting {rs : List Reaction} {G : FourCycles.Field} {x y k : ℝ}
    (h : Scale rs G.eval x y k) (ha : Attracting G) : Attracting (network rs) := by
  intro z T ht hz hp hpos hn hno
  let w := fun t => ((z (t/k)).1/x,(z (t/k)).2/y)
  have hx := h.hx
  have hy := h.hy
  have hk := h.hk
  have he (t : ℝ) : (x*(w t).1,y*(w t).2) = z (t/k) := by
    simp [w,mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne']
  have hd (t : ℝ) : HasDerivAt w (G.eval (w t)) t := by
    have hdt := (hz (t/k)).scomp t ((hasDerivAt_id' t).div_const k)
    have hv : flow rs (z (t/k)) = (x*k*(G.eval (w t)).1,y*k*(G.eval (w t)).2) :=
      (congrArg (flow rs) (he t).symm).trans (h.rel (w t))
    rw [network_eval,hv] at hdt
    have h₁ : HasDerivAt (fun u => (z (u/k)).1) ((1/k)*(x*k*(G.eval (w t)).1)) t := hdt.fst
    have h₂ : HasDerivAt (fun u => (z (u/k)).2) ((1/k)*(y*k*(G.eval (w t)).2)) t := hdt.snd
    refine ((h₁.div_const x).prodMk (h₂.div_const y)).congr_deriv ?_
    apply Prod.ext <;> dsimp <;> field_simp
  have hper : Function.Periodic w (k*T) := by
    intro t
    simp [w,add_div,hk.ne',hp _]
  have hpp (t : ℝ) : Pos (w t) :=
    ⟨div_pos (hpos _).1 hx,div_pos (hpos _).2 hy⟩
  have hret (t : ℝ) (ht' : t ∈ Ioo 0 (k*T)) : w t ≠ w 0 := by
    intro h'
    have hh := he t
    rw [h',he,zero_div] at hh
    exact hno (t/k) ⟨div_pos ht'.1 hk,(div_lt_iff₀ hk).mpr ((mul_comm k T) ▸ ht'.2)⟩ hh.symm
  have hT := mul_pos hk ht
  have hn' : ∃ s t, w s ≠ w t := ⟨k*T/2,0,hret _ ⟨by linarith,by linarith⟩⟩
  have hs := ha w (k*T) hT hd hper hpp hn' hret
  have htr (t : ℝ) : (network rs).trace (z t) = k * G.trace (w (k*t)) := by
    rw [←h.trace,he,mul_div_cancel_left₀ _ hk.ne']
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := T)
    (fun t => G.trace (w t)) k
  simp only [smul_eq_mul,mul_zero] at hi
  simp_rw [htr,intervalIntegral.integral_const_mul]
  exact hi.trans_lt hs

theorem ordered_attracting {rs : List Reaction} {b : Bool}
    (h : Attracting (network (ordered b rs))) : Attracting (network rs) := by
  cases b
  · exact h
  · simp only [ordered,ite_true,flipped] at h
    exact h.swap

/-- This statement quantifies over every primitive positive periodic
solution, internally within the same field as the given limit cycle. -/
theorem Attracting.multiplier {F : FourCycles.Field} (ha : Attracting F)
    {z : ℝ → Plane} {T : ℝ} (ht : 0 < T) (hz : F.Solution z)
    (hp : Function.Periodic z T) (hpos : ∀ t, Pos (z t))
    (hno : ∀ t ∈ Ioo 0 T, z t ≠ z 0) :
    Real.exp (∫ t in 0..T, F.trace (z t)) ∈ Ioo 0 1 := by
  have hn : ∃ s t, z s ≠ z t := ⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (ha z T ht hz hp hpos hn hno)⟩

#print axioms Chemical.Three.Scale.attracting
#print axioms Chemical.Three.ordered_attracting
end
end Chemical.Three
