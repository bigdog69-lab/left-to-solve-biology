import ThreeAttracting
import FourCycles.FlightSlope

/-!
# Uniqueness from signed multipliers on the positive disk

An additional fixed point of a common return between two positive cycles
gives a positive periodic orbit, since every point of that orbit remains on
the horizontal chords of the outer cycle. Thus a strict negative integral of
the trace on each positive periodic orbit forces at most one positive cycle.
-/
namespace Chemical.Three
open FourCycles Set Confinement
noncomputable section

variable {F : FourCycles.Field}

theorem Attracting.swap (h : Attracting F) : Attracting (Horizontal.swap F) := by
  intro z T hT hz hp hpos hn hno
  let v := fun t => (z t).swap
  have hd : F.Solution v := by
    intro t
    have df := hz t
    have d₁ : HasDerivAt (fun s => (z s).1) ((Horizontal.swap F).eval (z t)).1 t := df.fst
    have d₂ : HasDerivAt (fun s => (z s).2) ((Horizontal.swap F).eval (z t)).2 t := df.snd
    refine (d₂.prodMk d₁).congr_deriv ?_
    apply Prod.ext <;> simp [v,Horizontal.swap,Horizontal.swapPoly,Field.eval,Poly.eval] <;> ring
  have hm : ∀ t ∈ Ioo 0 T, v t ≠ v 0 := fun t ht he => hno _ ht (Prod.swap_injective he)
  have hn' : ∃ s t, v s ≠ v t := ⟨T/2,0,hm _ ⟨by linarith,by linarith⟩⟩
  have ht (t : ℝ) : (Horizontal.swap F).trace (z t) = F.trace (v t) := by
    simp [Horizontal.swap,Horizontal.swapPoly,Field.trace,Poly.dx,Poly.dy,v]
    ring
  simp_rw [ht]
  exact h v T hT hd (hp.comp Prod.swap) (fun t => ⟨(hpos t).2,(hpos t).1⟩) hn' hm

private theorem innerImpossible {m : Plane} (L : Loop F)
    (ha : Attracting F) (hT : F.T (1,0) = 0)
    (hp : ∀ t, Pos (L.z t)) (hs : Surrounds (range L.z) m) (he : F.eval m = 0)
    (r : NestAnnulus.Radius L m)
    {a : ℝ} (h0 : 0 < a) (har : a < r.r) (hf : rayReturn F m a = a) : False := by
  have ho : F.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  have hh (x : ℝ) (hx : x ∈ Icc a r.r) : HasRay F m x :=
    disk_return ho hs he hT r.pos r.hit _ ⟨h0.trans_le hx.1,hx.2⟩
  let D := fun x => x - rayReturn F m x
  have hg (x : ℝ) (hx : x ∈ Icc a r.r) := ((hh x hx).regular he).1.differentiableAt
  have hd (x : ℝ) (hx : x ∈ Icc a r.r) : DifferentiableAt ℝ D x :=
    differentiableAt_id.sub (hg x hx)
  have hc (x : ℝ) (hx : x ∈ Icc a r.r) (hz : D x = 0) : 0 < deriv D x := by
    have hfix := (sub_eq_zero.mp hz).symm
    obtain ⟨Γ,hg',hr⟩ := (hh x hx).orbit he hfix
    obtain ⟨T,ht,z,hd',hper,hΓ,hno,hu⟩ := hr.multiplier
    have hmem : launch m x ∈ Γ ∩ markRay m := by rw [hg']; exact mem_singleton _
    obtain ⟨s, hs'⟩ : launch m x ∈ range z := by rw [hΓ]; exact hmem.1
    have hs'' : z s ∈ Perko.Chart.frame.chords L := hs'.symm ▸
      (r.interval x (h0.le.trans hx.1)).mpr hx.2
    have hp' (t : ℝ) : Pos (z t) := by
      have hch : z t ∈ Perko.Chart.frame.chords L := by
        rcases le_total s t with h|h
        · exact (Perko.Chart.frame.arc_chords_iff hT L
            (show F.ArcODE z s t from fun i _ => hd' i) (right_mem_Icc.mpr h)).mpr hs''
        · exact (Perko.Chart.frame.arc_chords_iff hT L
            (show F.ArcODE z t s from fun i _ => hd' i) (right_mem_Icc.mpr h)).mp hs''
      obtain ⟨u,v,hEq,_,hle,_⟩ := hch
      rw [Perko.Chart.height,Perko.Chart.height] at hEq
      rw [NestAnnulus.abscissa,NestAnnulus.abscissa] at hle
      exact ⟨(hp u).1.trans_le hle,hEq ▸ (hp u).2⟩
    have hm : ∃ u v, z u ≠ z v := ⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩
    rw [show deriv D x = 1 - deriv (rayReturn F m) x from
      ((hasDerivAt_id' x).sub (hg x hx).hasDerivAt).deriv,hu,sub_pos]
    exact Real.exp_lt_one_iff.mpr (ha z T ht hd' hper hp' hm hno)
  have hp' := Excursion.upcross har hd hc (by simp [D,hf])
  simp [D,periodic_fixed ho hs he hT r.pos r.hit] at hp'

theorem uniqueHorizontal {m : Plane} (ha : Attracting F) (ht : F.T (1,0) = 0)
    (h : ∀ p, Pos p → F.eval p = 0 → p = m) :
    (positiveCycles F.eval).encard ≤ 1 := by
  apply encard_le_one_iff.mpr
  intro Γ Λ hΓ hΛ
  obtain ⟨p,hp,hp',hs⟩ := mark hΓ
  obtain ⟨q,hq,hq',hr⟩ := mark hΛ
  obtain rfl := h p hp' hp.1
  have eq := h q hq' hq.1
  subst q
  obtain ⟨⟨⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩,hiso⟩,hpos⟩ := hΓ
  obtain ⟨⟨⟨w,hw,hk,⟨S,hS,hper'⟩,rfl⟩,hiso'⟩,hpos'⟩ := hΛ
  let L : Loop F := ⟨z,hz,hn,T,hT,hper⟩
  let M : Loop F := ⟨w,hw,hk,S,hS,hper'⟩
  have ho : F.PeriodicOrbit (range L.z) := ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩
  have ho' : F.PeriodicOrbit (range M.z) := ⟨w,hw,hk,⟨S,hS,hper'⟩,rfl⟩
  obtain ⟨r⟩ := NestAnnulus.radius L ht hp.1 hs
  obtain ⟨s⟩ := NestAnnulus.radius M ht hp.1 hr
  rcases lt_trichotomy r.r s.r with hh|hh|hh
  · exact (innerImpossible M ha ht (fun t => hpos' _ (mem_range_self t)) hr hp.1 s r.pos hh
      (periodic_fixed ho hs hp.1 ht r.pos r.hit)).elim
  · exact ho.eq_of_mem ho' r.hit (hh.symm ▸ s.hit)
  · exact (innerImpossible L ha ht (fun t => hpos _ (mem_range_self t)) hs hp.1 r s.pos hh
      (periodic_fixed ho' hr hp.1 ht s.pos s.hit)).elim

theorem uniqueVertical (ha : Attracting F) (ht : F.X.yy = 0)
    (h : ∀ p, Pos p → F.eval p = 0 → p = (1,1)) :
    (positiveCycles F.eval).encard ≤ 1 := by
  have hp : ∀ p, Pos p → Pos ((Horizontal.swapChange F).map p) := by
    intro p hp
    change Pos (Perko.Mat.apply ⟨0,1,1,0⟩ p + 0)
    simpa [Perko.Mat.apply,Pos] using And.intro hp.2 hp.1
  refine (countMap (Horizontal.swapChange F).toConjugacy hp).trans
    (uniqueHorizontal (m := (1,1)) ha.swap ?_ ?_)
  · simp [Field.T,Field.quad,Poly.quad,Poly.eval,Horizontal.swap,Horizontal.swapPoly,ht]
  intro z hz he
  have eq : F.eval z.swap = ((Horizontal.swap F).eval z).swap := by
    apply Prod.ext <;> simp [Horizontal.swap,Horizontal.swapPoly,Field.eval,Poly.eval] <;> ring
  exact Prod.swap_injective (h z.swap ⟨hz.2,hz.1⟩ (by rw [eq,he]; rfl))

theorem Nine.unique {c d e : ℝ} (h : Nine c d e) (ha : Attracting (f9 c d e)) :
    (positiveCycles (Trace.sys9 c d e)).encard ≤ 1 := by
  rw [← f9_eval]
  apply uniqueVertical ha rfl
  rintro ⟨x,y⟩ ⟨hx,hy⟩ he
  simp [f9,Field.eval,Poly.eval] at he
  have hz : Trace.det9 c d e * (x-1) * y = 0 := by
    unfold Trace.det9
    linear_combination he.2 - d*he.1
  have hx' : x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (show 0 < y from hy).ne')).resolve_left h.det.ne')
  subst x
  exact Prod.ext rfl (by dsimp; linarith only [he.1])

theorem Ten.unique {c d e : ℝ} (h : Ten c d e) (ha : Attracting (f10 c d e)) :
    (positiveCycles (Trace.sys10 c d e)).encard ≤ 1 := by
  rw [← f10_eval]
  apply uniqueVertical ha rfl
  rintro ⟨x,y⟩ ⟨hx,hy⟩ he
  simp [f10,Field.eval,Poly.eval] at he
  have hz : Trace.det10 c d e * (x-1) * (x+1) = 0 := by
    unfold Trace.det10
    linear_combination (1+c)*he.2 - e*he.1
  have hp : 0 < x+1 := by linarith [show 0 < x from hx]
  have hx' : x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    hp.ne')).resolve_left h.det.ne')
  subst x
  have heq : (1+c)*(y-1) = 0 := by linear_combination -he.1
  have hc : 0 < 1 + c := by linarith [h.hc]
  exact Prod.ext rfl (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hc.ne'))

#print axioms Chemical.Three.Nine.unique
#print axioms Chemical.Three.Ten.unique
end
end Chemical.Three
