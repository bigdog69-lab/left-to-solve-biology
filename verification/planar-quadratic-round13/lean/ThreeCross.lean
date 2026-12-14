import ThreeScale
import TraceCross

/-!
# Crossing forced by an isolated cycle, and sharpness candidates

The crossing family changes rates only. Species exchange is a relabeling
and does not change the underlying directed reaction network.
-/
namespace Chemical.Three
open FourCycles Trace
noncomputable section

/-- A positive isolated cycle forces a transverse trace crossing
with strictly negative first focal coefficient on the same network. -/
theorem crosses {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) : ∃ b, Crossing (ordered b rs) := by
  obtain ⟨b,c,d,e,x,y,k,H⟩ := reduce hl ho
  refine ⟨b,?_⟩
  rcases H with ⟨p,s,_⟩|⟨p,s,_⟩
  · exact realize9 s.hx s.hy s.hk p.hc p.hd p.trace p.det s.rel
  · exact realize10 s.hx s.hy s.hk p.hc p.he p.trace p.det s.rel

theorem noCrossing {rs : List Reaction} (hl : rs.length ≤ 3)
    (hn : ∀ b, ¬ Crossing (ordered b rs)) : positiveCycles (flow rs) = ∅ := by
  by_contra h
  obtain ⟨b,hb⟩ := crosses hl (Set.nonempty_iff_ne_empty.mpr h)
  exact hn b hb

/-- Apply the positive diagonal change of variables to an arbitrary
positive nonconstant periodic solution, without isolation. -/
theorem Scale.orbit {rs : List Reaction} {g : Plane → Plane} {x y k : ℝ}
    (h : Scale rs g x y k) (ho : Trace.Orbit (flow rs)) : Trace.Orbit g := by
  obtain ⟨Γ,⟨z,hz,⟨r,s,hne⟩,⟨T,ht,hp⟩,rfl⟩,hpos⟩ := ho
  let w := fun t => ((z (t/k)).1/x,(z (t/k)).2/y)
  have hx := h.hx
  have hy := h.hy
  have hk := h.hk
  have he (t : ℝ) : (x*(w t).1,y*(w t).2) = z (t/k) := by simp [w,mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne']
  have hd (t : ℝ) : HasDerivAt w (g (w t)) t := by
    have hdt := (hz (t/k)).scomp t ((hasDerivAt_id' t).div_const k)
    have hv : flow rs (z (t/k)) = (x*k*(g (w t)).1,y*k*(g (w t)).2) :=
      (congrArg (flow rs) (he t).symm).trans (h.rel (w t))
    rw [hv] at hdt
    have h₁ : HasDerivAt (fun u => (z (u/k)).1) ((1/k)*(x*k*(g (w t)).1)) t := hdt.fst
    have h₂ : HasDerivAt (fun u => (z (u/k)).2) ((1/k)*(y*k*(g (w t)).2)) t := hdt.snd
    refine ((h₁.div_const x).prodMk (h₂.div_const y)).congr_deriv ?_
    apply Prod.ext <;> dsimp <;> field_simp
  refine ⟨_,⟨w,hd,⟨r*k,s*k,?_⟩,⟨T*k,mul_pos ht hk,?_⟩,rfl⟩,?_⟩
  · intro h'
    apply hne
    have hr := he (r*k)
    have hs := he (s*k)
    rw [h',mul_div_cancel_right₀ _ hk.ne'] at hr
    rw [mul_div_cancel_right₀ _ hk.ne'] at hs
    exact hr.symm.trans hs
  · intro t
    simp [w,add_div,hk.ne',hp _]
  · rintro _ ⟨t,rfl⟩
    have hp' := hpos _ (Set.mem_range_self (t/k))
    exact ⟨div_pos hp'.1 hx,div_pos hp'.2 hy⟩

/-- The exact network displayed in Banaji–Boros–Hofbauer §6. -/
def displayed (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : List Reaction :=
  [⟨.xx,(3,2),a,ha⟩, ⟨.xy,(0,0),b,hb⟩, ⟨.y,(1,1),c,hc⟩]

/-- No positive nonconstant periodic solution at any positive rates,
even if isolation is dropped. -/
theorem displayed_no_orbit (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Trace.Orbit (flow (displayed a b c ha hb hc)) := by
  let d := b/a
  have hd : 0 < d := div_pos hb ha
  let x := 2*c/b
  let y := 4*a*c/b^2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have h : Scale (displayed a b c ha hb hc) (sys9 1 d (-d)) x y (a*x) := by
    refine ⟨hx,hy,mul_pos ha hx,?_⟩
    intro z
    apply Prod.ext <;>
      norm_num [displayed,flow,term,counts,sys9,affineY,x,y,d] <;> field_simp <;> ring
  intro ho
  exact exclude9 zero_le_one hd.le (by unfold det9; linarith) (fun _ => by linarith)
    (by linarith) (h.orbit ho)

/-- Split the first channel to leave every product of size at most three.
Both lists realize the same polynomial vector field. -/
def witness (split : Bool) : List Reaction :=
  (if split then [⟨.xx,(3,0),1,by norm_num⟩, ⟨.xx,(2,1),1,by norm_num⟩]
   else [⟨.xx,(3,1),1,by norm_num⟩]) ++
   [⟨.xy,(0,1),1/2,by norm_num⟩, ⟨.y,(0,0),1/2,by norm_num⟩]

theorem witnessScale (b : Bool) : Scale (witness b) (sys9 0 (1/2) 0) 1 2 1 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro z
  cases b <;> apply Prod.ext <;> norm_num [witness,flow,term,counts,sys9,affineY] <;> ring

theorem witnessCrossing (b : Bool) : Crossing (witness b) := by
  have s := witnessScale b
  exact realize9 s.hx s.hy s.hk (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [det9]) s.rel

#print axioms Chemical.Three.crosses
#print axioms Chemical.Three.noCrossing
#print axioms Chemical.Three.displayed_no_orbit
#print axioms Chemical.Three.witnessCrossing
end
end Chemical.Three
