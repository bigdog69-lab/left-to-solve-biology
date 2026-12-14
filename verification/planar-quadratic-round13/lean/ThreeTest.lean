import ThreeSharp
import Mathlib.Data.List.Perm.Basic

/-!
# Eliminating all rate variables from the three-channel problem

Let (u,v), (-1,j), and (m,t) be the changes, in order of source
2X, X+Y and Y or the empty complex. The signs of the three minors
and one strict linear comparison are enough to decide oscillation.
-/
namespace Chemical.Three
open FourCycles Trace
noncomputable section

def Signs (u v j m t : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ 0 < v+u*j ∧ m*j+t < 0 ∧ m*(v+u*j) < -u*(m*j+t)

/-- This test involves only sources and products. Every arithmetic
quantity is integer-valued, cast to ℝ for the comparison with fluxes. -/
def Pass (rs : List Reaction) : Prop :=
  ∃ (b : Bool) (s : Source) (A B U : ℕ × ℕ), (s = .y ∨ s = .empty) ∧
    (skeleton (ordered b rs)).Perm [(.xx,A),(.xy,B),(s,U)] ∧ B.1 = 0 ∧
    Signs (A.1-2:ℝ) A.2 (B.2-1:ℝ) U.1 ((U.2:ℝ)-(counts s).2)

private theorem necessary {A B C X Y c d e u v j m t : ℝ} {n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hX : 0 < X) (hY : 0 < Y)
    (hc : 0 ≤ c) (hlt : c < 1) (hd : 0 < d) (hdet : 0 < (1+c)*d+e)
    (h : ∀ z : ℝ,
      (A*u*z^2+B*((n:ℝ)-1)*z+C*m, A*v*z^2+B*j*z+C*t) =
      (X*(z^2-(1+c)*z+c), Y*(d*z^2+e*z-(d+e)))) :
    n = 0 ∧ Signs u v j m t := by
  have h₀ := Prod.mk.inj (h 0)
  have h₁ := Prod.mk.inj (h 1)
  have h₂ := Prod.mk.inj (h (-1))
  have hu : A*u = X := by linear_combination h₁.1/2 + h₂.1/2 - h₀.1
  have hv : A*v = Y*d := by linear_combination h₁.2/2 + h₂.2/2 - h₀.2
  have hn : B*((n:ℝ)-1) = -X*(1+c) := by linear_combination h₁.1/2 - h₂.1/2
  have hj : B*j = Y*e := by linear_combination h₁.2/2 - h₂.2/2
  have hm : C*m = X*c := by linear_combination h₀.1
  have hN : n = 0 := by
    by_contra hh
    have ht : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
    have hpos : 0 < X*(1+c) := by positivity
    linarith only [hn,hpos,mul_nonneg hB.le (sub_nonneg.mpr ht)]
  rw [hN,Nat.cast_zero] at hn
  have hb : B = X*(1+c) := by linarith
  have hU := pos_of_mul_pos_right (hu.trans_gt hX) hA.le
  have hV := pos_of_mul_pos_right (hv.trans_gt (mul_pos hY hd)) hA.le
  have hD : 0 < v+u*j := by
    have hh : A*(1+c)*(v+u*j) = Y*((1+c)*d+e) := by
      linear_combination (1+c)*hv + (1+c)*j*hu - j*hb + hj
    exact pos_of_mul_pos_right (hh.trans_gt (mul_pos hY hdet)) (by positivity)
  have hz : C*(m*j+t) = -A*(v+u*j) := by
    linear_combination h₁.2 - j*hb + j*hm + j*hu
  have hZ : m*j+t < 0 := neg_of_mul_neg_right
    (hz.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) hD)) hC.le
  refine ⟨hN,hU,hV,hD,hZ,?_⟩
  have hh : C*m < A*u := by rw [hm,hu]; exact (mul_lt_of_lt_one_right hX hlt)
  apply lt_of_mul_lt_mul_left _ hA.le
  calc
    A*(m*(v+u*j)) = C*m*(-(m*j+t)) := by linear_combination m*hz
    _ < A*u*(-(m*j+t)) := mul_lt_mul_of_pos_right hh (neg_pos.mpr hZ)
    _ = A*(-u*(m*j+t)) := by ring

private theorem slice {a b u : Reaction} (ha : a.src = .xx) (hb : b.src = .xy)
    (hu : u.src = .y ∨ u.src = .empty)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ z : ℝ,
    flow [a,b,u] (x*z,y) =
    (A*(a.dst.1-2:ℝ)*z^2+B*(b.dst.1-1:ℝ)*z+C*u.dst.1,
     A*a.dst.2*z^2+B*(b.dst.2-1:ℝ)*z+C*((u.dst.2:ℝ)-(counts u.src).2)) := by
  refine ⟨a.rate*x^2,b.rate*x*y,u.rate*y^(counts u.src).2,
    mul_pos a.pos (sq_pos_of_pos hx),mul_pos (mul_pos b.pos hx) hy,
    mul_pos u.pos (pow_pos hy _),?_⟩
  intro z
  rcases hu with hu|hu <;> apply Prod.ext <;>
    simp [flow,term,ha,hb,hu,counts] <;> ring

private theorem necessaryList {rs : List Reaction} {a b u : Reaction}
    (hs : rs.Perm [a,b,u]) (ha : a.src = .xx) (hb : b.src = .xy)
    (hu : u.src = .y ∨ u.src = .empty) {N : ℕ∞} (hr : Reduced rs N) :
    b.dst.1 = 0 ∧ Signs (a.dst.1-2:ℝ) a.dst.2 (b.dst.2-1:ℝ) u.dst.1
      ((u.dst.2:ℝ)-(counts u.src).2) := by
  obtain ⟨c,d,e,x,y,k,H⟩ := hr
  rcases H with ⟨h,s,_⟩|⟨h,s,_⟩
  · obtain ⟨A,B,C,hA,hB,hC,hg⟩ := slice ha hb hu s.hx s.hy
    apply necessary hA hB hC (mul_pos s.hx s.hk) (mul_pos s.hy s.hk) h.hc
      (by linarith [h.trace,h.hd]) h.hd h.det
    intro z
    rw [←hg,←flow_perm hs]
    have he := s.rel (z,1)
    simp only [mul_one] at he
    rw [he]
    apply Prod.ext <;> simp only [sys9,affineY] <;> ring
  · obtain ⟨A,B,C,hA,hB,hC,hg⟩ := slice ha hb hu s.hx s.hy
    have hd : 0 < d := by
      have hd := h.det
      unfold det10 at hd
      apply pos_of_mul_pos_right (a := 1+c) _ (by linarith [h.hc])
      linarith [h.he]
    apply necessary (e := -e) hA hB hC (mul_pos s.hx s.hk) (mul_pos s.hy s.hk) h.hc.le
      (by linarith [h.trace,h.he]) hd (by simpa [det10,sub_eq_add_neg] using h.det)
    intro z
    rw [←hg,←flow_perm hs]
    have he := s.rel (z,1)
    simp only [mul_one] at he
    rw [he]
    apply Prod.ext <;> simp only [sys10,affineY] <;> ring

private theorem order_skeleton {rs ts : List Reaction} (h : skeleton rs = skeleton ts)
    (b : Bool) : skeleton (ordered b rs) = skeleton (ordered b ts) := by
  cases b
  · exact h
  · have he := congrArg (List.map (fun q : Source × (ℕ × ℕ) => (turn q.1,q.2.swap))) h
    simpa [skeleton,ordered,List.map_map,Function.comp_def,flip] using he

theorem passes {rs : List Reaction} (hl : rs.length ≤ 3) (ho : Oscillates rs) : Pass rs := by
  obtain ⟨ts,ht,h⟩ := ho
  have htl : ts.length ≤ 3 := by
    have he : ts.length = rs.length := by simpa [skeleton] using congrArg List.length ht
    exact he.trans_le hl
  obtain ⟨b,a,j,u,hp,ha,hj,hu,_⟩ := classify htl h
  have h₀ := ordered_cycle (cycle_network h) b
  have h₁ : (positiveCycles (flow (ordered b ts))).Nonempty := by
    simpa [HasCycle,network_eval] using h₀
  have hlen : (ordered b ts).length ≤ 3 := by rw [hp.length_eq]; simp
  obtain ⟨v,w,hw,hw',_,_,hR⟩ := reduceWithProduct hlen h₁
  cases v
  · refine ⟨b,u.src,a.dst,j.dst,u.dst,hu,?_,necessaryList hp ha hj hu hR⟩
    rw [←order_skeleton ht]
    simpa [skeleton,ha,hj] using hp.map (fun r => (r.src,r.dst))
  · have hq := (hp.map flip).mem_iff.mp hw
    rcases hu with hu|hu <;> simp at hq <;> rcases hq with rfl|rfl|rfl <;>
      simp [flip,turn,ha,hj,hu] at hw'

private theorem chooseFlux {u v j m t : ℝ} (h : Signs u v j m t) (hm : 0 ≤ m) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 ≤ c ∧ c < 1 ∧
      A*u = 1 ∧ C*m = c ∧ C*t = -(A*v+(1+c)*j) ∧ 0 < A*v+j := by
  obtain ⟨hu,hv,hD,hZ,hb⟩ := h
  let A := 1/u
  let C := A*(v+u*j)/(-(m*j+t))
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := div_pos (mul_pos hA hD) (neg_pos.mpr hZ)
  have ha : A*u = 1 := one_div_mul_cancel hu.ne'
  have he : C*(-(m*j+t)) = A*(v+u*j) := div_mul_cancel₀ _ (neg_pos.mpr hZ).ne'
  refine ⟨A,C,C*m,hA,hC,mul_nonneg hC.le hm,?_,ha,rfl,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (neg_pos.mpr hZ).le
    calc
      -(m*j+t)*(C*m) = A*(m*(v+u*j)) := by linear_combination m*he
      _ < A*(-u*(m*j+t)) := mul_lt_mul_of_pos_left hb hA
      _ = -(m*j+t)*1 := by linear_combination -(m*j+t)*ha
  · linear_combination -he - j*ha
  · have hh : A*v+j = A*(v+u*j) := by linear_combination -j*ha
    rw [hh]
    exact mul_pos hA hD

private theorem height {c d : ℝ} (hc : c < 1) (hd : 0 < d) :
    ∃ y : ℝ, 0 < y ∧ 0 < 1-c-d/y := by
  refine ⟨2*d/(1-c),div_pos (by positivity) (by linarith),?_⟩
  have he : d/(2*d/(1-c)) = (1-c)/2 := by field_simp
  linarith

private theorem construct {s : Source} {A B U : ℕ × ℕ} (hs : s = .y ∨ s = .empty)
    (hb : B.1 = 0)
    (h : Signs (A.1-2:ℝ) A.2 (B.2-1:ℝ) U.1 ((U.2:ℝ)-(counts s).2)) :
    ∃ rs : List Reaction, skeleton rs = [(.xx,A),(.xy,B),(s,U)] ∧ Crossing rs := by
  obtain ⟨a,u,c,ha,hu,hc,hc',hA,hU,hE,hD⟩ := chooseFlux h (Nat.cast_nonneg _)
  have hB : 0 < 1+c := by positivity
  have hv : 0 < (A.2:ℝ) := h.2.1
  rcases hs with rfl|rfl
  · simp only [counts] at hE
    obtain ⟨y,hy,ht⟩ := height hc' (mul_pos ha hv)
    refine ⟨[⟨.xx,A,a,ha⟩,⟨.xy,B,(1+c)/y,div_pos hB hy⟩,⟨.y,U,u/y,div_pos hu hy⟩],rfl,?_⟩
    apply realize9 (x := 1) (k := 1) (e := (1+c)*(B.2-1:ℝ)/y)
      zero_lt_one hy zero_lt_one hc (div_pos (mul_pos ha hv) hy) ht
    · unfold det9
      have hg := div_pos (mul_pos hB hD) hy
      convert hg using 1
      ring
    intro z
    apply Prod.ext <;> simp [flow,term,counts,sys9,affineY,hb]
    · field_simp
      linear_combination z.1^2*hA + z.2*hU
    · field_simp
      linear_combination z.2*hE
  · simp only [counts,Nat.cast_zero,sub_zero] at hE h
    have hneg : (U.1:ℝ)*(B.2-1:ℝ) < 0 := by
      linarith only [h.2.2.2.1,Nat.cast_nonneg (α := ℝ) U.2]
    have hm : 0 < (U.1:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (by
      intro he
      rw [← he,zero_mul] at hneg
      exact lt_irrefl _ hneg)
    have hj := neg_of_mul_neg_right hneg hm.le
    have hc₀ := hU ▸ mul_pos hu hm
    have hd := mul_pos hB (neg_pos.mpr hj)
    obtain ⟨y,hy,ht⟩ := height hc' hd
    refine ⟨[⟨.xx,A,a,ha⟩,⟨.xy,B,(1+c)/y,div_pos hB hy⟩,⟨.empty,U,u,hu⟩],rfl,?_⟩
    apply realize10 (x := 1) (k := 1) (d := a*A.2/y)
      zero_lt_one hy zero_lt_one hc₀ (div_pos hd hy) ht
    · unfold det10
      have hg := div_pos (mul_pos hB hD) hy
      convert hg using 1
      ring
    intro z
    apply Prod.ext <;> simp [flow,term,counts,sys10,affineY,hb]
    · field_simp
      linear_combination z.1^2*hA + hU
    · field_simp
      linear_combination hE

private theorem perm_lift {l : List (Source × (ℕ × ℕ))} {rs : List Reaction}
    (h : l.Perm (skeleton rs)) : ∃ ts, l = skeleton ts ∧ ts.Perm rs := by
  change Relation.Comp (· = List.map (fun r : Reaction => (r.src,r.dst)) ·) List.Perm l rs
  rw [List.eq_map_comp_perm]
  exact h

theorem Pass.oscillates {rs : List Reaction} (h : Pass rs) : Oscillates rs := by
  obtain ⟨b,s,A,B,U,hs,hp,hb,h⟩ := h
  obtain ⟨ts,he,hc⟩ := construct hs hb h
  obtain ⟨ℓ,hℓ,ho⟩ := hc.attain
  let ws := ts.map (tune ℓ hℓ)
  have hw : skeleton ws = skeleton ts := by
    unfold skeleton ws
    rw [List.map_map]
    rfl
  rw [←he,←hw] at hp
  obtain ⟨qs,hq,hr⟩ := perm_lift hp
  refine ⟨ordered b qs,?_,?_⟩
  · rw [←order_skeleton hq,ordered_twice]
  · change (positiveCycles (flow ws)).Nonempty at ho
    rw [←flow_perm hr] at ho
    simpa [HasCycle,network_eval] using ordered_cycle (cycle_network ho) b

/-- A finite integer arithmetic test for the BBH rate-existence question. -/
theorem oscillates_iff_pass (rs : List Reaction) (hl : rs.length ≤ 3) :
    Oscillates rs ↔ Pass rs := ⟨passes hl,Pass.oscillates⟩

#print axioms Chemical.Three.oscillates_iff_pass
end
end Chemical.Three
