import ThreeFlux

/-!
# Exact source restriction for three reaction channels

The input is the mass-action list, allowing repeated reactants, zero
increments and arbitrary product molecularities. A positive isolated orbit
forces exactly three channels and, up to exchange of coordinates and order
of the channels, the sources 2X, X+Y and either Y or the empty complex.
-/
namespace Chemical.Three
open FourCycles Set
noncomputable section

def network : List Reaction → FourCycles.Field
  | [] => ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
  | r :: rs =>
    ⟨plus (one r.src (r.rate * ((r.dst.1:ℝ) - (counts r.src).1))) (network rs).X,
     plus (one r.src (r.rate * ((r.dst.2:ℝ) - (counts r.src).2))) (network rs).Y⟩

theorem network_eval (rs : List Reaction) : (network rs).eval = flow rs := by
  induction rs with
  | nil => funext z; apply Prod.ext <;> simp [network,Field.eval,Poly.eval,flow]
  | cons r rs ih =>
    funext z
    rw [flow,←ih]
    cases h : r.src <;> apply Prod.ext <;>
      simp [network,h,term,Field.eval,Poly.eval,plus,one,counts] <;> ring

theorem cycle_network {rs : List Reaction} (h : (positiveCycles (flow rs)).Nonempty) :
    HasCycle (network rs) := by simpa [HasCycle, network_eval] using h

theorem signs (rs : List Reaction) : FaceSigns (network rs) := by
  induction rs with
  | nil => constructor <;> exact le_refl _
  | cons r rs ih =>
    obtain ⟨hxx,hx,hX,hyy,hy,hY⟩ := ih
    have hr := r.pos
    cases h : r.src <;> constructor <;> simp [network,h,counts,one,plus] <;>
      first | assumption | positivity

theorem absent {s : Source} {rs : List Reaction} (h : s ∉ rs.map Reaction.src) :
    let F := network rs
    (match s with
    | .x => F.X.x = 0 ∧ F.Y.x = 0
    | .y => F.X.y = 0 ∧ F.Y.y = 0
    | .xx => F.X.xx = 0 ∧ F.Y.xx = 0
    | .xy => F.X.xy = 0 ∧ F.Y.xy = 0
    | .yy => F.X.yy = 0 ∧ F.Y.yy = 0
    | .empty => F.X.c = 0 ∧ F.Y.c = 0) := by
  induction rs with
  | nil => cases s <;> exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have hne := mt (List.mem_cons_of_mem r.src) h
    specialize ih hne
    have hdiff : s ≠ r.src := fun he => h (by rw [he,List.map_cons]; exact List.mem_cons_self)
    cases s <;> cases hr : r.src <;>
      simp [network,one,plus,hr] at hdiff ⊢ <;> exact ih

def turn : Source → Source
  | .xx => .yy
  | .yy => .xx
  | .x => .y
  | .y => .x
  | .empty => .empty
  | .xy => .xy

def flip (r : Reaction) : Reaction := ⟨turn r.src,r.dst.swap,r.rate,r.pos⟩

theorem flip_twice (r : Reaction) : flip (flip r) = r := by
  obtain ⟨s,d,r,p⟩ := r
  cases s <;> rfl

theorem flipped (rs : List Reaction) :
    network (rs.map flip) = Horizontal.swap (network rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,network,ih,network]
    cases h : r.src <;> simp [h,flip,turn,Horizontal.swap,Horizontal.swapPoly,counts,one,plus]

theorem flow_perm {rs ts : List Reaction} (h : rs.Perm ts) : flow rs = flow ts := by
  induction h with
  | nil => rfl
  | cons x _ ih => funext z; rw [flow,flow,ih]
  | swap x y l => funext z; simp only [flow]; abel
  | trans _ _ ih ij => exact ih.trans ij

theorem network_perm {rs ts : List Reaction} (h : rs.Perm ts) :
    network rs = network ts := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [network,network,ih]
  | swap x y l =>
    simp only [network,plus,add_left_comm]
  | trans _ _ ih ij => exact ih.trans ij

/-- Extract one occurrence, retaining the original order up to permutation. -/
private theorem takeOne {s : Source} {rs : List Reaction} (h : s ∈ rs.map Reaction.src) :
    ∃ r ts, r.src = s ∧ rs.Perm (r :: ts) := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  obtain ⟨u,v,h⟩ := List.mem_iff_append.mp hr
  exact ⟨r,u++v,he,h.symm ▸ List.perm_middle⟩

private theorem linearSource {rs : List Reaction} (h : HasCycle (network rs)) :
    ∃ s ∈ rs.map Reaction.src, s = .x ∨ s = .y ∨ s = .empty := by
  by_cases hx : Source.x ∈ rs.map Reaction.src
  · exact ⟨_,hx,Or.inl rfl⟩
  by_cases hy : Source.y ∈ rs.map Reaction.src
  · exact ⟨_,hy,Or.inr (Or.inl rfl)⟩
  by_cases hc : Source.empty ∈ rs.map Reaction.src
  · exact ⟨_,hc,Or.inr (Or.inr rfl)⟩
  have h₁ := absent hx
  have h₂ := absent hy
  have h₃ := absent hc
  exact (nonhomogeneous h h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2).elim

private theorem pure {rs : List Reaction} (h : HasCycle (network rs)) :
    Source.xx ∈ rs.map Reaction.src ∨ Source.yy ∈ rs.map Reaction.src := by
  by_contra! hn
  have a := absent hn.1
  have b := absent hn.2
  exact dulac (signs rs) h a.1.le b.2.le a.2

private theorem select {rs : List Reaction} (h : HasCycle (network rs)) (hl : rs.length ≤ 3)
    (hs : Source.xx ∈ rs.map Reaction.src) :
    ∃ a b c : Reaction, rs.Perm [a,b,c] ∧ a.src = .xx ∧ b.src = .xy ∧
      (c.src = .y ∨ c.src = .empty) ∧ 2 < a.dst.1 := by
  have hm : Source.xy ∈ rs.map Reaction.src := by
    by_contra hn
    have hz := absent hn
    exact (mixed (signs rs) h).elim (fun he => he hz.1) (fun he => he hz.2)
  obtain ⟨u,hu,heu⟩ := linearSource h
  obtain ⟨a,t,ha,hp⟩ := takeOne hs
  have hb := ((hp.map Reaction.src).mem_iff.mp hm)
  simp only [List.map_cons, List.mem_cons,ha,reduceCtorEq,false_or] at hb
  obtain ⟨b,v,hb,hq⟩ := takeOne hb
  have hu' := ((hp.trans (hq.cons a)).map Reaction.src).mem_iff.mp hu
  have hne : u ≠ .xx ∧ u ≠ .xy := by rcases heu with rfl|rfl|rfl <;> simp
  simp only [List.map_cons,List.mem_cons,ha,hb,hne.1,hne.2,false_or] at hu'
  obtain ⟨c,w,hc,hr⟩ := takeOne hu'
  have hperm := hp.trans ((hq.trans (hr.cons b)).cons a)
  rw [hperm.length_eq] at hl
  have hw : w = [] := by apply List.length_eq_zero_iff.mp; simp at hl; omega
  subst w
  rw [network_perm hperm] at h
  have hlow : c.src = .y ∨ c.src = .empty := by
    rcases heu with rfl | rfl | rfl
    · exact (affine (F := Horizontal.swap (network [a,b,c]))
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc])
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc])
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc])
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc])
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc])
        (by simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hc]) (swap h)).elim
    · exact Or.inl hc
    · exact Or.inr hc
  refine ⟨a,b,c,hperm,ha,hb,hlow,?_⟩
  by_contra! hn
  have hneg : (a.dst.1:ℝ) - 2 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hn)
  have hn' := mul_nonpos_of_nonneg_of_nonpos a.pos.le hneg
  apply dulac (signs [a,b,c]).swap (swap h)
  all_goals rcases hlow with hd | hd <;>
    simp [Horizontal.swap,Horizontal.swapPoly,network,plus,one,ha,hb,hd,counts] <;> exact hn'

/-- Exchange the two species if needed. -/
def ordered (exchange : Bool) (rs : List Reaction) := if exchange then rs.map flip else rs

theorem ordered_cycle {rs : List Reaction} (h : HasCycle (network rs)) (e : Bool) :
    HasCycle (network (ordered e rs)) := by
  cases e
  · exact h
  · simpa [ordered,flipped] using swap h

theorem classify {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) :
    ∃ (exchange : Bool) (a b c : Reaction), (ordered exchange rs).Perm [a,b,c] ∧
      a.src = .xx ∧ b.src = .xy ∧ (c.src = .y ∨ c.src = .empty) ∧ 2 < a.dst.1 := by
  have h := cycle_network ho
  rcases pure h with hx|hy
  · exact ⟨false,select h hl hx⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
  refine ⟨true,select (ordered_cycle h true) (by simpa [ordered]) ?_⟩
  exact List.mem_map.mpr ⟨flip a,List.mem_map.mpr ⟨a,ha,rfl⟩,by simp [flip,he,turn]⟩

theorem atLeastThree {rs : List Reaction} (h : (positiveCycles (flow rs)).Nonempty) :
    3 ≤ rs.length := by
  by_contra! hn
  obtain ⟨e,a,b,c,hp,_⟩ := classify hn.le h
  have := hp.length_eq
  cases e <;> simp [ordered] at this <;> omega

#print axioms Chemical.Three.classify
#print axioms Chemical.Three.atLeastThree
end
end Chemical.Three
