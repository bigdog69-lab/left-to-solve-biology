import Three

/-!
# Counting linear and quadratic sources

For a bounded-product network the two positive coefficients of x²
need two different channels. A negative mixed coefficient and a
positive constant use two more. The positive y derivative at the
first focus forces either a y² channel, or both linear channels.
-/
namespace Chemical.Nests
open FourCycles Chemical.Three
noncomputable section

@[instance_reducible] private def same : DecidableEq Source := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
attribute [local instance] same

def mult (rs : List Reaction) (s : Source) := (rs.map Reaction.src).count s

theorem mult_pos {rs : List Reaction} {s : Source} :
    0 < mult rs s ↔ s ∈ rs.map Reaction.src := List.count_pos_iff

theorem zero_mult {rs : List Reaction} {s : Source} (hm : mult rs s = 0) :
    s ∉ rs.map Reaction.src := fun h => (mult_pos.mpr h).ne' hm

theorem total (rs : List Reaction) :
    mult rs .empty + mult rs .x + mult rs .y + mult rs .xx + mult rs .xy + mult rs .yy =
    rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold mult at *
    cases h : r.src <;> simp [h] <;> omega

theorem ordered_size {rs : List Reaction} (e : Bool)
    (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3) :
    ∀ r ∈ ordered e rs, r.dst.1+r.dst.2 ≤ 3 := by
  cases e
  · exact hsize
  simp only [ordered, ite_true]
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  simpa [Three.flip,add_comm] using hsize a ha

theorem single {rs : List Reaction} {s : Source} (h : mult rs s = 1) :
    ∃ r ts, r ∈ rs ∧ r.src = s ∧ rs.Perm (r :: ts) ∧ s ∉ ts.map Reaction.src := by
  have hmem := mult_pos.mp (show 0 < mult rs s by omega)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
  obtain ⟨u,v,hu⟩ := List.mem_iff_append.mp ha
  have hp : rs.Perm (a::(u++v)) := hu.symm ▸ List.perm_middle
  refine ⟨a,u++v,ha,rfl,hp,zero_mult ?_⟩
  unfold mult at *
  rw [(hp.map Reaction.src).count_eq, List.map_cons, List.count_cons] at h
  simpa using h

theorem two_xx {rs : List Reaction}
    (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hxx : 0 < (network rs).X.xx) (hg : 0 < (network rs).Y.xx) : 2 ≤ mult rs .xx := by
  by_contra! h
  have h1 : mult rs .xx = 1 := by
    have hn : mult rs .xx ≠ 0 :=
      fun hz => hxx.ne' (absent (zero_mult hz)).1
    omega
  obtain ⟨a,l,ha,he,hp,hl⟩ := single h1
  have hx : (network l).X.xx = 0 := (absent hl).1
  have hy : (network l).Y.xx = 0 := (absent hl).2
  rw [network_perm hp] at hxx hg
  simp [network,plus,he,one,counts,hx,hy] at hxx hg
  have ha1 : (2:ℝ) < a.dst.1 := by
    by_contra! hn
    exact hxx.not_ge (mul_nonpos_of_nonneg_of_nonpos a.pos.le (sub_nonpos.mpr hn))
  have ha2 : 0 < (a.dst.2:ℝ) := by
    by_contra! hn
    exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos a.pos.le hn)
  have hu : 2 < a.dst.1 := by exact_mod_cast ha1
  have hv : 0 < a.dst.2 := by exact_mod_cast ha2
  have hw := hsize a ha
  omega

theorem missing_yy {rs : List Reaction} {p : Plane}
    (hxx : 0 < (network rs).X.xx) (hxy : (network rs).X.xy < 0)
    (hpy : 0 < (network rs).X.dy p) (hp : (network rs).eval p = 0) (hm : Pos p)
    (hyy : (network rs).X.yy = 0) :
    (network rs).X.x < 0 ∧ 0 < (network rs).X.y := by
  have hz : (network rs).X.eval p = 0 := congrArg Prod.fst hp
  simp only [Poly.eval,hyy,zero_mul,add_zero] at hz
  simp only [Poly.dy,hyy,mul_zero,zero_mul,add_zero] at hpy
  have hx := mul_pos hxx (sq_pos_of_pos hm.1)
  have hc := (signs rs).Y
  constructor
  · by_contra! hn
    have hd := mul_nonneg hn hm.1.le
    linarith only [hx,hc,hd,mul_pos hpy hm.2,hz]
  · linarith only [hpy,mul_neg_of_neg_of_pos hxy hm.1]

theorem sparse5 {rs : List Reaction} {p : Plane}
    (hlen : rs.length ≤ 5) (hsize : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ 3)
    (hxx : 0 < (network rs).X.xx) (hg : 0 < (network rs).Y.xx)
    (hc : 0 < (network rs).Y.c)
    (hxy : (network rs).X.xy < 0) (_hyx : (network rs).Y.xy < 0)
    (hpy : 0 < (network rs).X.dy p) (hp : (network rs).eval p = 0) (hm : Pos p) :
    (network rs).X.x = 0 ∧ (network rs).X.y = 0 ∧
    (network rs).Y.x = 0 ∧ (network rs).Y.y = 0 := by
  have hu := two_xx hsize hxx hg
  have hv : mult rs .xy ≠ 0 := fun hz => hxy.ne (absent (zero_mult hz)).1
  have hw : mult rs .empty ≠ 0 := fun hz => hc.ne' (absent (zero_mult hz)).2
  have hsum := total rs
  have hy : mult rs .yy ≠ 0 := by
    intro hz
    have h := missing_yy hxx hxy hpy hp hm (absent (zero_mult hz)).1
    have h1 : mult rs .x ≠ 0 := fun ht => h.1.ne (absent (zero_mult ht)).1
    have h2 : mult rs .y ≠ 0 := fun ht => h.2.ne' (absent (zero_mult ht)).1
    omega
  have h1 := absent (zero_mult (show mult rs .x = 0 by omega))
  have h2 := absent (zero_mult (show mult rs .y = 0 by omega))
  exact ⟨h1.1,h2.1,h1.2,h2.2⟩

#print axioms Chemical.Nests.sparse5
end
end Chemical.Nests
