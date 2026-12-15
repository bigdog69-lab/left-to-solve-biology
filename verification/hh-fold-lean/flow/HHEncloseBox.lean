import HHEnclose
import HHMeshList

/-!
# Interval arithmetic for the 24th-order time steps

All coefficient bounds use the common dyadic scale of HHMesh. A table
stores the coefficients scaled by powers of the physical step length.
The first 25 rows are bounds at the start, and row 25 encloses the last
coefficient on the proposed tube. The Boolean test checks both strict
tube inclusion and the endpoint enclosure.
-/

noncomputable section
open Set HHFold HHEnclose
namespace HHMesh

private def zeroBand : Band := ⟨0,0⟩
private def emptyBox : Box := ⟨0,zeroBand,zeroBand,zeroBand,zeroBand⟩

def Box.row (B : List Box) (k : ℕ) := B[k]?.getD emptyBox

def Box.Cert (W : Box) (B : List Box) (J : ℝ) (x : Phase) : Prop :=
  (∀ k ≤ 24, (Box.row B k).In (W.time^k • coeff (rhs J) k x)) ∧
    ∀ w, W.In w → (Box.row B 25).In (W.time^25 • coeff (rhs J) 25 w)

private def sumBand (g : Box → Band) (tube : Bool) (B : List Box) : Band :=
  B.foldr (fun b v =>
    let q := g b
    ⟨(if tube then min 0 q.lo else q.lo) + v.lo,
     (if tube then max 0 q.hi else q.hi) + v.hi⟩) zeroBand

private def checkBand (W out : Box) (B : List Box) (g : Box → Band) : Bool :=
  let q := g (Box.row B 0)
  let a := sumBand g true B.tail
  let b := sumBand g false B.tail
  decide ((g W).lo < q.lo + a.lo ∧ q.hi + a.hi < (g W).hi ∧
    (g out).lo ≤ q.lo + b.lo ∧ q.hi + b.hi ≤ (g out).hi)

def Box.check (W out : Box) (B : List Box) : Bool :=
  decide (B.length = 26) && checkBand W out B Box.u && checkBand W out B Box.m &&
    checkBand W out B Box.n && checkBand W out B Box.h

def Box.checkP (W : Box) (d : ℕ) (out : Box) (B : List Box) : Bool :=
  decide (B.length = d+2) && checkBand W out B Box.u && checkBand W out B Box.m &&
    checkBand W out B Box.n && checkBand W out B Box.h

def Band.InP (b : Band) (P : ℕ) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (2:ℝ)^P ∧ x * (2:ℝ)^P ≤ b.hi

def Box.InP (b : Box) (P : ℕ) (x : Phase) : Prop :=
  b.u.InP P x.1 ∧ b.m.InP P (x.2 0) ∧ b.n.InP P (x.2 1) ∧ b.h.InP P (x.2 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Box.CertP (_W : Box) (P d : ℕ) (B : List Box) (h : ℝ)
    (G : E → E) (K : Set E) (x : E) (L : E →L[ℝ] Phase) : Prop :=
  (∀ k ≤ d, (Box.row B k).InP P (L (h^k • coeff G k x))) ∧
    ∀ w ∈ K, (Box.row B (d+1)).InP P (L (h^(d+1) • coeff G (d+1) w))

open Filter Topology

variable {P d : ℕ}

private def Band.Strict (b : Band) (P : ℕ) (x : ℝ) : Prop :=
  (b.lo : ℝ) < x * ((2:ℝ)^P) ∧ x * ((2:ℝ)^P) < b.hi

private theorem eventually_in (b : Band) (L : Phase →L[ℝ] ℝ) (x : Phase)
    (h : b.Strict P (L x)) : ∀ᶠ y in 𝓝 x, b.InP P (L y) := by
  have c : ContinuousAt (fun y => L y * ((2:ℝ)^P)) x := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt c h.1, c.eventually_lt continuousAt_const h.2]
    with y hy hz
  exact ⟨hy.le,hz.le⟩

theorem Box.compactP (b : Box) (P : ℕ) : IsCompact {y | b.InP P y} := by
  have pos : (0:ℝ) < ((2:ℝ)^P) := by positivity
  let e (f : Band → ℤ) : Phase := ((f b.u:ℝ)/((2:ℝ)^P),
    vec ((f b.m:ℝ)/((2:ℝ)^P)) ((f b.n:ℝ)/((2:ℝ)^P)) ((f b.h:ℝ)/((2:ℝ)^P)))
  suffices {y | b.InP P y} = Icc (e Band.lo) (e Band.hi) by rw [this]; exact isCompact_Icc
  ext ⟨u,g⟩
  simp only [mem_ofPred_eq,Box.InP,Band.InP,mem_Icc,e,Prod.mk_le_mk,Pi.le_def,
    Fin.forall_fin_succ,div_le_iff₀ pos,le_div_iff₀ pos]
  simp [vec,div_le_iff₀ pos,le_div_iff₀ pos]
  tauto

private def inTube (b : Band) (q : Bool) : Band :=
  ⟨if q then min 0 b.lo else b.lo, if q then max 0 b.hi else b.hi⟩

private theorem sum_valid (g : Box → Band) (tube : Bool) (B : List Box) (f : ℕ → ℝ)
    (ok : ∀ i < B.length, (inTube (g (Box.row B i)) tube).InP P (f i)) :
    (sumBand g tube B).InP P (∑ i ∈ Finset.range B.length, f i) := by
  induction B generalizing f with
  | nil => simp [sumBand,zeroBand,Band.InP]
  | cons a B ih =>
    have hl := ok 0 (by simp)
    have hr := ih (fun i => f (i+1))
      (fun i hi => by simpa [Box.row] using ok (i+1) (by simpa using hi))
    simp only [List.length_cons,Finset.sum_range_succ',sumBand,Band.InP,Box.row,
      List.getElem?_cons_zero,Option.getD_some,inTube,List.foldr_cons,Int.cast_add,add_mul] at hl hr ⊢
    rw [add_comm ((∑ i ∈ Finset.range B.length, f (i+1)) * _)]
    exact ⟨add_le_add hl.1 hr.1,add_le_add hl.2 hr.2⟩

private theorem tube_scale {b : Band} {t h c : ℝ} {n : ℕ} (ht : t ∈ Icc 0 h)
    (hb : b.InP P (h^n * c)) : (inTube b true).InP P (t^n * c) := by
  have hp := pow_le_pow_left₀ ht.1 ht.2 n
  have ht' := pow_nonneg ht.1 n
  simp only [inTube,Band.InP,if_true,Int.cast_min,Int.cast_max,Int.cast_zero,mul_assoc] at hb ⊢
  rcases le_total 0 (c * (((2:ℝ)^P):ℝ)) with a|a
  · exact ⟨le_trans (min_le_left ..) (mul_nonneg ht' a),
      ((mul_le_mul_of_nonneg_right hp a).trans hb.2).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (hb.1.trans (mul_le_mul_of_nonpos_right hp a)),
      (mul_nonpos_of_nonneg_of_nonpos ht' a).trans (le_max_left ..)⟩

private theorem check_sound (g : Box → Band) (W out : Box) (B : List Box) {h : ℝ}
    (len : B.length = d+2) (check : checkBand W out B g = true)
    {t : ℝ} (ht : t ∈ Icc 0 h) (f : ℕ → ℝ)
    (rows : ∀ i ≤ d+1, (g (Box.row B i)).InP P (h^i * f i)) :
    (g W).Strict P (∑ i ∈ Finset.range (d+2), t^i * f i) ∧
    (t = h → (g out).InP P (∑ i ∈ Finset.range (d+2), t^i * f i)) := by
  have q := rows 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul] at q
  have lt : B.tail.length = d+1 := by simp [len]
  have bound (i : ℕ) (hi : i < B.tail.length) :
      (g (Box.row B.tail i)).InP P (h^(i+1) * f (i+1)) := by
    simpa [Box.row] using rows (i+1) (by omega)
  have a := sum_valid g true B.tail (fun i => t^(i+1) * f (i+1))
    (fun i hi => tube_scale ht (bound i hi))
  have b := sum_valid g false B.tail (fun i => h^(i+1) * f (i+1))
    (fun i hi => bound i hi)
  simp only [checkBand,decide_eq_true_eq] at check
  obtain ⟨cl,ch,dl,dh⟩ := check
  rw [Finset.sum_range_succ']
  simp only [lt,pow_zero,one_mul,Band.InP,Band.Strict,add_mul] at q a b ⊢
  constructor
  · rw [add_comm ((∑ i ∈ Finset.range (d+1), t^(i+1) * f (i+1)) * _)]
    exact ⟨lt_of_lt_of_le (by exact_mod_cast cl) (add_le_add q.1 a.1),
      lt_of_le_of_lt (add_le_add q.2 a.2) (by exact_mod_cast ch)⟩
  intro eq
  subst t
  rw [add_comm ((∑ i ∈ Finset.range (d+1), h^(i+1) * f (i+1)) * _)]
  exact ⟨le_trans (by exact_mod_cast dl) (add_le_add q.1 b.1),
    le_trans (add_le_add q.2 b.2) (by exact_mod_cast dh)⟩


variable {W out : Box} {B : List Box} {G : E → E} {K : Set E}
  {L : E →L[ℝ] Phase} {x y : E} {h t : ℝ}

private theorem check_start (g : Box → Band)
    (ok : checkBand W out B g = true) (r : ℝ) (q : (g (Box.row B 0)).InP P r) :
    (g W).Strict P r := by
  have z (cs : List Box) : (sumBand g true cs).lo ≤ 0 ∧ 0 ≤ (sumBand g true cs).hi := by
    induction cs with
    | nil => simp [sumBand, zeroBand]
    | cons c cs ih =>
      exact ⟨add_nonpos (min_le_left ..) ih.1,add_nonneg (le_max_left ..) ih.2⟩
  simp only [checkBand,decide_eq_true_eq] at ok
  have lo := ok.1.trans_le (add_le_of_nonpos_right (z B.tail).1)
  have hi := lt_of_le_of_lt (le_add_of_nonneg_right (z B.tail).2) ok.2.1
  exact ⟨lt_of_lt_of_le (by exact_mod_cast lo) q.1, lt_of_le_of_lt q.2 (by exact_mod_cast hi)⟩

theorem Box.initP (bounds : W.CertP P d B h G K x L)
    (ok : W.checkP d out B = true) : L x ∈ interior {z | W.InP P z} := by
  simp only [Box.checkP,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,cu⟩,cm⟩,cn⟩,ch⟩ := ok
  have start : (Box.row B 0).InP P (L x) := by simpa using bounds.1 0 (Nat.zero_le _)
  let u := ContinuousLinearMap.fst ℝ ℝ Gates
  let v (i : Fin 3) : Phase →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ ℝ Gates)
  exact mem_interior_iff_mem_nhds.mpr <|
    (eventually_in W.u u (L x) (check_start Box.u cu _ start.1)).and
      ((eventually_in W.m (v 0) (L x) (check_start Box.m cm _ start.2.1)).and
        ((eventually_in W.n (v 1) (L x) (check_start Box.n cn _ start.2.2.1)).and
          (eventually_in W.h (v 2) (L x) (check_start Box.h ch _ start.2.2.2))))

private theorem readout (bounds : W.CertP P d B h G K x L) (len : B.length = d+2)
    (ht : t ∈ Icc 0 h) (enc : enclosure G d K x t y)
    (g : Box → Band) (D : Phase →L[ℝ] ℝ) (check : checkBand W out B g = true)
    (read : ∀ b z, Box.InP b P z → (g b).InP P (D z)) :
    (g W).Strict P (D (L y)) ∧ (t = h → (g out).InP P (D (L y))) := by
  obtain ⟨w,hw,he⟩ := enc (D.comp L)
  let f (i : ℕ) := D (L (coeff G i (if i ≤ d then x else w)))
  have eq : D (L y) = ∑ i ∈ Finset.range (d+2), t^i * f i := by
    refine he.trans ?_
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
    · intro i hi
      have : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [f,if_pos this,ContinuousLinearMap.comp_apply]
    · simp [f]
  rw [eq]
  apply check_sound g W out B len check ht f
  intro i hi
  by_cases he' : i ≤ d
  · simpa only [f,if_pos he',map_smul,smul_eq_mul] using read _ _ (bounds.1 i he')
  have : i = d+1 := by omega
  subst i
  simpa only [f,if_neg he',map_smul,smul_eq_mul] using read _ _ (bounds.2 w hw)

theorem Box.sound (bounds : W.CertP P d B h G K x L)
    (ok : W.checkP d out B = true) (ht : t ∈ Icc 0 h) (enc : enclosure G d K x t y) :
    L y ∈ interior {z | W.InP P z} ∧ (t = h → out.InP P (L y)) := by
  simp only [Box.checkP,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨len,cu⟩,cm⟩,cn⟩,ch⟩ := ok
  let u := ContinuousLinearMap.fst ℝ ℝ Gates
  let v (i : Fin 3) : Phase →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ ℝ Gates)
  have hu := readout bounds len ht enc Box.u u cu (fun _ _ h => h.1)
  have hm := readout bounds len ht enc Box.m (v 0) cm (fun _ _ h => h.2.1)
  have hn := readout bounds len ht enc Box.n (v 1) cn (fun _ _ h => h.2.2.1)
  have hh := readout bounds len ht enc Box.h (v 2) ch (fun _ _ h => h.2.2.2)
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,fun eq => ⟨hu.2 eq,hm.2 eq,hn.2 eq,hh.2 eq⟩⟩
  exact (eventually_in W.u u (L y) hu.1).and ((eventually_in W.m (v 0) (L y) hm.1).and
    ((eventually_in W.n (v 1) (L y) hn.1).and (eventually_in W.h (v 2) (L y) hh.1)))

#print axioms Box.sound

theorem Box.specialize (b : Box) (x : Phase) : b.InP 128 x ↔ b.In x := by
  simp only [Box.InP, Box.In, Band.InP, Band.In, unit, Int.cast_pow, Int.cast_ofNat]

/-- From Taylor coefficient bounds and the integer test, produce a solution
of the actual field, validated on the entire step and at its right endpoint. -/
theorem Box.step {W out : Box} {B : List Box} {J : ℝ} {x : Phase}
    (pos : 0 < W.len) (bounds : W.Cert B J x) (check : W.check out B = true) :
    ∃ γ, γ 0 = x ∧ Step J W.time γ ∧ (∀ t ∈ Icc 0 W.time, W.In (γ t)) ∧ out.In (γ W.time) := by
  have hp := Box.pos pos
  have cert : W.CertP 128 24 B W.time (rhs J) {z | W.InP 128 z} x
      (ContinuousLinearMap.id ℝ Phase) :=
    ⟨fun k hk => (specialize _ _).mpr (bounds.1 k hk),
     fun w hw => (specialize _ _).mpr (bounds.2 w ((specialize _ _).mp hw))⟩
  have ok : W.checkP 24 out B = true := check
  have init : x ∈ interior {z | W.InP 128 z} := Box.initP cert ok
  obtain ⟨γ,hx,ode⟩ := solve (smooth_at_current J) hp (compactP W 128) init
    (fun _ ht _ enc => (Box.sound cert ok ht enc).1)
  have endpt := right_mem_Icc.mpr hp.le
  exact ⟨γ,hx,⟨hp,fun t ht => (ode t ht).1⟩,
    fun t ht => (specialize _ _).mp (interior_subset (s := {z | W.InP 128 z}) (ode t ht).2.1),
    (specialize _ _).mp ((Box.sound cert ok endpt (ode _ endpt).2.2).2 rfl)⟩

#print axioms Box.step
end HHMesh
