import HHCoeffLift
import HHEncloseSeries
import HHDyadicMixed

/-!
# From interval series to synchronized physical Taylor certificates

A table of integer balls stores one value, two tangent columns and the
mixed column for each of the four HH coordinates. The same checker can
be used for a center or plain state table by supplying zero columns.
-/
open HHVar HHQ HHAlg HHBundle HHMesh HHShooting HHEnclose
namespace HHMixed

structure Table where
  u : ℕ → D
  m : ℕ → D
  n : ℕ → D
  h : ℕ → D

abbrev Column := Bool × Bool

def takeCol {α : Type} (x : Four α) : Column → α
  | (false,false) => x.1.1
  | (false,true) => x.1.2
  | (true,false) => x.2.1
  | (true,true) => x.2.2

def span (b : B) : Band := ⟨b.lo,b.hi⟩

def Table.box (A : Table) (k : ℕ) (i : Column) : Box :=
  ⟨0,span (takeCol (A.u k) i),span (takeCol (A.m k) i),
    span (takeCol (A.n k) i),span (takeCol (A.h k) i)⟩

def Table.Hit (A : Table) (P k : ℕ) (x : Quad) : Prop :=
  Covers (A.u k) P (map4 HHRate.volt x) ∧
  Covers (A.m k) P (map4 (HHRate.gate 0) x) ∧
  Covers (A.n k) P (map4 (HHRate.gate 1) x) ∧
  Covers (A.h k) P (map4 (HHRate.gate 2) x)

def Table.Tracks (A : Table) (P N : ℕ) (t J a : ℝ) : Prop :=
  ∀ x, A.Hit P 0 x → ∀ k ≤ N, A.Hit P k (state t J a x k)

def within (a b : Band) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
def fits (a b : Box) : Bool :=
  within a.u b.u && within a.m b.m && within a.n b.n && within a.h b.h

def empty : Box := ⟨0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

variable {P n : ℕ} {A R : Table} {x : Quad} {J a t : ℝ}

theorem Hit_iff : A.Hit P n x ↔ ∀ i, (A.box n i).InP P (quadRead i x) := by
  have e (b : B) (v : ℝ) : b.In P v ↔ (span b).InP P v := B.in_iff
  simp only [Prod.forall,Bool.forall_bool,Table.box,takeCol,Table.Hit,Covers,Box.InP,e,
    map4,HHRate.volt,HHRate.gate,quadRead,pairRead,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  tauto

theorem fits_sound {b c : Box} {y : Phase} (h : fits b c = true) (hy : b.InP P y) :
    c.InP P y := by
  have band {d e : Band} {z : ℝ} (hd : within d e = true) (hz : d.InP P z) : e.InP P z := by
    rw [within,decide_eq_true_eq] at hd
    exact ⟨le_trans (by exact_mod_cast hd.1) hz.1,le_trans hz.2 (by exact_mod_cast hd.2)⟩
  simp only [fits,Bool.and_eq_true] at h
  exact ⟨band h.1.1.1 hy.1,band h.1.1.2 hy.2.1,band h.1.2 hy.2.2.1,band h.2 hy.2.2.2⟩

private theorem empty_in (P : ℕ) : empty.InP P 0 := by
  simp [empty,Box.InP,Band.InP]

def Table.test (A R : Table) (P : ℕ) (i : Column) (b : Raw) : Bool :=
  fits (b.start P) (A.box 0 i) && fits (b.tube P) (R.box 0 i) &&
    (List.range (degree P + 1)).all (fun k => fits (A.box k i) (Box.row (b.coeffs P) k)) &&
    fits (R.box (degree P+1) i) (Box.row (b.coeffs P) (degree P+1))

private theorem split_test {b : Raw} {i : Column} (h : A.test R P i b = true) :
    (fits (b.start P) (A.box 0 i) = true ∧ fits (b.tube P) (R.box 0 i) = true) ∧
    (∀ k ≤ degree P, fits (A.box k i) (Box.row (b.coeffs P) k) = true) ∧
    fits (R.box (degree P+1) i) (Box.row (b.coeffs P) (degree P+1)) = true := by
  simp only [Table.test,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem transfer {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ι → E →L[ℝ] Phase} {G : E → E} {r : ι → Raw}
    (F : E →L[ℝ] Quad) (idx : ι → Column)
    (proj : ∀ i y, quadRead (idx i) (F y) = L i y)
    (lift : ∀ k y, coeff (mixedField J a) k (F y) = F (coeff G k y))
    (full : ∀ i, (∃ j, idx j = i) ∨
      (∀ y, quadRead i (F y) = 0) ∧
        fits empty (A.box 0 i) = true ∧ fits empty (R.box 0 i) = true)
    (ha : A.Tracks P (degree P) t J a) (hr : R.Tracks P (degree P+1) t J a)
    (sync : ∀ i, (r i).time P = t)
    (ok : ∀ i, A.test R P (idx i) (r i) = true) :
    StepCert P G L r := by
  intro y hy i
  have start : A.Hit P 0 (F y) := by
    apply Hit_iff.mpr
    intro j
    rcases full j with ⟨l,rfl⟩|⟨e,h,_⟩
    · rw [proj]
      exact fits_sound (split_test (ok l)).1.1 (hy l)
    · rw [e]
      exact fits_sound h (empty_in _)
  have tube (w : E) (hw : w ∈ Tube P L r) : R.Hit P 0 (F w) := by
    apply Hit_iff.mpr
    intro j
    rcases full j with ⟨l,rfl⟩|⟨e,_,h⟩
    · rw [proj]
      exact fits_sound (split_test (ok l)).1.2 (hw l)
    · rw [e]
      exact fits_sound h (empty_in _)
  rw [sync]
  constructor
  · intro k hk
    have h := Hit_iff.mp (ha _ start k hk) (idx i)
    rw [HHAlg.state,lift,← map_smul,proj] at h
    exact fits_sound ((split_test (ok i)).2.1 k hk) h
  · intro w hw
    have h := Hit_iff.mp (hr _ (tube _ hw) _ le_rfl) (idx i)
    rw [HHAlg.state,lift,← map_smul,proj] at h
    exact fits_sound (split_test (ok i)).2.2 h

theorem mixed_step {r : Column → Raw}
    (ha : A.Tracks P (degree P) t J a) (hr : R.Tracks P (degree P+1) t J a)
    (sync : ∀ i, (r i).time P = t)
    (ok : ∀ i, A.test R P i (r i) = true) :
    StepCert P (mixedField J a) quadRead r :=
  transfer (ContinuousLinearMap.id ℝ Quad) id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => .inl ⟨i,rfl⟩) ha hr sync ok

theorem center_step {r : Bool → Raw}
    (ha : A.Tracks P (degree P) t J 0) (hr : R.Tracks P (degree P+1) t J 0)
    (sync : ∀ i, (r i).time P = t)
    (ok : ∀ i, A.test R P (false,i) (r i) = true)
    (zero : ∀ i, fits empty (A.box 0 (true,i)) = true ∧
      fits empty (R.box 0 (true,i)) = true) :
    StepCert P (centerField J) pairRead r := by
  apply transfer embed (fun i => (false,i)) (fun _ _ => rfl) (coeff_embed J) _ ha hr sync ok
  rintro ⟨(_|_),i⟩
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨fun _ => map_zero (pairRead i),zero i⟩

noncomputable def plainRead (_ : Unit) := ContinuousLinearMap.id ℝ Phase

theorem plain_step {r : Unit → Raw}
    (ha : A.Tracks P (degree P) t J 0) (hr : R.Tracks P (degree P+1) t J 0)
    (sync : (r ()).time P = t)
    (ok : A.test R P (false,false) (r ()) = true)
    (zero : ∀ i, i ≠ (false,false) → fits empty (A.box 0 i) = true ∧
      fits empty (R.box 0 i) = true) :
    StepCert P (HHFold.rhs J) plainRead r := by
  apply transfer (embed.comp embedState) (fun _ => (false,false)) (fun _ _ => rfl)
    _ _ ha hr (fun _ => sync) (fun _ => ok)
  · intro k y
    rw [ContinuousLinearMap.comp_apply,coeff_embed,coeff_embedState]
    rfl
  rintro ⟨(_|_),(_|_)⟩
  · exact .inl ⟨(),rfl⟩
  all_goals exact .inr ⟨fun _ => rfl,zero _ (by decide)⟩

#print axioms mixed_step
#print axioms center_step
#print axioms plain_step
end HHMixed
