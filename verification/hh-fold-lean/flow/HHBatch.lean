import HHFinishAssembly
import HHRateWitness
import HHMixedEval

/-!
# Linking the finite witness to each step of the physical mesh

A strip stores four time series for each column. The base and transported
direction are shared among the five mixed runs. At the center the two
superfluous columns are identically zero.
-/
namespace HHBatch
open HHMixed HHQ HHVar HHMesh HHBundle HHJoint HHShooting HHArrival

/-- A pair of signed integers per coefficient, in fixed-width lanes. -/
def unpackB (b a i : ℕ) : B :=
  let c := a >>> (2*b*i)
  ⟨((c % (2^b) : ℕ):ℤ) - 2^(b-1), ((c >>> b) % (2^b) : ℕ)⟩

structure Strip where
  u : ℕ → ℕ → B
  m : ℕ → ℕ → B
  n : ℕ → ℕ → B
  h : ℕ → ℕ → B

def two (s : ℕ → ℕ → B) (l : ℕ) : D := ((s 0 l, s 1 l),(B.zero,B.zero))
def four (j : ℕ) (s : ℕ → ℕ → B) (l : ℕ) : D :=
  ((s 0 l, s (2+j) l),(s 1 l,s (7+j) l))

def Strip.center (a : Strip) : Table := ⟨two a.u,two a.m,two a.n,two a.h⟩
def Strip.mixed (a : Strip) (j : ℕ) : Table := ⟨four j a.u,four j a.m,four j a.n,four j a.h⟩

def curC := D.scalar currentC
def curD (j : ℕ) : D :=
  ((currentD, if j = 4 then ⟨2^128,0⟩ else B.zero),(⟨0,2⟩,B.zero))

def rowC (k n : ℕ) (i : Bool) := front ((pairRows k i).drop n)
def rowD (k n j : ℕ) (i : Column) := front ((quadRows k j i).drop n)

def linkC (A R : Table) (k n hn : ℕ) : Bool :=
  decide (∀ i : Bool, (rowC k n i).ticks = hn ∧ A.test R 192 (false,i) (rowC k n i) = true ∧
    fits empty (A.box 0 (true,i)) = true ∧ fits empty (R.box 0 (true,i)) = true)

def linkD (A R : Table) (k n j hn : ℕ) : Bool :=
  decide (∀ i : Column, (rowD k n j i).ticks = hn ∧ A.test R 128 i (rowD k n j i) = true)

def Center (k n : ℕ) : Prop := StepCert 192 (centerField (trial 3)) pairRead (rowC k n)
def Panel (k n j : ℕ) : Prop := ∀ J : ℝ, |J-trial 3| ≤ HHWindow.width →
    StepCert 128 (mixedField J (HHRaw.drive k j).1) quadRead (rowD k n j)

def Proved (A : Table) (P hn den N : ℕ) (u : D) :=
  ∀ J a : ℝ, Covers u P ((J,a),(0,0)) → A.Tracks P N ((hn:ℝ)/den) J a

theorem basic {A : Table} {hn den P N : ℕ} {u : D} {rs : Rates} {w : HHRate.Witness}
    (hd : 0 < den) (hN : N ≤ 25)
    (r : w.check P (N+2) (A.u 0).1.1 rs = true)
    (h : (List.range N).all (A.passesF P hn den u rs) = true) :
    Proved A P hn den N u := by
  intro J a hs
  exact tracks_of_fast hd hN hs (HHRate.Witness.rates r)
    (fun _ hi => List.all_eq_true.mp h _ (List.mem_range.mpr hi))

theorem certifyC {k n hn : ℕ} {A R : Table}
    (a : Proved A 192 hn 32768 35 curC)
    (r : Proved R 192 hn 32768 36 curC)
    (ln : linkC A R k n hn = true) : Center k n := by
  rw [linkC,decide_eq_true_eq] at ln
  have h : Covers curC 192 ((trial 3,0),(0,0)) :=
    ⟨currentC_mem, B.In.zero _, B.In.zero _, B.In.zero _⟩
  apply center_step (r:=rowC k n) (a _ _ h) (r _ _ h) _ (fun i => (ln i).2.1) (fun i => (ln i).2.2)
  intro i
  rw [Raw.time,(ln i).1]
  norm_num

theorem certifyD {k n j hn : ℕ} {A R : Table}
    (a : Proved A 128 hn 16384 24 (curD j))
    (r : Proved R 128 hn 16384 25 (curD j))
    (ln : linkD A R k n j hn = true) : Panel k n j := by
  rw [linkD,decide_eq_true_eq] at ln
  intro J hJ
  have h : Covers (curD j) 128 ((J,(HHRaw.drive k j).1),(0,0)) := by
    refine ⟨?_,?_,?_,B.In.zero _⟩
    · rw [trial_3,HHWindow.width] at hJ
      rw [B.In,B.Near,abs_le]
      norm_num [curD,currentD]
      constructor <;> linarith only [abs_le.mp hJ]
    · by_cases hj : j = 4
      · norm_num [curD,hj,HHRaw.drive,B.In,B.Near]
      · simpa only [curD,HHRaw.drive, if_neg hj] using B.In.zero 128
    · norm_num [curD,B.In,B.Near]
  apply mixed_step (r:=rowD k n j) (a _ _ h) (r _ _ h) _ (fun i => (ln i).2)
  intro i
  rw [Raw.time,(ln i).1]
  norm_num

#print axioms certifyD
#print axioms certifyC
end HHBatch
