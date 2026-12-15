import HHRateReadout
import HHRateFastRecip
import HHFastNatural
import HHMixedCheck

/-!
# A finite check for interval coefficients of the six gate rates

A witness consists of a cover of the input voltage interval by adjacent
or overlapping pieces, along with a staged table of the three reciprocal
series per piece. The witness supplies bounds on the union, which are
checked separately on each piece. The checker permits arbitrary precision,
cover size, and Taylor order.
-/
namespace HHRate
open HHQ HHFold

abbrev Series := ℕ → B

/-- Coefficients of the two copies of ψ and of βₕ. -/
structure Bounds where
  qn : Series
  qm : Series
  qh : Series

/-- All the recorded intermediates for a single voltage piece. -/
structure Segment where
  v : Piece
  xh : B
  en : Series
  em : Series
  dh : Series
  q : Bounds

structure Witness where
  outer : Piece
  parts : List Segment
  union : Bounds
  bn : B
  bm : B
  ah : B

namespace Witness

def within (x y : B) : Bool := decide (y.lo ≤ x.lo ∧ x.hi ≤ y.hi)

theorem within_in {x y : B} {p : ℕ} {t : ℝ} (h : within x y = true)
    (hx : x.In p t) : y.In p t :=
  hx.contains (of_decide_eq_true h).1 (of_decide_eq_true h).2

/-- Check just the chain of integer endpoints. The final comparison
requires the previous pieces to have covered even the closed upper end. -/
def covers (hi : ℤ) : ℤ → List Segment → Bool
  | z, [] => decide (hi ≤ z)
  | z, s::ss => decide (s.v.lo ≤ z) && covers hi s.v.hi ss

def covered (lo hi : ℤ) : List Segment → Bool
  | [] => false
  | s::ss => decide (s.v.lo ≤ lo) && covers hi s.v.hi ss

theorem covered_mem {lo hi : ℤ} {xs : List Segment} {y : ℝ}
    (h : covered lo hi xs = true) (hy : lo ≤ y ∧ y ≤ hi) :
    ∃ s ∈ xs, (s.v.lo:ℝ) ≤ y ∧ y ≤ s.v.hi := by
  induction xs generalizing lo with
  | nil => simp [covered] at h
  | cons s ss ih =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases t : y ≤ s.v.hi
    · exact ⟨s,List.mem_cons_self,le_trans (Int.cast_le.mpr h.1) hy.1,t⟩
    · have f : covered s.v.hi hi ss = true := by
        cases ss with
        | nil =>
          have h' : hi ≤ s.v.hi := of_decide_eq_true h.2
          exact False.elim (t (hy.2.trans (Int.cast_le.mpr h')))
        | cons a as => exact h.2
      obtain ⟨a,ha,hv⟩ := ih f ⟨le_of_not_ge t,hy.2⟩
      exact ⟨a,List.mem_cons_of_mem _ ha,hv⟩

def checkRow (p : ℕ) (s : Segment) (k : ℕ) : Bool :=
  decide (s.v.enNat p k = s.en k ∧ s.v.emNat p k = s.em k ∧
    denTable p s.xh k = s.dh k)

def checkSegment (p K : ℕ) (q : Bounds) (s : Segment) : Bool :=
  decide (s.v.Valid p ∧ s.v.xhNat p = s.xh ∧
    0 < (s.en 0).lo ∧ 0 < (s.em 0).lo ∧ 0 < (s.dh 0).lo) &&
  B.recVerify p K s.en s.q.qn &&
  B.recVerify p K s.em s.q.qm &&
  B.recVerify p K s.dh s.q.qh &&
  (List.range K).all (fun k => checkRow p s k &&
    within (s.q.qn k) (q.qn k) && within (s.q.qm k) (q.qm k) && within (s.q.qh k) (q.qh k))

theorem segment_in {p K k : ℕ} {s : Segment} {q : Bounds} {u : ℝ}
    (hc : checkSegment p K q s = true)
    (hu : (s.v.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ s.v.hi) (hk : k < K) :
    (q.qn k).In p (rate psi k ((10-u)/10)) ∧
    (q.qm k).In p (rate psi k ((25-u)/10)) ∧
    (q.qh k).In p (16^k * rate betaH k u) := by
  simp only [checkSegment, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,List.mem_range,
    checkRow,and_assoc] at hc
  obtain ⟨hv,he,hn,hm,hh,sn,sm,sh,H⟩ := hc
  obtain ⟨_,_,_,e,f,g⟩ := H k hk
  refine ⟨within_in e ?_,within_in f ?_,within_in g ?_⟩
  · rw [← B.recTest_eq (n:=k) (fun j hj => B.recVerify_sound sn j (hj.trans_lt hk))]
    apply rate_psi_in (.inr hn)
    intro j hj
    rw [←(H j (hj.trans_lt hk)).1]
    exact hv.enNat hu j
  · rw [← B.recTest_eq (n:=k) (fun j hj => B.recVerify_sound sm j (hj.trans_lt hk))]
    apply rate_psi_in (.inr hm)
    intro j hj
    rw [←(H j (hj.trans_lt hk)).2.1]
    exact hv.emNat hu j
  · rw [← B.recTest_eq (n:=k) (fun j hj => B.recVerify_sound sh j (hj.trans_lt hk))]
    apply rate_inv_scaled_in denH_smooth betaH_smooth
      (fun z => mul_inv_cancel₀ (denH_ne z)) (.inr hh)
    intro j hj
    rw [←(H j (hj.trans_lt hk)).2.2.1,←he]
    exact denTable_in (hv.xhNat hu) j

def result (w : Witness) (k : ℕ) :=
  assemble (w.union.qn k) (w.union.qm k) (w.union.qh k) w.bn w.bm w.ah k

def check (w : Witness) (p K : ℕ) (U : B) (rs : Fin 6 → Series) : Bool :=
  decide (w.outer.Valid p ∧ w.outer.lo ≤ U.lo ∧ U.hi ≤ w.outer.hi ∧
    w.outer.bnNat p = w.bn ∧ w.outer.bmNat p = w.bm ∧ w.outer.ahNat p = w.ah) &&
  covered U.lo U.hi w.parts &&
  w.parts.all (checkSegment p K w.union) &&
  (List.range K).all (fun k => (List.finRange 6).all fun i =>
    within (result w k i) (rs i k))

theorem check_in {p K k : ℕ} {w : Witness} {U : B} {rs : Fin 6 → Series} {u : ℝ}
    (hc : w.check p K U rs = true) (hu : U.In p u) (i : Fin 6) (hk : k < K) :
    (rs i k).In p (16^k * rate (rows i) k u) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    and_assoc] at hc
  obtain ⟨hw,lo,hi,bn,bm,ah,cover,valid,test⟩ := hc
  obtain ⟨l,r⟩ := B.in_iff.mp hu
  have hy : (w.outer.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.outer.hi :=
    ⟨le_trans (Int.cast_le.mpr lo) l,r.trans (Int.cast_le.mpr hi)⟩
  have en := hw.bnNat hy
  have em := hw.bmNat hy
  have ea := hw.ahNat hy
  rw [bn] at en
  rw [bm] at em
  rw [ah] at ea
  obtain ⟨s,hs,hv⟩ := covered_mem cover ⟨l,r⟩
  obtain ⟨a,b,c⟩ := segment_in (valid s hs) hv hk
  exact within_in (test k hk i (by simp)) (assemble_in k a b c en em ea i)

theorem rates {A : HHMixed.Table} {p N : ℕ} {w : Witness} {rs : Fin 6 → Series}
    (hc : w.check p (N+2) (A.u 0).1.1 rs = true) : A.Rates p N rs := by
  intro x hx i k hk
  exact check_in hc hx.1.1 i hk

#print axioms rates
end Witness
end HHRate
