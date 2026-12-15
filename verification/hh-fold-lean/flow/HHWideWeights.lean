import HHEncodeVec

/-!
# Asymmetric packed weighted sums for the center tube

The same scalar rate coefficient weights every digit of a packed power
series. A single sum of products computes all degrees before rounding.
-/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def rateBound : ℕ := 2^239

def fitsWide (b : B) : Bool :=
  decide (b.c.toNat ≤ rateBound ∧ (-b.c).toNat ≤ rateBound ∧
    0 ≤ b.r ∧ b.r.toNat ≤ rateBound)

def checkWide (r : ℕ → B) (m : ℕ) : Bool := (List.range m).all (fun i => fitsWide (r i))

namespace WideWeight


private def Budget (x : Pack) (f : ℕ → B) (N L : ℕ) : Prop :=
  ∃ a b c : ℕ → ℕ, Rep x.pos a N ∧ Rep x.neg b N ∧ Rep x.rad c N ∧
    ∀ i < N, a i ≤ L ∧ b i ≤ L ∧ c i ≤ L ∧
      (a i:ℤ) - (b i:ℤ) = (f i).c ∧ (c i:ℤ) = (f i).r

variable {x y : Pack} {f g : ℕ → B} {N L M : ℕ}

private theorem Budget.zero (N : ℕ) : Budget ⟨0,0,0⟩ (fun _ => B.zero) N 0 := by
  have r : Rep 0 (fun _ => 0) N := (rep_digit 0 N).congr fun i _ => by simp [digit]
  exact ⟨_,_,_,r,r,r,fun i _ => by simp [B.zero]⟩

private theorem Budget.plus (hx : Budget x f N L) (hy : Budget y g N M) :
    Budget (x.plus y) (fun i => (f i).add (g i)) N (L+M) := by
  obtain ⟨a,b,c,ap,an,ar,ha⟩ := hx
  obtain ⟨d,e,f',dp,dn,dr,hd⟩ := hy
  refine ⟨_,_,_,ap.add dp,an.add dn,ar.add dr,?_⟩
  intro i hi
  obtain ⟨o,p,q,r,s⟩ := ha i hi
  obtain ⟨u,v,w,t,z⟩ := hd i hi
  exact ⟨Nat.add_le_add o u,Nat.add_le_add p v,Nat.add_le_add q w,
    by simp only [B.add]; omega,by simp only [B.add]; omega⟩

private theorem Budget.get (hx : Budget x f N L) {k : ℕ}
    (hk : k < N) (hl : L < base) : x.atB k = f k := by
  obtain ⟨a,b,c,ap,an,ar,ha⟩ := hx
  rw [atB,ap.get hk (fun i hi => (ha i (hi.trans_lt hk)).1.trans_lt hl),
    an.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.1.trans_lt hl),
    ar.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.2.1.trans_lt hl),
    (ha k hk).2.2.2.1,(ha k hk).2.2.2.2]

private def prodLim := 2*rateBound*bound + rateBound*(3*bound)

private theorem prod_bound {a b c d : ℕ}
    (ha : a ≤ 2*rateBound) (hb : b ≤ bound) (hc : c ≤ rateBound) (hd : d ≤ 3*bound) :
    a*b+c*d ≤ prodLim :=
  Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)

private theorem Budget.weight {r : B} (hr : fitsWide r = true) (hx : x.Is f N) :
    Budget (raw (weight r) x) (fun i => r.raw (f i)) N prodLim := by
  rw [fitsWide,decide_eq_true_eq] at hr
  have p := rep_digit x.pos N
  have n := rep_digit x.neg N
  have t := rep_digit x.rad N
  refine ⟨_,_,_,(p.scale r.c.toNat).add (n.scale (-r.c).toNat),
    (n.scale r.c.toNat).add (p.scale (-r.c).toNat),
    (t.scale (r.c.toNat+(-r.c).toNat)).add (((p.add n).add t).scale r.r.toNat),?_⟩
  intro i hi
  obtain ⟨hp,hn,ht,ap,an,at'⟩ := hx i hi
  have rp : (r.c.toNat:ℤ) - ((-r.c).toNat:ℤ) = r.c := by omega
  have xp : (digit x.pos i:ℤ) - (digit x.neg i:ℤ) = (f i).c := by omega
  have ra : (r.c.toNat:ℤ) + ((-r.c).toNat:ℤ) = |r.c| := by rw [abs_eq_max_neg]; omega
  have xa : (digit x.pos i:ℤ) + (digit x.neg i:ℤ) = |(f i).c| := by rw [abs_eq_max_neg]; omega
  refine ⟨prod_bound (by omega) (by omega) (by omega) (by omega),
    prod_bound (by omega) (by omega) (by omega) (by omega),
    prod_bound (by omega) (by omega) (by omega) (by omega),?_,?_⟩
  · simp only [B.raw,Nat.cast_add,Nat.cast_mul]
    calc
      _ = ((r.c.toNat:ℤ) - ((-r.c).toNat:ℤ)) *
          ((digit x.pos i:ℤ) - (digit x.neg i:ℤ)) := by ring
      _ = _ := by rw [rp,xp]
  · simp only [B.raw,B.mag,Nat.cast_add,Nat.cast_mul,ra,xa,ht,Int.toNat_of_nonneg hr.2.2.1]

private theorem weighted_budget {r : ℕ → B} {q : ℕ → Pack} {f : ℕ → ℕ → B} {n N : ℕ}
    (hr : ∀ i < n, fitsWide (r i) = true) (hq : ∀ i < n, (q i).Is (f i) N) :
    Budget (weighted r q n) (fun k => B.accum (fun i => (r i).raw (f i k)) n)
      N (n*prodLim) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Budget.zero N
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih (fun i hi => hr i (by omega)) (fun i hi => hq i (by omega))).plus
      (Budget.weight (hr n (by omega)) (hq n (by omega)))

private theorem Budget.sizes (hx : Budget x f N L) {k : ℕ}
    (hk : k < N) (hl : L < 2^477) :
    digit x.pos k < 2^477 ∧ digit x.neg k < 2^477 ∧ digit x.rad k < 2^477 := by
  obtain ⟨a,b,c,ap,an,ar,ha⟩ := hx
  have hb := hl.trans (show 2^477 < base by unfold base; decide +kernel)
  rw [ap.get hk (fun i hi => (ha i (hi.trans_lt hk)).1.trans_lt hb),
    an.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.1.trans_lt hb),
    ar.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.2.1.trans_lt hb)]
  exact ⟨(ha k hk).1.trans_lt hl,(ha k hk).2.1.trans_lt hl,(ha k hk).2.2.1.trans_lt hl⟩

theorem prove {r : ℕ → B} {q : ℕ → Pack} {z : ℕ → ℕ → B} {m n p : ℕ}
    (hp : p ≤ 192) (hm : m < 48)
    (hr : checkWide r m = true) (hq : ∀ i < m, (q i).Is (z i) n)
    (hs : small n (vdot n p r q m) = true) :
    (vdot n p r q m).Is (fun k => B.dot p m r (fun i => z i k)) n := by
  simp only [checkWide,List.all_eq_true,List.mem_range] at hr
  have L : m*prodLim < 2^477 :=
    (Nat.mul_le_mul_right _ hm.le).trans_lt (by unfold prodLim rateBound bound; decide +kernel)
  have Bgt := weighted_budget hr hq
  apply is_round_of hp (fun _ hi => Bgt.sizes hi L) hs
  intro i hi
  rw [Bgt.get hi (L.trans (by unfold base; decide +kernel : 2^477 < base))]
  rfl

end WideWeight

theorem is_vdot_wide {r : ℕ → B} {q : ℕ → Pack} {z : ℕ → ℕ → B} {m n p : ℕ}
    (hp : p ≤ 192) (hm : m < 48)
    (hr : checkWide r m = true) (hq : ∀ i < m, (q i).Is (z i) n)
    (hs : small n (vdot n p r q m) = true) :
    (vdot n p r q m).Is (fun k => B.dot p m r (fun i => z i k)) n :=
  WideWeight.prove hp hm hr hq hs

#print axioms is_vdot_wide
end HHQ.Pack
