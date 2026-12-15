import HHEncloseDigits
import HHWeights

/-!
# Packed weighted sums

The same scalar rate coefficient weights every digit of a packed power
series. A single sum of products computes all degrees before rounding.
-/
namespace HHQ.Pack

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

private def prodLim := 2 * ((3*bound)*(3*bound))

private theorem prod_bound {a b c d : ℕ}
    (ha : a ≤ 3*bound) (hb : b ≤ 3*bound) (hc : c ≤ 3*bound) (hd : d ≤ 3*bound) :
    a*b+c*d ≤ prodLim := by
  rw [prodLim,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)

private theorem Budget.weight {r : B} (hr : fits r = true) (hx : x.Is f N) :
    Budget (raw (weight r) x) (fun i => r.raw (f i)) N prodLim := by
  rw [fits,decide_eq_true_eq] at hr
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
    (hr : ∀ i < n, fits (r i) = true) (hq : ∀ i < n, (q i).Is (f i) N) :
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
    (hk : k < N) (hl : L < 2^475) :
    digit x.pos k < 2^475 ∧ digit x.neg k < 2^475 ∧ digit x.rad k < 2^475 := by
  obtain ⟨a,b,c,ap,an,ar,ha⟩ := hx
  have hb := hl.trans (show 2^475 < base by unfold base; decide +kernel)
  rw [ap.get hk (fun i hi => (ha i (hi.trans_lt hk)).1.trans_lt hb),
    an.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.1.trans_lt hb),
    ar.get hk (fun i hi => (ha i (hi.trans_lt hk)).2.2.1.trans_lt hb)]
  exact ⟨(ha k hk).1.trans_lt hl,(ha k hk).2.1.trans_lt hl,(ha k hk).2.2.1.trans_lt hl⟩

theorem weighted_raw {r : ℕ → B} {q : ℕ → Pack} {f : ℕ → ℕ → B} {n N k : ℕ}
    (hr : check r n = true) (hq : ∀ i<n, (q i).Is (f i) N)
    (hk : k<N) (hn : n<1024) :
    (weighted r q n).atB k = B.accum (fun i => (r i).raw (f i k)) n := by
  simp only [check,List.all_eq_true,List.mem_range] at hr
  have hlim : 1024*prodLim < base := by unfold prodLim base bound; decide +kernel
  exact (weighted_budget hr hq).get hk ((Nat.mul_le_mul_right _ hn.le).trans_lt hlim)

theorem weighted_small {r : ℕ → B} {q : ℕ → Pack} {f : ℕ → ℕ → B} {n N k : ℕ}
    (hr : check r n = true) (hq : ∀ i<n, (q i).Is (f i) N)
    (hk : k<N) (hn : n<1024) :
    digit (weighted r q n).pos k < 2^475 ∧ digit (weighted r q n).neg k < 2^475 ∧
    digit (weighted r q n).rad k < 2^475 := by
  simp only [check,List.all_eq_true,List.mem_range] at hr
  have hlim : 1024*prodLim < 2^475 := by unfold prodLim bound; decide +kernel
  exact (weighted_budget hr hq).sizes hk ((Nat.mul_le_mul_right _ hn.le).trans_lt hlim)

theorem weighted_eq {r : ℕ → B} {q : ℕ → Pack} {f : ℕ → ℕ → B} {n N p k : ℕ}
    (hr : check r n = true) (hq : ∀ i<n, (q i).Is (f i) N)
    (hk : k<N) (_hk' : k<1024) (hn : n<1024) :
    ((weighted r q n).atB k).rnd p = B.dot p n r (fun i => f i k) := by
  rw [weighted_raw hr hq hk hn]
  rfl

#print axioms weighted_eq
end HHQ.Pack
