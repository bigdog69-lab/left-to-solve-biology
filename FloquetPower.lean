import RoundNine
import MinorFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Descending a return of the signed minors to the least period

A nonzero, nonnegative initial vector becomes strictly positive in every
component. If it returns multiplied by a positive number after several
traversals of the physical orbit, a weighted sum of the successive shifts
is a positive Floquet solution over the least period.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.FloquetPower
open Function Filter Set Topology Basins

/-- Strict positivity propagates from a forcing term to a damped component. -/
private theorem driven {y g : Path} {b T : ℝ} (hT : 0 < T) (h₀ : 0 ≤ y 0)
    (d : ∀ t, 0 ≤ t → HasDerivAt y (g t - b*y t) t)
    (hg : ∀ t ∈ Ioo (0:ℝ) T, 0 < g t) : 0 < y T := by
  let w := fun t => Real.exp (b*t) * y t
  have dw (t : ℝ) (ht : 0 ≤ t) : HasDerivAt w (Real.exp (b*t) * g t) t := by
    apply (((hasDerivAt_id' t).const_mul b).exp.mul (d t ht)).congr_deriv
    ring
  have mono : StrictMonoOn w (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (dw t ht.1).continuousAt.continuousWithinAt)
    intro t h
    rw [interior_Icc] at h
    rw [(dw _ h.1.le).deriv]
    exact mul_pos (Real.exp_pos _) (hg t h)
  have hw : 0 ≤ w 0 := mul_nonneg (Real.exp_pos _).le h₀
  exact pos_of_mul_pos_right (hw.trans_lt
    (mono (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT)) (Real.exp_pos _).le

private theorem first_segment {y : Path} (hy : ContinuousAt y 0) (hp : 0 < y 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, 0 < y t := by
  obtain ⟨l,u,h,hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hy.preimage_mem_nhds (Ioi_mem_nhds hp))
  exact ⟨u,h.2,fun t ht => hl ⟨h.1.trans ht.1,ht.2⟩⟩

/-- Strong positivity for the physical system on signed minors, including
initial vectors on an edge of the nonnegative octant. -/
theorem positive {b : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1) (hx : ∀ t, 0 < X t)
    (f : ℝ → State) (df : ∀ t, 0 ≤ t → HasDerivAt f (minor b (X t) (f t)) t)
    (h0 : 0 ≤ f 0) (hn : f 0 ≠ 0) (t : ℝ) (ht : 0 < t) :
    0 < (f t).1 ∧ 0 < (f t).2.1 ∧ 0 < (f t).2.2 := by
  let x : Path := fun u => (f u).1
  let n : Path := fun u => (f u).2.1
  let r : Path := fun u => (f u).2.2
  have dx (u : ℝ) (hu : 0 ≤ u) : HasDerivAt x (n u - b*x u) u := by
    apply (df u hu).hasFDerivAt.fst.hasDerivAt.congr_deriv
    simp [minor,x,n]
  have dn (u : ℝ) (hu : 0 ≤ u) : HasDerivAt n (r u - (1-b)*n u) u := by
    apply (df u hu).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
    simp [minor,n,r]
  have dr (u : ℝ) (hu : 0 ≤ u) : HasDerivAt r (b*(1-b)*X u*x u - 1*r u) u := by
    apply (df u hu).hasFDerivAt.snd.snd.hasDerivAt.congr_deriv
    simp [minor,r,x]
  change 0 ≤ x 0 ∧ 0 ≤ n 0 ∧ 0 ≤ r 0 at h0
  let good (g : Path) (s : ℝ) := ∀ u ∈ Ioo (0:ℝ) s, 0 < g u
  have toX (s : ℝ) (hs : 0 < s) (h : good n s) : 0 < x s :=
    driven hs h0.1 dx h
  have toN (s : ℝ) (hs : 0 < s) (h : good r s) : 0 < n s :=
    driven hs h0.2.1 dn h
  have toR (s : ℝ) (hs : 0 < s) (h : good x s) : 0 < r s :=
    driven (g := fun u => b*(1-b)*X u*x u) hs h0.2.2 dr
      (fun u hu => mul_pos (mul_pos (mul_pos hb (sub_pos.mpr hb')) (hx u)) (h u hu))
  have propagate {a c : Path}
      (h : ∀ s, 0 < s → good a s → 0 < c s) {s : ℝ} (ha : good a s) : good c s :=
    fun u hu => h u hu.1 (fun z hz => ha z ⟨hz.1,hz.2.trans hu.2⟩)
  have start : ∃ δ : ℝ, 0 < δ ∧ good x δ := by
    rcases h0.1.eq_or_lt with ex|px
    · rcases h0.2.1.eq_or_lt with en|pn
      · rcases h0.2.2.eq_or_lt with er|pr
        · exact (hn (Prod.ext ex.symm (Prod.ext en.symm er.symm))).elim
        obtain ⟨δ,hδ,p⟩ := first_segment (dr 0 le_rfl).continuousAt pr
        exact ⟨δ,hδ,propagate toX (propagate toN p)⟩
      obtain ⟨δ,hδ,p⟩ := first_segment (dn 0 le_rfl).continuousAt pn
      exact ⟨δ,hδ,propagate toX p⟩
    exact first_segment (dx 0 le_rfl).continuousAt px
  obtain ⟨δ,hδ,p⟩ := start
  have allX : good x t := by
    intro u hu
    by_contra! hbad
    have le : δ ≤ u := le_of_not_gt fun h => hbad.not_gt (p u ⟨hu.1,h⟩)
    let B := Icc δ u ∩ x ⁻¹' Iic 0
    have cx : ContinuousOn x (Icc δ u) :=
      fun z hz => (dx z (hδ.le.trans hz.1)).continuousAt.continuousWithinAt
    have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
      (cx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨s,⟨hs,hs'⟩,hmin⟩ := hB.exists_isMinOn
      ⟨u,⟨le,le_rfl⟩,hbad⟩ continuousOn_id
    have prev : good x s := by
      intro z hz
      rcases lt_or_ge z δ with h|h
      · exact p z ⟨hz.1,h⟩
      by_contra! hne
      exact hz.2.not_ge (isMinOn_iff.mp hmin z ⟨⟨h,hz.2.le.trans hs.2⟩,hne⟩)
    exact (show x s ≤ 0 from hs').not_gt
      (toX s (hδ.trans_le hs.1) (propagate toN (propagate toR prev)))
  have allR := propagate toR allX
  exact ⟨toX t ht (propagate toN allR),toN t ht allR,toR t ht allX⟩

#print axioms positive

/-- A sum of the first k translates, weighted by consecutive inverse powers. -/
private def aggregate (r S : ℝ) (f : ℝ → State) : ℕ → ℝ → State
  | 0 => fun _ => 0
  | k+1 => fun t => f t + r⁻¹ • aggregate r S f k (t+S)

private theorem append_last (r S : ℝ) (f : ℝ → State) (k : ℕ) (t : ℝ) :
    aggregate r S f (k+1) t = aggregate r S f k t + (r⁻¹)^k • f (t+k*S) := by
  induction k generalizing t with
  | zero => simp [aggregate]
  | succ k ih =>
    change f t + r⁻¹ • aggregate r S f (k+1) (t+S) = _
    rw [ih (t+S),smul_add,← mul_smul,← add_assoc,
      pow_succ',Nat.cast_succ,add_mul,one_mul,
      show t+S+k*S = t+(k*S+S) by ring]
    rfl

private theorem fold_period {r S : ℝ} {f : ℝ → State} {k : ℕ} (hr : 0 < r)
    (jump : ∀ t, f (t+k*S) = r^k • f t) (t : ℝ) :
    aggregate r S f k (t+S) = r • aggregate r S f k t := by
  have eq := append_last r S f k t
  rw [aggregate,jump,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hr.ne'),
    add_comm _ (f t)] at eq
  have h := congrArg (fun y : State => r • y) (add_left_cancel eq)
  simpa only [smul_inv_smul₀ hr.ne'] using h

private theorem fold_deriv {r S b : ℝ} {X : Path} {f : ℝ → State} (p : Periodic X S)
    (df : ∀ t, HasDerivAt f (minor b (X t) (f t)) t) (k : ℕ) (t : ℝ) :
    HasDerivAt (aggregate r S f k) (minor b (X t) (aggregate r S f k t)) t := by
  induction k generalizing t with
  | zero =>
    exact (hasDerivAt_const t (0 : State)).congr_deriv (map_zero (minorOp b (X t))).symm
  | succ k ih =>
    apply ((df t).add (((ih (t+S)).comp_add_const t S).const_smul r⁻¹)).congr_deriv
    rw [p t]
    exact ((map_add (minorOp b (X t)) (f t) (r⁻¹ • aggregate r S f k (t+S))).trans
      (congrArg ((minorOp b (X t) (f t)) + ·)
        (map_smul (minorOp b (X t)) r⁻¹ (aggregate r S f k (t+S))))).symm

private theorem fold_pos {r S : ℝ} {f : ℝ → State} (hr : 0 < r)
    (pos : ∀ t, 0 < (f t).1 ∧ 0 < (f t).2.1 ∧ 0 < (f t).2.2)
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    0 < (aggregate r S f k t).1 ∧ 0 ≤ (aggregate r S f k t).2.1 ∧
      0 ≤ (aggregate r S f k t).2.2 := by
  have nonneg (i : ℕ) (u : ℝ) : 0 ≤ aggregate r S f i u := by
    induction i generalizing u with
    | zero => exact le_rfl
    | succ i ih =>
      obtain ⟨hx,hn,hy⟩ := pos u
      have h := ih (u+S)
      have hi := (inv_pos.mpr hr).le
      exact ⟨add_nonneg hx.le (mul_nonneg hi h.1),add_nonneg hn.le (mul_nonneg hi h.2.1),
        add_nonneg hy.le (mul_nonneg hi h.2.2)⟩
  have h := nonneg k t
  refine ⟨?_,h.2.1,h.2.2⟩
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ j =>
    exact add_pos_of_pos_of_nonneg (pos t).1
      (mul_nonneg (inv_pos.mpr hr).le (nonneg j (t+S)).1)

/-- This descent uses no eigenvalue separation or uniqueness of a multiplier. -/
theorem descend {r S b : ℝ} {X : Path} {f : ℝ → State} {k : ℕ} (hr : 0 < r)
    (hk : 0 < k) (p : Periodic X S) (df : ∀ t, HasDerivAt f (minor b (X t) (f t)) t)
    (pos : ∀ t, 0 < (f t).1 ∧ 0 < (f t).2.1 ∧ 0 < (f t).2.2)
    (jump : ∀ t, f (t+k*S) = r^k • f t) : Nonempty (HighGain.Minors b S r X) := by
  let g := aggregate r S f k
  refine ⟨⟨fun t => (g t).1,fun t => (g t).2.1,fun t => (g t).2.2,
    fold_pos hr pos k hk,?_,?_⟩⟩
  · intro t
    have dg : HasDerivAt g (minor b (X t) (g t)) t := fold_deriv p df k t
    have d := dg.hasFDerivAt
    refine ⟨d.fst.hasDerivAt.congr_deriv ?_,d.snd.fst.hasDerivAt.congr_deriv ?_,
      d.snd.snd.hasDerivAt.congr_deriv ?_⟩ <;> simp [minor]
  intro t
  have h : g (t+S) = r • g t := fold_period hr jump t
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

#print axioms descend

/-- On a positive periodic coefficient, a single return of a nonnegative
initial vector gives the shift relation and strict positivity on the whole line. -/
theorem extend {b T ρ : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1) (hx : ∀ t, 0 < X t)
    (hc : Continuous X) (hT : 0 < T) (p : Periodic X T) (hr : 0 < ρ) (f : ℝ → State)
    (df : ∀ t, HasDerivAt f (minor b (X t) (f t)) t)
    (h0 : 0 ≤ f 0) (hn : f 0 ≠ 0) (he : f T = ρ • f 0) :
    (∀ t, 0 < (f t).1 ∧ 0 < (f t).2.1 ∧ 0 < (f t).2.2) ∧
      ∀ t, f (t+T) = ρ • f t := by
  have shift : (fun t => f (t+T)) = fun t => ρ • f t := by
    apply minor_unique (b := b) hc
    · intro t
      rw [← p t]
      exact (df (t+T)).comp_add_const t T
    · intro t
      exact ((df t).const_smul ρ).congr_deriv (map_smul (minorOp b (X t)) ρ (f t)).symm
    simpa only [zero_add] using he
  have jump (t : ℝ) (n : ℕ) : f (t+n*T) = ρ^n • f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,congrFun shift (t+n*T),ih,
        pow_succ',mul_smul]
  refine ⟨?_,fun t => congrFun shift t⟩
  intro t
  obtain ⟨n,hn'⟩ := exists_nat_gt (-t/T)
  have ht : 0 < t + n*T := by linarith only [(div_lt_iff₀ hT).mp hn']
  have h := positive hb hb' hx f (fun u _ => df u) h0 hn _ ht
  rw [jump] at h
  have hp := (pow_pos hr n).le
  exact ⟨pos_of_mul_pos_right h.1 hp,pos_of_mul_pos_right h.2.1 hp,
    pos_of_mul_pos_right h.2.2 hp⟩

theorem lift {b T ρ : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1) (hx : ∀ t, 0 < X t)
    (hc : Continuous X) (hT : 0 < T) (p : Periodic X T) (hr : 0 < ρ) (f : ℝ → State)
    (df : ∀ t, HasDerivAt f (minor b (X t) (f t)) t)
    (h0 : 0 ≤ f 0) (hn : f 0 ≠ 0) (he : f T = ρ • f 0) :
    Nonempty (HighGain.Minors b T ρ X) := by
  obtain ⟨pos,jump⟩ := extend hb hb' hx hc hT p hr f df h0 hn he
  apply descend hr (k := 1) one_pos p df pos
  intro t
  simpa only [Nat.cast_one,one_mul,pow_one] using jump t

#print axioms lift

/-- A returning nonnegative solution of the minor equations on the forward
orbit witnesses a failing multiplier at the same gain. The return time
may be any positive period. -/
theorem read {m b T ρ : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : Cycle m b) (hT : 0 < T)
    (hp : ∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t)
    (hr : 1 ≤ ρ) (f : ℝ → State)
    (df : ∀ t, 0 ≤ t → HasDerivAt f (minor b (c.x t) (f t)) t)
    (h0 : 0 ≤ f 0) (hn : f 0 ≠ 0) (he : f T = ρ • f 0) :
    ∃ r, RoundNine.cycles b m r ∧ 1 ≤ r := by
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun t => (c.eqs.2.1 t).1.continuousAt
  obtain ⟨g,dg,hg⟩ := minor_exists b hc (f 0)
  have hT' : g T = f T :=
    minor_eqOn hc (T := T) (fun t _ => dg t) (fun t ht => df t ht.1)
      hg (right_mem_Icc.mpr hT.le)
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨pos,jump⟩ := extend hb hb' (fun t => (c.eqs.1 t).1) hc hT (fun t => (hp t).1) hr'
    g dg (by rw [hg]; exact h0) (by rw [hg]; exact hn) (by rw [hT',hg,he])
  obtain ⟨S,hS,pS,lS⟩ := Cone.exists_least hm hb hb' c.eqs
  obtain ⟨k,hk,hkT⟩ := Cone.multiple hS pS lS hT hp
  let r := ρ ^ (k : ℝ)⁻¹
  have hrk : r^k = ρ := Real.rpow_inv_natCast_pow hr'.le hk.ne'
  have hr1 : 1 ≤ r := Real.one_le_rpow hr (by positivity)
  refine ⟨r,⟨c,S,⟨hS,pS,lS⟩,?_⟩,hr1⟩
  apply descend (zero_lt_one.trans_le hr1) hk (fun t => (pS t).1) dg pos
  intro t
  rw [hkT,hrk,jump]

#print axioms read
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.FloquetPower
