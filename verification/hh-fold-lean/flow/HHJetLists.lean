import HHJetSteps
import HHLink
import HHEventPoly

/-!
# Chaining synchronized Taylor enclosures

The verified schedules supply a common stamp at each step. Matching packed
endpoints are decoded to transfer all component bounds simultaneously. The
last step permits a variable stopping time, including an exact endpoint.
-/
noncomputable section
open Set HHMesh HHBundle HHEnclose HHShooting
open scoped ContDiff
namespace HHVar

variable {P k n : ℕ} {as bs : List Raw}

private theorem valid (ok : checkList P k as = true) :
    (as.map Raw.ticks = schedule P k ∧ ∀ a ∈ as, 0 < a.ticks ∧ a.arith P = true) ∧
    (match as with | [] => false | a::r => linked P a.out r) = true := by
  cases as <;> simpa only [checkList,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] using ok

theorem length_pos (ok : checkList P k as = true) : 0 < as.length := by
  cases as with
  | nil => exact False.elim (by simpa using (valid ok).2)
  | cons => simp

theorem length_eq (oka : checkList P k as = true) (okb : checkList P k bs = true) :
    as.length = bs.length := by
  simpa using congrArg List.length ((valid oka).1.1.trans (valid okb).1.1.symm)

private theorem adj {a : Raw} {r : List Raw} (h : linked P a.out r = true)
    (m : n < r.length) :
    (front ((a::r).drop n)).out = code P (front ((a::r).drop (n+1))) := by
  induction n generalizing a r with
  | zero =>
    cases r with
    | nil => simp at m
    | cons b r =>
      simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1
  | succ n ih =>
    cases r with
    | nil => simp at m
    | cons b r =>
      simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
      exact ih h.2 (by simpa using m)

private theorem transfer (ok : checkList P k as = true) (m : n+1 < as.length) :
    (front (as.drop n)).finish P = (front (as.drop (n+1))).start P := by
  apply raw_link
  cases as with
  | nil => simp at m
  | cons a r => exact adj (a:=a) (r:=r) (valid ok).2 (by simpa using m)

private theorem front_eq (m : n < as.length) : front (as.drop n) = as[n] := by
  rw [front,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem m]
  rfl

private theorem front_last (as : List Raw) :
    front (as.drop (as.length-1)) = back as := by
  rw [front,back,List.headD_eq_head?_getD,List.head?_drop,List.getLast?_eq_getElem?]

private theorem synced (oka : checkList P k as = true) (okb : checkList P k bs = true)
    (m : n < as.length) : (front (as.drop n)).time P = (front (bs.drop n)).time P := by
  have mb : n < bs.length := (length_eq oka okb) ▸ m
  have h := congrArg (fun l => l[n]?) ((valid oka).1.1.trans (valid okb).1.1.symm)
  simp only [List.getElem?_map,List.getElem?_eq_getElem m,List.getElem?_eq_getElem mb,
    Option.map_some,Option.some.injEq] at h
  rw [front_eq m,front_eq mb,Raw.time,Raw.time,h]

theorem last_time (oka : checkList P k as = true) (okb : checkList P k bs = true) :
    (back as).time P = (back bs).time P := by
  rw [← front_last as,← front_last bs,← length_eq oka okb]
  exact synced oka okb (by have := length_pos oka; omega)

private theorem packet_ok (ok : checkList P k as = true) (m : n < as.length) :
    0 < (front (as.drop n)).time P ∧ (front (as.drop n)).arith P = true := by
  rw [front_eq m]
  obtain ⟨ht,ha⟩ := (valid ok).1.2 _ (List.getElem_mem m)
  refine ⟨?_,ha⟩
  unfold Raw.time
  split <;> positivity

theorem last_arith (ok : checkList P k as = true) :
    (back as).arith P = true := by
  rw [← front_last as]
  exact (packet_ok ok (by have := length_pos ok; omega : as.length-1 < as.length)).2

theorem last_pos (ok : checkList P k as = true) :
    0 < (back as).time P := by
  rw [← front_last as]
  exact (packet_ok ok (by have := length_pos ok; omega : as.length-1 < as.length)).1

private def stamp (P : ℕ) (as : List Raw) (n : ℕ) :=
  ((as.take n).map (fun a => a.time P)).sum

private theorem stamp_succ (m : n < as.length) :
    stamp P as (n+1) = stamp P as n + (front (as.drop n)).time P := by
  rw [stamp,stamp,front_eq m,List.take_succ_eq_append_getElem m,
    List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

private theorem stamp_mono (ok : checkList P k as = true) : Monotone (stamp P as) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n < as.length
  · rw [stamp_succ h]
    exact le_add_of_nonneg_right (packet_ok ok h).1.le
  · unfold stamp
    rw [List.take_of_length_le (by omega : as.length ≤ n),
      List.take_of_length_le (by omega : as.length ≤ n+1)]

private theorem stamp_last (ok : checkList P k as = true) :
    stamp P as (as.length-1) = (as.map (fun a => a.time P)).sum - (back as).time P := by
  have m := length_pos ok
  have h := stamp_succ (P:=P) (by omega : as.length-1 < as.length)
  rw [Nat.sub_add_cancel m,front_last] at h
  rw [eq_sub_iff_add_eq,← h, stamp,List.take_length]

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E}
    {L : ι → E →L[ℝ] Phase} {xs : ι → List Raw} {D T : ℝ} {γ : ℝ → E}

private theorem front_eq_back (c : ι) (ok : ∀ i, checkList P k (xs i) = true) :
    (fun i => front ((xs i).drop ((xs c).length-1))) = back ∘ xs := by
  funext i
  rw [length_eq (ok c) (ok i),front_last]
  rfl

theorem last_cert (c : ι) (ok : ∀ i, checkList P k (xs i) = true)
    (cert : CertList P G L xs) : StepCert P G L (back ∘ xs) := by
  rw [← front_eq_back c ok]
  apply cert
  intro i
  rw [length_eq (ok c) (ok i)]
  have := length_pos (ok i)
  omega

variable [Finite ι]

private theorem run_step {a : ι → Raw} {s u : ℝ}
    (arith : ∀ i, (a i).arith P = true) (cert : StepCert P G L a)
    (smooth : ContDiff ℝ ∞ G) (init : Starts P L a (γ s))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t)
    (hs : 0 ≤ s) (hu : s ≤ u) (ht : u ≤ T) (short : ∀ i, u-s ≤ (a i).time P) :
    γ u ∈ Tube P L a ∧ enclosure G (degree P) (Tube P L a) (γ s) (u-s) (γ u) ∧
    ∀ i, u-s = (a i).time P → ((a i).finish P).InP P (L i (γ u)) := by
  have shifted (t : ℝ) (m : t ∈ Icc 0 (u-s)) :
      HasDerivAt (fun r => γ (s+r)) (G (γ (s+t))) t :=
    (run _ ⟨add_nonneg hs m.1,by linarith [m.2]⟩).comp_const_add s t
  have h := step arith cert smooth (by simpa using init : Starts P L a (γ (s+0)))
    shifted short (u-s) ⟨sub_nonneg.mpr hu,le_rfl⟩
  simpa only [add_zero,add_sub_cancel] using h

private theorem iterate (c : ι) (ok : ∀ i, checkList P k (xs i) = true)
    (cert : CertList P G L xs) (smooth : ContDiff ℝ ∞ G)
    (init : Starts P L (front ∘ xs) (γ 0))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t)
    (m : n < (xs c).length) (le : stamp P (xs c) n ≤ T) :
    Starts P L (fun i => front ((xs i).drop n)) (γ (stamp P (xs c) n)) := by
  induction n with
  | zero => simpa [stamp,Function.comp_def] using init
  | succ n ih =>
    have m' : ∀ i, n < (xs i).length := fun i => by
      rw [length_eq (ok i) (ok c)]
      omega
    have m'' : ∀ i, n+1 < (xs i).length := fun i => by
      rw [length_eq (ok i) (ok c)]
      exact m
    have h := stamp_mono (ok c) (Nat.le_succ n)
    have h0 : 0 ≤ stamp P (xs c) n := by
      simpa only [stamp,List.take_zero,List.map_nil,List.sum_nil] using
        stamp_mono (ok c) (Nat.zero_le n)
    have st (i : ι) :
        stamp P (xs c) (n+1) - stamp P (xs c) n = (front ((xs i).drop n)).time P := by
      rw [stamp_succ (m' c),add_sub_cancel_left,synced (ok c) (ok i) (m' c)]
    have hstep := run_step (a:=fun i => front ((xs i).drop n))
      (fun i => (packet_ok (ok i) (m' i)).2)
      (cert n m') smooth (ih (m' c) (h.trans le)) run h0 h le (fun i => (st i).le)
    intro i
    rw [← transfer (ok i) (m'' i)]
    exact hstep.2.2 i (st i)

/-- The initial vector of the last step and an enclosure at an arbitrary
stopping time in that step, including its two endpoints. -/
theorem terminal (c : ι) (ok : ∀ i, checkList P k (xs i) = true)
    (cert : CertList P G L xs) (smooth : ContDiff ℝ ∞ G)
    (span : ((xs c).map (fun a => a.time P)).sum = D)
    (init : Starts P L (front ∘ xs) (γ 0))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t)
    (lt : D - (back (xs c)).time P ≤ T) (ge : T ≤ D) :
    let a := back ∘ xs
    let t := D - (a c).time P
    Starts P L a (γ t) ∧ γ T ∈ Tube P L a ∧
      enclosure G (degree P) (Tube P L a) (γ t) (T-t) (γ T) := by
  have hstamp := stamp_last (ok c)
  rw [span] at hstamp
  have m : (xs c).length - 1 < (xs c).length := by have := length_pos (ok c); omega
  have hs := iterate c ok cert smooth init run m (hstamp.le.trans lt)
  rw [front_eq_back c ok,hstamp] at hs
  have hn : 0 ≤ D - (back (xs c)).time P := by
    rw [← hstamp]
    simpa only [stamp,List.take_zero,List.map_nil,List.sum_nil] using
      stamp_mono (ok c) (Nat.zero_le ((xs c).length-1))
  have h := run_step (a:=back ∘ xs) (fun i => last_arith (ok i))
    (last_cert c ok cert) smooth hs run hn lt le_rfl (fun i => by
      rw [Function.comp_apply,last_time (ok i) (ok c)]
      linarith)
  exact ⟨hs,h.1,h.2.1⟩

theorem finish (c : ι) (ok : ∀ i, checkList P k (xs i) = true)
    (cert : CertList P G L xs) (smooth : ContDiff ℝ ∞ G)
    (span : ((xs c).map (fun a => a.time P)).sum = T)
    (init : Starts P L (front ∘ xs) (γ 0))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t) :
    ∀ i, ((back (xs i)).finish P).InP P (L i (γ T)) := by
  obtain ⟨hs,_,he⟩ := terminal c ok cert smooth span init run
    (sub_le_self _ (last_pos (ok c)).le) le_rfl
  intro i
  have h := last_cert c ok cert _ hs i
  have eq : T - (T - ((back ∘ xs) c).time P) = ((back ∘ xs) i).time P := by
    rw [sub_sub_cancel]
    exact last_time (ok c) (ok i)
  exact (Box.sound h (last_arith (ok i))
    ⟨by rw [eq]; exact (last_pos (ok i)).le,eq.le⟩ he).2 eq

theorem bounded_of_terminal (c : ι) (ok : ∀ i, checkList P k (xs i) = true)
    (cert : CertList P G L xs) (smooth : ContDiff ℝ ∞ G)
    (span : ((xs c).map (fun a => a.time P)).sum = D)
    (init : Starts P L (front ∘ xs) (γ 0))
    (run : ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t)
    (lt : D - (back (xs c)).time P ≤ T) (ge : T ≤ D) :
    let a := back ∘ xs
    let t := D - (a c).time P
    let s := (T-t) / (a c).time P
    s ∈ Icc (0:ℝ) 1 ∧ ∀ i, HHArrival.Bounded P ((a i).coeffs P) s (L i (γ T)) := by
  obtain ⟨hs,_,he⟩ := terminal c ok cert smooth span init run lt ge
  have hp := last_pos (ok c)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr lt) hp.le, (div_le_one hp).mpr ?_⟩, ?_⟩
  · simp only [Function.comp_apply]
    linarith
  intro i
  apply HHArrival.bounded_of_cert (last_cert c ok cert _ hs i) (Raw.coeffs_length _ _)
  simp only [Function.comp_apply]
  rw [last_time (ok i) (ok c),← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  exact he

#print axioms HHVar.finish
#print axioms HHVar.terminal
#print axioms HHVar.bounded_of_terminal
end HHVar
