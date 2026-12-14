import PositiveHyperbolic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational approximation on the same network

Once a positive limit cycle exists for at most three channels, there
are arbitrarily close rational choices of all the rates with the same
property. In fact one may round every rate strictly upwards.
-/
namespace Chemical.Three
open FourCycles Set Filter
open scoped Topology
noncomputable section

private theorem interval (n : ℕ) (r : Reaction) :
    ∃ q : ℚ, r.rate < (q:ℝ) ∧ (q:ℝ) < r.rate + 1 / ((n:ℝ)+1) :=
  exists_rat_btwn (lt_add_of_pos_right r.rate (by positivity))

private def up (n : ℕ) (r : Reaction) : Reaction :=
  ⟨r.src,r.dst,(interval n r).choose,r.pos.trans (interval n r).choose_spec.1⟩

private theorem rate_limit (r : Reaction) :
    Tendsto (fun n => (up n r).rate) atTop (𝓝 r.rate) := by
  have ht : Tendsto (fun n : ℕ => r.rate + 1/((n:ℝ)+1)) atTop (𝓝 r.rate) := by
    simpa using (tendsto_const_nhds (x := r.rate)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (interval n r).choose_spec.1.le)
    (fun n => (interval n r).choose_spec.2.le)

private def row (r : Reaction) : Flow.Coeff :=
  Flow.coefficients (network [⟨r.src,r.dst,1,zero_lt_one⟩])

private theorem cons (r : Reaction) (rs : List Reaction) :
    Flow.coefficients (network (r :: rs)) =
      r.rate • row r + Flow.coefficients (network rs) := by
  ext i
  all_goals
    fin_cases i <;> cases h : r.src <;>
      simp [network,row,plus,one,Flow.coefficients,h]

private theorem approximate (rs : List Reaction) :
    Tendsto (fun n => Flow.coefficients (network (rs.map (up n)))) atTop
      (𝓝 (Flow.coefficients (network rs))) := by
  induction rs with
  | nil => exact tendsto_const_nhds
  | cons r rs ih =>
    simp only [List.map_cons,cons]
    exact ((rate_limit r).smul (tendsto_const_nhds (x := row r))).add ih

/-- A simultaneous rational approximation that preserves oscillation.
The index in the sequence is common to all the reactions. -/
theorem rational_dense {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) :
    ∃ f : ℕ → Reaction → Reaction,
      (∀ n r, (f n r).src = r.src ∧ (f n r).dst = r.dst ∧
         r.rate < (f n r).rate ∧ (f n r).rate < r.rate + 1/((n:ℝ)+1)) ∧
      (∀ n, RationalRates (rs.map (f n))) ∧
      ∀ᶠ n in atTop, (positiveCycles (flow (rs.map (f n)))).Nonempty := by
  refine ⟨up,fun n r => ⟨rfl,rfl,(interval n r).choose_spec⟩,?_,?_⟩
  · intro n a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨(interval n r).choose,rfl⟩
  simpa only [Flow.field_coefficients,network_eval] using (approximate rs).eventually (robust hl ho)

theorem rational_iff (rs : List Reaction) (hl : rs.length ≤ 3) :
    Oscillates rs ↔ ∃ ts, skeleton ts = skeleton rs ∧ RationalRates ts ∧
      (positiveCycles (flow ts)).Nonempty := by
  constructor
  · rintro ⟨ts,he,ho⟩
    have ht : ts.length = rs.length := by simpa [skeleton] using congrArg List.length he
    obtain ⟨f,hf,hq,hp⟩ := rational_dense (ht.trans_le hl) ho
    obtain ⟨n,hn⟩ := hp.exists
    refine ⟨ts.map (f n),Eq.trans ?_ he,hq n,hn⟩
    unfold skeleton
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    exact Prod.ext (hf n r).1 (hf n r).2.1
  rintro ⟨ts,he,_,ho⟩
  exact ⟨ts,he,ho⟩

#print axioms rational_dense
#print axioms rational_iff
end
end Chemical.Three
