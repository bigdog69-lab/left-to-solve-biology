import ThreeEnd
import TraceHopf

/-!
# Sharp one-cycle thresholds and the three-channel crossing question

The proofs here use no finite-strip criterion or computer-assisted
return-map input. The reverse implication is obtained by a bifurcation
argument directly in Lean. Rates can be chosen rational on the two
witness families, by density on the open interval below the crossing.
-/
namespace Chemical.Three
open FourCycles Trace Set Filter
open scoped Topology
noncomputable section

/-- Forget only the rates. Multiplicities and order of channels are retained. -/
def skeleton (rs : List Reaction) := rs.map (fun r => (r.src,r.dst))

def Oscillates (rs : List Reaction) :=
  ∃ ts, skeleton ts = skeleton rs ∧ (positiveCycles (flow ts)).Nonempty

def AdmitsCrossing (rs : List Reaction) :=
  ∃ ts, skeleton ts = skeleton rs ∧ ∃ b, Crossing (ordered b ts)

private def retune (b : Bool) (ℓ : ℝ) (h : 0 < ℓ) (a : Reaction) :=
  if b then flip (tune ℓ h (flip a)) else tune ℓ h a

theorem ordered_twice (rs : List Reaction) (b : Bool) : ordered b (ordered b rs) = rs := by
  cases b
  · rfl
  · change (rs.map flip).map flip = rs
    rw [List.map_map,show flip ∘ flip = id from funext flip_twice,List.map_id]

private theorem skeleton_retune (rs : List Reaction) (b : Bool) (ℓ : ℝ) (h : 0 < ℓ) :
    skeleton (rs.map (retune b ℓ h)) = skeleton rs := by
  unfold skeleton
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  cases b
  · rfl
  · have he := congrArg (fun a : Reaction => (a.src,a.dst)) (flip_twice r)
    exact he

private theorem tune_order (rs : List Reaction) (b : Bool) (ℓ : ℝ) (h : 0 < ℓ) :
    ordered b (rs.map (retune b ℓ h)) = (ordered b rs).map (tune ℓ h) := by
  cases b
  · rfl
  · change (rs.map (retune true ℓ h)).map flip = (rs.map flip).map (tune ℓ h)
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun r _ => flip_twice (tune ℓ h (flip r))

/-- Existence for some rates is equivalent to admitting the explicit
transverse crossing of Trace.Crossing at some rates. -/
theorem oscillates_iff (rs : List Reaction) (hl : rs.length ≤ 3) :
    Oscillates rs ↔ AdmitsCrossing rs := by
  constructor
  · rintro ⟨ts,he,ho⟩
    have ht : ts.length = rs.length := by simpa [skeleton] using congrArg List.length he
    exact ⟨ts,he,crosses (ht.trans_le hl) ho⟩
  rintro ⟨ts,he,b,hb⟩
  obtain ⟨ℓ,hℓ,hc⟩ := hb.attain
  rw [← tune_order] at hc
  have ho := ordered_cycle (cycle_network hc) b
  rw [ordered_twice] at ho
  exact ⟨_,(skeleton_retune ts b ℓ hℓ).trans he,by simpa [HasCycle,network_eval] using ho⟩

theorem witness_rates (b : Bool) : RationalRates (witness b) := by
  intro a ha
  cases b
  · simp [witness] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨1,by norm_num⟩
    · exact ⟨1/2,by norm_num⟩
    · exact ⟨1/2,by norm_num⟩
  · simp [witness] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨1,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨1/2,by norm_num⟩
    · exact ⟨1/2,by norm_num⟩

/-- For any rational-rate network with this crossing, some rational
rate multiplier below the crossing gives a positive isolated cycle. -/
theorem rationalTuning {rs : List Reaction} (h : Crossing rs) (hr : RationalRates rs) :
    ∃ (q : ℚ) (hq : 0 < (q:ℝ)),
      RationalRates (rs.map (tune q hq)) ∧
      (positiveCycles (flow (rs.map (tune q hq)))).Nonempty := by
  obtain ⟨L,hL,hn⟩ := h.nearby
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < L from ha)
  obtain ⟨hp,ho⟩ := hs ⟨hq,hq'⟩
  refine ⟨q,hp,?_,ho⟩
  intro r h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,hk⟩ := hr w hw
  exact ⟨k*q^(counts w.src).2,by simp [tune,hk]⟩

/-- One isolated cycle, unrestricted products, rational rates. -/
theorem minimumThree :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧ RationalRates rs ∧
      (positiveCycles (flow rs)).Nonempty} 3 := by
  constructor
  · obtain ⟨q,hq,hr,ho⟩ := rationalTuning (witnessCrossing false) (witness_rates false)
    exact ⟨_,by rw [List.length_map]; rfl,hr,ho⟩
  rintro _ ⟨rs,rfl,_,ho⟩
  exact atLeastThree ho

/-- One isolated cycle, products of size ≤3, rational rates. -/
theorem minimumFourBounded :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧ RationalRates rs ∧
      (∀ r ∈ rs, r.dst.1 + r.dst.2 ≤ 3) ∧ (positiveCycles (flow rs)).Nonempty} 4 := by
  constructor
  · obtain ⟨q,hq,hr,ho⟩ := rationalTuning (witnessCrossing true) (witness_rates true)
    refine ⟨_,by rw [List.length_map]; rfl,hr,?_,ho⟩
    intro r h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    simp [witness] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> norm_num [tune]
  rintro _ ⟨rs,rfl,_,hb,ho⟩
  exact boundedFour hb ho

#print axioms Chemical.Three.oscillates_iff
#print axioms Chemical.Three.minimumThree
#print axioms Chemical.Three.minimumFourBounded
end
end Chemical.Three
