import Realize
import Persistence
import Chart
import Sparse
import FourCycles.CycleIsolation
import FourCycles.FourLower

/-!
A positive cycle lower bound does not need a distribution theorem.
Exactly three in this network follows from the *global* bound of four
and the transformed fourth cycle surrounding a point with negative X.
-/
namespace Chemical
open QuadraticODE Set

theorem reachesThree :
    3 ≤ (positiveCycles (flow (realize chartField))).encard := by
  rw [realized chartField chartKinetic]
  have hc := FourCycles.Shi.primary
  rw [chartConj.nest_count] at hc
  apply hc.trans
  apply Set.encard_mono
  intro Γ hΓ
  refine ⟨(chartField.mem_cycles_iff_pointIsolated Γ).mp hΓ.1, ?_⟩
  exact persists chartField (strongFaces chartField chartKinetic) Γ hΓ.1.1
    (touch hΓ.2.2 chartZero)

theorem chartExcludes :
    1 ≤ (cycles chartField.eval \ positiveCycles chartField.eval).encard := by
  have hc := FourCycles.Shi.secondary
  rw [chartConj.nest_count] at hc
  apply hc.trans
  apply Set.encard_mono
  intro Γ hΓ
  refine ⟨(chartField.mem_cycles_iff_pointIsolated Γ).mp hΓ.1, ?_⟩
  intro hp
  have hn : (chartConj.map (1,0)).1 < 0 := by
    change 20*chartK-chartM + (-20)*1 + 1*0 < 0
    norm_num [chartK,chartM]
  exact (not_lt.mpr hn.le) (insideX hp.2 hΓ.2.2)

theorem exactChart (global : Claim) :
    (positiveCycles (flow (realize chartField))).encard = 3 := by
  refine le_antisymm ?_ reachesThree
  rw [realized chartField chartKinetic]
  have hq : quadratic chartField.eval :=
    (FourCycles.Field.representable_iff _).mp ⟨chartField, rfl⟩
  have he := (global.1 _ hq).2.1
  have hs : positiveCycles chartField.eval ⊆ cycles chartField.eval := fun _ h => h.1
  have add : (positiveCycles chartField.eval).encard + 1 ≤ 4 := by
    calc
      _ ≤ (positiveCycles chartField.eval).encard +
          (cycles chartField.eval \ positiveCycles chartField.eval).encard :=
            add_le_add le_rfl chartExcludes
      _ = (cycles chartField.eval).encard := by
        rw [← encard_union_eq disjoint_sdiff_right, union_sdiff_cancel hs]
      _ ≤ 4 := he
  have hf : (positiveCycles chartField.eval).encard ≤ (↑(4:ℕ) : ℕ∞) := by
    simpa using ((Set.encard_mono hs).trans he)
  obtain ⟨_,n,hn,_⟩ := encard_le_coe_iff.mp hf
  rw [hn] at add ⊢
  have hh : n+1 ≤ 4 := by exact_mod_cast add
  have h3 : n ≤ 3 := by omega
  exact_mod_cast h3

end Chemical
