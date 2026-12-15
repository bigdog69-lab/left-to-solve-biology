import HHBranch
import HHProjection
import HHEventFinish
import HHBundleVerified

/-!
# Physical fold from two sets of Taylor tables

Use a single 128-bit enclosure of the current on both the shooting ball
and the larger windows required for regularity. All 48 ordinary and event
readouts are checked, as are the packet links, time spans, tube sums and
endpoint sums. The same mixed table supplies the physical trajectory.
-/
noncomputable section
open HHVar HHShooting HHActual HHBundle HHMesh HHBound
namespace HHJoint

def PairTables : Prop := ∀ k < 48,
    CertList 192 (centerField (trial 3)) pairRead (pairRows k)

def MixedTables : Prop :=
  ∀ J : ℝ, |J - trial 3| ≤ HHWindow.width → ∀ k < 48, ∀ j < 5, ¬(k = 0 ∧ j = 0) →
    CertList 128 (mixedField J (HHRaw.drive k j).1) quadRead (quadRows k j)

theorem fold_of_tables (p : PairTables) (m : MixedTables) : HHFold.Target := by
  apply fold ⟨HHArrival.center_raw, HHArrival.panel_raw⟩ HHBundle.checked
  refine ⟨project (fun J hj k hk => m J hj k hk 1 (by decide) (by omega)), p, ?_⟩
  intro z hz k hk j hj ok
  have r : dist (z 3) (trial 3) ≤ radius := (dist_le_pi_dist _ _ _).trans hz
  rw [Real.dist_eq] at r
  exact m _ (r.trans (by norm_num [radius,HHWindow.width])) k hk j hj ok

#print axioms fold_of_tables
end HHJoint
