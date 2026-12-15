import HHEventChecks
import HHEventTimes
import HHDelivery

/-! Transfer from the final Taylor slabs at the crossing to all shooting
residual and linearization inequalities. Only pointwise field values and
first derivatives of the field remain to be bounded at the event. -/
noncomputable section
namespace HHArrival
open HHQ HHJet HHShooting HHActual

theorem center_start {r : ℝ} {x a : Phase}
    (hr : timeC.In 192 r) (s : x.1 = 20)
    (hx : Bounded 192 (ending 192 0) r x)
    (ha : Bounded 192 (ending 192 1) r a)
    (hf : Includes 192 (fC 0) (augmented (trial 3,x)).2) :
    CenterResult 47 x a := by
  have h : CenterInput (trial 3,x) (0,a) :=
    ⟨endC_eval (c:=0) (by decide) hr hx (fun _ => s),
     endC_eval (c:=1) (by decide) hr ha (by simp),hf⟩
  intro i hi q hq ok
  have hp : 0 < i := by omega
  exact center_image h hi hp hq

theorem panel_start {r J : ℝ} {x : Phase} {a b c : StartData} {j : ℕ}
    (hj : j < 5) (hr : timeD.In 128 r) (s : x.1 = 20)
    (hx : Bounded 128 (ending 128 0) r x)
    (ha : Bounded 128 (ending 128 (2+j)) r a.2)
    (hb : Bounded 128 (ending 128 1) r b.2)
    (hc : Bounded 128 (ending 128 (7+j)) r c.2)
    (hf : Includes 128 (fD 0) (augmented (J,x)).2)
    (hda : Includes 128 (fD (2+j)) (fderiv ℝ augmented (J,x) a).2)
    (hdb : Includes 128 (fD 1) (fderiv ℝ augmented (J,x) b).2)
    (htt : Includes 128 accD (fderiv ℝ augmented (J,x) (augmented (J,x))).2) :
    ColumnResult 47 j J x a b c := by
  have h : PanelInput j (J,x) a b c :=
    ⟨endD_eval (c:=0) (by decide) hr hx (fun _ => s),
     endD_eval (c:=2+j) (by omega) hr ha (by omega),
     endD_eval (c:=1) (by decide) hr hb (by simp),
     endD_eval (c:=7+j) (by omega) hr hc (by omega),hf,hda,hdb,htt⟩
  intro i hi q hq ok
  have hp : 0 < i := by omega
  exact panel_image h hi hp hj hq

end HHArrival
