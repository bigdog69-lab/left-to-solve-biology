import OrderedBase
import FourCycles.Projection

/-!
# Strict decrease somewhere on a periodic orbit

At a minimum of the second coordinate the first velocity is nonzero.
Periodicity forces any nonincreasing quantity to have zero derivative there.
-/

namespace Chemical.Nests
open FourCycles Filter

theorem no_drop {F : FourCycles.Field} (L : Loop F) (V : Plane → ℝ)
    (h : ∀ t : ℝ, ∃ d : ℝ, HasDerivAt (fun s => V (L.z s)) d t ∧ d ≤ 0 ∧
      (F.X.eval (L.z t) ≠ 0 → d < 0)) : False := by
  choose d hd hle hlt using h
  let E := fun t => V (L.z t)
  have hm : Antitone E := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact hle t
  obtain ⟨t,ht⟩ := Frame.Loop_min L Prod.snd continuous_snd
  have hy : IsLocalMin (fun s => (L.z s).2) t := Eventually.of_forall ht
  have hv : (F.eval (L.z t)).2 = 0 := hy.hasDerivAt_eq_zero (L.ode t).snd
  have hx : F.X.eval (L.z t) ≠ 0 := fun hz => L.regular t (Prod.ext hz hv)
  have hmin : IsLocalMin E t := by
    refine Eventually.of_forall fun s => ?_
    obtain ⟨u,hu,he⟩ := L.per.exists_mem_Ioc L.pos s t
    change V (L.z t) ≤ V (L.z s)
    rw [he,← L.per t]
    exact hm hu.2
  exact (hlt t hx).ne (hmin.hasDerivAt_eq_zero (hd t))

#print axioms Chemical.Nests.no_drop
end Chemical.Nests
