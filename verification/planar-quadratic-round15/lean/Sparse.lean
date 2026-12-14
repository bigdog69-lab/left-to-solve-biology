import Network
import FourCycles.Disk
import Mathlib.Tactic.LinearCombination

namespace Chemical
open QuadraticODE Set
noncomputable section

theorem insideX {Γ : Set Point} {a : Point}
    (hΓ : ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2) (ha : FourCycles.Surrounds Γ a) :
    0 < a.1 := by
  by_contra hn
  let S : Set Point := ({a.1} : Set ℝ) ×ˢ (univ : Set ℝ)
  have hs : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_univ
  have ht : S ⊆ Γᶜ := by
    intro z hz h
    have he : z.1 = a.1 := hz.1
    exact hn (he ▸ (hΓ z h).1)
  have hm : a ∈ S := ⟨rfl, mem_univ _⟩
  have hb : Bornology.IsBounded S := ha.2.subset (hs.subset_connectedComponentIn hm ht)
  exact not_bddAbove_univ (hb.snd_of_prod (singleton_nonempty _)).bddAbove

theorem oneMark (global : Claim) (F : FourCycles.Field) (a : Point)
    (ha : ∀ z : Point, 0 < z.1 → F.eval z = 0 → z = a) :
    (positiveCycles F.eval).encard ≤ 3 := by
  have hq : quadratic F.eval := (FourCycles.Field.representable_iff _).mp ⟨F, rfl⟩
  have hh : positiveCycles F.eval ⊆ nest F.eval a := by
    rintro Γ ⟨hc,hp⟩
    obtain ⟨z, hz, hi, _⟩ := FourCycles.periodic_orbit_mark (F := F) (Γ := Γ) hc.1
    have he := ha z (insideX hp hi) hz.1
    subst a
    exact ⟨hc, hz.1, hi⟩
  exact (Set.encard_mono hh).trans ((global.1 _ hq).1 a)

def five (A D u h : ℝ) : FourCycles.Field :=
  ⟨⟨u,-1,0,D,0,A⟩, ⟨0,1,-(A+h),0,0,A⟩⟩

def coeff3 (A u h : ℝ) := u*(1-u*(A+h))
def coeff2 (A D u h : ℝ) := D*(1-2*u*(A+h))+h*coeff3 A u h
def coeff1 (A D u h : ℝ) := 2*A-(2*A*u+D^2)*(A+h)+h*coeff2 A D u h
def coeff0 (A D u h : ℝ) := h*coeff1 A D u h-2*A*D*(A+h)

theorem fiveUpper (global : Claim) (A D u h : ℝ)
    (he : A+D*h+u*h^2=h)
    (h3 : 0 < coeff3 A u h)
    (h2 : 0 < coeff2 A D u h)
    (h1 : 0 < coeff1 A D u h)
    (h0 : 0 < coeff0 A D u h) :
    (positiveCycles (five A D u h).eval).encard ≤ 3 := by
  apply oneMark global (five A D u h) (h,1)
  rintro ⟨x,y⟩ (hx : 0 < x) hxy
  have eq1 : A+D*x+u*x^2=x*y := by
    have h := congrArg Prod.fst hxy
    simp [five, FourCycles.Field.eval, FourCycles.Poly.eval] at h
    linear_combination h
  have eq2 : A+x*y-(A+h)*y^2=0 := by
    have h' := congrArg Prod.snd hxy
    simp [five, FourCycles.Field.eval, FourCycles.Poly.eval] at h'
    linear_combination h'
  let B (z : ℝ) := A+D*z+u*z^2
  let G (z : ℝ) := A*z^2+z^2*B z-(A+h)*(B z)^2
  have hx0 : G x = 0 := by
    dsimp [G,B]
    rw [eq1]
    linear_combination x^2 * eq2
  have hh0 : G h = 0 := by
    dsimp [G,B]
    rw [he]
    ring
  let T := coeff3 A u h*x^3+coeff2 A D u h*x^2+coeff1 A D u h*x+coeff0 A D u h
  have hp : 0 < T := by unfold T; positivity
  have hfac : G x - G h = (x-h)*T := by
    dsimp [G,B,T,coeff0,coeff1,coeff2,coeff3]
    ring
  rw [hx0,hh0,sub_self] at hfac
  have hxh := sub_eq_zero.mp ((mul_eq_zero.mp hfac.symm).resolve_right hp.ne')
  subst h
  have hy : y = 1 := mul_left_cancel₀ hx.ne' (eq1.symm.trans (he.trans (mul_one x).symm))
  rw [hy]

end
end Chemical
