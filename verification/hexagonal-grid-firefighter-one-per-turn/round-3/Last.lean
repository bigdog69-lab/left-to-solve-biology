import Std

/-!
Arithmetic and short-run step in the honeycomb first-return argument.
The inputs are local geometric properties of the six maxima in adjusted
coordinates. This file does not formalize the derivation of those inputs.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last

abbrev Height := Int → Int
def bit (ε u : Int) := (u + ε) % 2
def up (J : Height) (u : Int) := J u = J (u - 1) + 1
def idle (J : Height) (u : Int) := J u = J (u - 1)

structure Steps (ε s : Int) (J : Height) : Prop where
  move : ∀ u, 0 < u → u ≤ s → idle J u ∨ up J u
  parity : ∀ u, 0 < u → u ≤ s → up J u → J u % 2 = bit ε u

/-- A witness for C = B + D − p or A = B + F − p. -/
def Site (x b d : Int) : Prop :=
  ∃ u v p : Int, u ≤ b ∧ v ≤ d ∧ u % 2 = p ∧ v % 2 = p ∧ x = u + v - p

/-- Stop E at q and the other five at s. At s, A,C,D advance,
B,F stall, and B is odd. The input includes the doubled projection
with the actual union size w and the cap for that union from the three
intervals, which counts the C,D corner once. -/
def Stopped (a b c d e f eq s r p : Int) : Prop :=
  ∃ w : Int,
    6 + (a - 1 + (1-r)) + (b-1) + (c - 1 + (1-r)) +
      (d - 1 - (1-r)) + (eq+p) + (f-r) ≤ 2*s + 2*w ∧
    2*w ≤ (2+b+f-a-r-(1-r)) + (2+b+d-c-r-(1-r)) +
      (2+c+e-d+r) - 2

theorem stop_bound {a b c d e f eq s q r p : Int}
    (proj : Stopped a b c d e f eq s r p)
    (tight : c = b + d - 1) (runE : e = eq + (s-q)) :
    2*(a+d-s) ≤ (s-q) + 3*r - p := by
  obtain ⟨w, hx, hw⟩ := proj
  omega

private theorem prev_idle {ε s u : Int} {J : Height} (step : Steps ε s J)
    (lo : 2 ≤ u) (hi : u ≤ s) (st : idle J u)
    (par : J u % 2 = bit ε u) : idle J (u-1) := by
  rcases step.move (u-1) (by omega) (by omega) with h | h
  · exact h
  · have hp := step.parity (u-1) (by omega) (by omega) h
    unfold idle at st
    unfold bit at *
    omega

/-- In the tight case a C site on a level of odd D attains the odd
upper bound on B as well. -/
private theorem tight_B {b c d w : Int} (hb : b % 2 = 1) (hd : d % 2 = 1)
    (near : b+d-1 ≤ c) (bound : w ≤ b) (site : Site c w d) : w = b := by
  obtain ⟨u,v,p,h1,h2,h3,h4,h5⟩ := site
  omega

/-- The remaining two odd-parity possibilities with a B rise at s.
In Case II, C is stationary and the defect B+D−C is two.
In Case III, C rises and the defect is one. At s−1 this makes
both summands in the C bound even and forces simultaneous stalls. -/
theorem no_odd_B_rise
    (B C D F : Height) (ε s : Int)
    (time : 2 ≤ s)
    (stepB : Steps ε s B) (stepC : Steps ε s C)
    (stepD : Steps ε s D) (stepF : Steps ε s F)
    (site : Site (C (s-2)) (B (s-2)) (D (s-2)))
    (few : ¬ (idle B (s-1) ∧ idle C (s-1) ∧ idle D (s-1) ∧ idle F (s-1)))
    (stF : idle F s) (parF : F s % 2 = bit ε s)
    (parS : bit ε s = 1)
    (actD : up D s)
    (cases : (idle C s ∧ B s+D s-C s=2) ∨ (up C s ∧ B s+D s-C s=1)) :
    ¬ up B s := by
  intro actB
  have preF := prev_idle stepF time (by omega) stF parF
  have hb := stepB.parity s (by omega) (by omega) actB
  have hd := stepD.parity s (by omega) (by omega) actD
  have mb := stepB.move (s-1) (by omega) (by omega)
  have mc := stepC.move (s-1) (by omega) (by omega)
  have md := stepD.move (s-1) (by omega) (by omega)
  obtain ⟨u,v,p,h₁,h₂,h₃,h₄,h₅⟩ := site
  apply few
  refine ⟨?_, ?_, ?_, preF⟩ <;>
    unfold up idle at * <;>
    rw [show s - 2 = s - 1 - 1 by omega] at h₁ h₂ h₅ <;>
    omega

/-- After the uninterrupted A,D run has been established, the
remaining E restart and no-restart cases are impossible.
The assumptions at q and q+1 encode the local restart and stall rules:
opposite stalls exclude a third stall, and a restart of A cannot have
both neighbors idle when slack is zero. -/
theorem no_last_E
    (A B C D E F : Height) (ε s q : Int)
    (eps : 0 ≤ ε ∧ ε ≤ 1) (time : 2 ≤ s) (rangeQ : 0 ≤ q ∧ q < s)
    (stepA : Steps ε s A) (stepB : Steps ε s B) (stepF : Steps ε s F)
    (width : ∀ u, 0 ≤ u → u ≤ s → u ≤ A u + D u)
    (runA : A s = A q + (s-q)) (runD : D s = D q + (s-q))
    (runE : E s = E q + (s-q))
    (firstA : up A (q+1)) (prevD : 0 < q → up D q)
    (baseA : A 0 = -ε) (baseB : B 0 = -ε) (baseF : F 0 = ε)
    (first : ¬ (idle B 1 ∧ idle F 1))
    (ACap : Site (A 2) (B 2) (F 2))
    (CCap : 0 < q → Site (C (q-1)) (B (q-1)) (D (q-1)))
    (monoB : ∀ u, 0 ≤ u → u ≤ s → B u ≤ B s)
    (riseC : 0 < q → C s ≤ C (q-1) + (s-q+1))
    (stB : idle B s) (stF : idle F s)
    (oddB : B s % 2 = 1)
    (parD : D s % 2 = bit ε s) (parF : F s % 2 = bit ε s)
    (lastE : 0 < q → idle E q)
    (opposite : 0 < q → idle E q → idle B q → up A q ∧ up F q)
    (restart : 0 < q → idle A q → up A (q+1) →
      idle B (q+1) → idle F (q+1) → False)
    (tight : C s = B s + D s - 1)
    (proj : Stopped (A s) (B s) (C s) (D s) (E s) (F s) (E q)
      s (bit ε s) (bit ε q)) : False := by
  have bound := stop_bound proj tight runE
  have lower := width q rangeQ.1 (by omega)
  have hs : bit ε s = 1 := by unfold bit at *; omega
  have small : s-q = 1 ∨ s-q = 2 ∨ s-q = 3 := by unfold bit at *; omega
  have prevB := prev_idle stepB time (by omega) stB (by omega)
  have prevF := prev_idle stepF time (by omega) stF parF
  have gt : 3 ≤ s := by
    by_cases h : 3 ≤ s
    · exact h
    have eq : s - 1 = 1 := by omega
    rw [eq] at prevB prevF
    exact False.elim (first ⟨prevB,prevF⟩)
  by_cases q0 : q = 0
  · have s3 : s = 3 := by omega
    have er : ε = 0 := by unfold bit at hs; omega
    have ha := stepA.move 3 (by omega) (by omega)
    have hb := stepB.move 1 (by omega) (by omega)
    have hf := stepF.move 1 (by omega) (by omega)
    obtain ⟨u,v,p,h1,h2,h3,h4,h5⟩ := ACap
    rw [s3, q0] at runA
    rw [er] at baseA baseB baseF
    rw [s3] at prevB prevF
    change A 3 = A 2 ∨ A 3 = A 2 + 1 at ha
    change B 1 = B 0 ∨ B 1 = B 0 + 1 at hb
    change F 1 = F 0 ∨ F 1 = F 0 + 1 at hf
    change B 2 = B 1 at prevB
    change F 2 = F 1 at prevF
    omega
  have pos : 0 < q := by omega
  have notOne : s-q ≠ 1 := by
    intro e
    have h : s - 1 = q := by omega
    rw [h] at prevB prevF
    have hF := (opposite pos (lastE pos) prevB).2
    unfold idle up at *
    omega
  have act : up A q := by
    rcases small with h | h | h
    · contradiction
    · rcases stepA.move q pos (by omega) with hA | hA
      · have eq : s - 1 = q + 1 := by omega
        rw [eq] at prevB prevF
        exact False.elim (restart pos hA firstA prevB prevF)
      · exact hA
    · have d0 := prevD pos
      have oddD : D (q-1) % 2 = 1 := by
        unfold up at d0
        omega
      have cb := tight_B oddB oddD (by
        have := riseC pos
        unfold up at d0
        omega) (monoB (q-1) (by omega) (by omega)) (CCap pos)
      have bq : idle B q := by
        have mm := monoB q (by omega) (by omega)
        have mv := stepB.move q pos (by omega)
        unfold idle up at *
        omega
      exact (opposite pos (lastE pos) bq).1
  have hD := prevD pos
  have extra := width (q-1) (by omega) (by omega)
  unfold up at act hD
  unfold bit at *
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last.no_last_E
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last.no_odd_B_rise
