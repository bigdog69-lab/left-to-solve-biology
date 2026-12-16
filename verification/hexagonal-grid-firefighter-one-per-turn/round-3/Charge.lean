import Parity

/-!
From the three geometric estimates to the first-return parity cases.
Heights are adjusted and can be negative. The input estimates are separate.
The layer estimate is required only at a horizon with enough C stalls.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/-- Number of odd-parity turns among the n turns strictly after a turn
with parity χ. The term added at a successor is the new parity bit. -/
def splitsAfter (χ : Int) : Nat → Int
  | 0 => 0
  | n + 1 => splitsAfter χ n + (χ + n + 1) % 2

theorem splitsAfter_eq (χ : Int) (n : Nat) :
    2 * splitsAfter χ n = (n : Int) + (χ + n) % 2 - χ % 2 := by
  induction n with
  | zero => simp [splitsAfter]
  | succ n ih => rw [splitsAfter]; omega

/-- Clock times, adjusted turn parity offset, inner heights, outer heights
at s, accumulated slack R, and the retained C width V at i. -/
structure ReturnData where
  s : Int
  k : Int
  i : Int
  t : Int
  v : Int
  ε : Int
  A : Int → Int
  B : Int → Int
  C : Int → Int
  d : Int
  e : Int
  f : Int
  R : Int → Int
  V : Int

namespace ReturnData
variable (x : ReturnData)

def p (q : Int) := (q + x.ε) % 2
def a := x.A x.s
def b := x.B x.s
def c := x.C x.s
def η := x.a + x.b + x.c + x.d + x.e + x.f - 4*x.s
def ρ := x.b + x.d - x.c
def M := x.a + x.b + x.d + x.e - 2*x.s
def Bstar := x.B (x.s + x.v)
def α := x.A x.i % 2
def β := x.Bstar % 2
def χ := x.p (x.k + 1)
def N := splitsAfter x.χ (x.i - x.k - 2).toNat
def nC (q : Int) := q - x.s - (x.C q - x.c)
def Enough (q : Int) := 2*x.N + 1 ≤ x.nC q - x.nC x.k
def Idle (q : Int) :=
  x.A q = x.A (q-1) ∧ x.B q = x.B (q-1) ∧ x.C q = x.C (q-1)
def Horizon (q : Int) := (q = x.t ∨ q = x.t-1) ∧ x.i < q ∧ x.Idle q
def K (q : Int) :=
  x.A q % 2 - x.B q % 2 + x.C q % 2 +
    mismatch (x.A q % 2) (x.p q) + mismatch (x.C q % 2) (x.p q)
def g (q : Int) := x.K q + x.B q % 2

/-- Only the stated consequences of chronology and the local height rules
are needed. The last field gives the two coordinates of a site attaining c. -/
structure Run : Prop where
  gap : 2 ≤ x.i - x.k
  late : x.i + 2 ≤ x.t
  delay : 1 ≤ x.v
  riseA : x.i - x.s - 1 ≤ x.A x.t - x.a
  riseB : x.Bstar = x.b + x.v - 1
  monoB : x.Bstar ≤ x.B x.t
  monoC : x.c ≤ x.C x.k
  slack : 0 ≤ x.R (x.s+1) ∧ x.R (x.s+1) ≤ x.R x.k
  positive : 1 ≤ x.η
  back : x.A x.t + x.B x.t + x.C x.t + x.d + x.e + x.f + 3*(x.t-x.s) = 4*x.t
  parity : x.a % 2 = x.p x.s ∧ x.d % 2 = x.p x.s ∧
    x.e % 2 = x.p x.s ∧ x.f % 2 = x.p x.s
  stalls : x.Idle x.t
  fresh : ∀ J ∈ [x.A, x.B, x.C], J (x.t-1) ≠ J (x.t-1-1) →
    J (x.t-1) % 2 = x.p (x.t-1)
  site : ∃ u w : Int, u ≤ x.b ∧ w ≤ x.d ∧ u % 2 = x.c % 2 ∧
    w % 2 = x.c % 2 ∧ x.c = u + w - x.c % 2

/-- The independent stops, terminal projection, and retained layer bound.
The floors use Euclidean integer division for signed adjusted heights. -/
structure Estimates : Prop where
  width : x.M + (x.Bstar - x.b) + 2*x.α - x.β - x.p x.s ≤ 2*x.V
  terminal : ∀ q, x.Horizon q →
    x.B q + x.d + x.f + 2*x.R q + x.K q ≤ 2*x.s
  layer : ∀ q, x.Horizon q → x.Enough q →
    x.V ≤ x.R q - x.R x.k + x.B q / 2 - x.Bstar / 2 + x.χ

variable {x}

theorem lag (h : x.Run) :
    x.nC x.t = x.η + (x.A x.t - x.a) + (x.B x.t - x.b) ∧
    2*x.N + x.χ + (x.B x.t - x.b) + 1 ≤ x.nC x.t - x.nC x.k := by
  have hs := splitsAfter_eq x.χ (x.i - x.k - 2).toNat
  have hc : 0 ≤ x.χ ∧ x.χ ≤ 1 := by unfold χ p; omega
  have hi := h.gap
  have ha := h.riseA
  have hb := h.back
  have hm := h.monoC
  have hp := h.positive
  unfold N nC η a b c at *
  omega

private theorem site_cost (h : x.Run) :
    x.c % 2 + mismatch (x.b % 2) (x.c % 2) + mismatch (x.p x.s) (x.c % 2) ≤ x.ρ := by
  obtain ⟨u,w,hu,hw,pu,pw,eq⟩ := h.site
  have pd := h.parity.2.1
  unfold ρ mismatch
  split <;> split <;> omega

private theorem bit_cost (a c p : Int) :
    2 ≤ a%2 + c%2 + mismatch (a%2) (p%2) + mismatch (c%2) (p%2) ∨
    a%2 = 0 ∧ c%2 = 0 ∧ p%2 = 0 := by
  unfold mismatch
  split <;> split <;> omega

private theorem previous_idle (h : x.Run) (cost : x.g x.t < 2) :
    x.Idle (x.t-1) ∧ x.B x.t % 2 = 0 ∧ 2 ≤ x.g (x.t-1) := by
  have bits : x.A x.t % 2 = 0 ∧ x.C x.t % 2 = 0 ∧ x.p x.t = 0 := by
    rcases bit_cost (x.A x.t) (x.C x.t) (x.t+x.ε) with high | low
    · unfold g K p at cost; omega
    · exact low
  obtain ⟨ha,hc,hp⟩ := bits
  have hb : x.B x.t % 2 = 0 := by
    have endSum := h.back
    have par := h.parity
    unfold p at *
    omega
  obtain ⟨sa,sb,sc⟩ := h.stalls
  have prev : x.p (x.t-1) = 1 := by unfold p at *; omega
  have idle : x.Idle (x.t-1) := by
    unfold Idle
    have fa := h.fresh x.A (by simp)
    have fb := h.fresh x.B (by simp)
    have fc := h.fresh x.C (by simp)
    exact ⟨by apply Classical.byContradiction; intro hh; have := fa hh; omega,
           by apply Classical.byContradiction; intro hh; have := fb hh; omega,
           by apply Classical.byContradiction; intro hh; have := fc hh; omega⟩
  refine ⟨idle,hb,?_⟩
  unfold g K
  rw [← sa, ← sb, ← sc, ha, hb, hc, prev]
  simp [mismatch]

variable (x)

def stripGap (q : Int) :=
  2*(x.R q - x.R x.k + x.B q / 2 - x.Bstar / 2 + x.χ - x.V)
def widthGap := 2*x.V - (x.M + (x.Bstar-x.b) + 2*x.α - x.β - x.p x.s)
def terminalGap (q : Int) := 2*x.s - (x.B q + x.d + x.f + 2*x.R q + x.K q)
def cost (q : Int) := charge x.η x.ρ (x.g q) x.v x.α x.β (x.p x.s) x.χ

variable {x}

theorem cancellation (h : x.Run) (q : Int) :
    x.cost q + 2*x.R x.k + x.stripGap q + x.widthGap + x.terminalGap q = 0 := by
  have hb := h.riseB
  unfold cost charge stripGap widthGap terminalGap η ρ M g β
  omega

private theorem gaps (E : x.Estimates) {q : Int} (hq : x.Horizon q) (en : x.Enough q) :
    0 ≤ x.stripGap q ∧ 0 ≤ x.widthGap ∧ 0 ≤ x.terminalGap q := by
  have ls := E.layer q hq en
  have wd := E.width
  have tm := E.terminal q hq
  unfold stripGap widthGap terminalGap
  omega

private theorem parities (h : x.Run) :
    x.η % 2 = (x.b % 2 + x.c % 2) % 2 ∧
    x.ρ % 2 = (x.b % 2 + x.p x.s - x.c % 2) % 2 := by
  have hp := h.parity
  unfold η ρ
  omega

private theorem minimum (h : x.Run) : x.p x.s + 2 ≤ x.η + x.ρ := by
  obtain ⟨he,hr⟩ := parities h
  have z := charge_nonneg (g := 2) (v := 1) (α := 0) (β := 1) (e := 1)
    h.positive (b := x.b % 2) (c := x.c % 2) (r := x.p x.s)
    (by omega) (by omega) (by unfold p; omega)
    he hr (site_cost h) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold charge at z
  omega

/-- Use t if its corner charge suffices. Otherwise the three stalls
persist at t-1. Since B ended even, a zero restart allowance forces at
least one B rise, providing the missing turn of lag. -/
theorem choose_horizon (h : x.Run) (E : x.Estimates) :
    ∃ q, x.Horizon q ∧ x.Enough q ∧ 2 ≤ x.g q := by
  have hl := (lag h).2
  have hv := h.delay
  have hb := h.riseB
  have hm := h.monoB
  have hc : 0 ≤ x.χ := by unfold χ p; omega
  have ht := h.late
  have term : x.Horizon x.t := ⟨Or.inl rfl, by omega, h.stalls⟩
  have en : x.Enough x.t := by unfold Enough; omega
  by_cases good : 2 ≤ x.g x.t
  · exact ⟨x.t,term,en,good⟩
  obtain ⟨prev,even,cost⟩ := previous_idle h (by omega)
  refine ⟨x.t-1, ⟨Or.inr rfl, by omega, prev⟩, ?_, cost⟩
  have extra : 1 ≤ x.χ + (x.B x.t - x.b) := by
    have nz := gaps E term en
    have z := cancellation h x.t
    have nr := h.slack
    have mn := minimum h
    have nn : 0 ≤ x.g x.t := by
      unfold g K mismatch
      split <;> split <;> omega
    unfold ReturnData.cost charge α β at z
    omega
  have st := h.stalls.2.2
  unfold Enough nC
  unfold nC at hl
  omega

/-- The estimates become equalities at the chosen horizon. In particular
any stricter occupied-width estimate, such as one from a missing common
D,E endpoint, is impossible. -/
theorem classify (h : x.Run) (E : x.Estimates) :
    x.R (x.s+1) = 0 ∧ x.R x.k = 0 ∧
    x.v = 1 ∧ x.α = 0 ∧ x.β = 1 ∧ x.χ = 1 ∧ x.p x.k = 0 ∧
    x.widthGap = 0 ∧ ThreeCases x.η x.ρ (x.b%2) (x.c%2) (x.p x.s) ∧
    ∃ q, x.Horizon q ∧ x.Enough q ∧ x.g q = 2 ∧
      x.stripGap q = 0 ∧ x.terminalGap q = 0 := by
  obtain ⟨q,hq,en,hg⟩ := choose_horizon h E
  obtain ⟨ls,wd,tm⟩ := gaps E hq en
  obtain ⟨he,hr⟩ := parities h
  have nr := h.slack
  have hb := h.riseB
  have z := parity_classification (b := x.b%2) (c := x.c%2) (r := x.p x.s)
    (v := x.v) (α := x.α) (β := x.β) (e := x.χ) (pk := x.p x.k)
    h.positive (by omega) (by omega) (by unfold p; omega)
    he hr (site_cost h) hg h.delay (by unfold α; omega)
    (by unfold β; omega) (by unfold χ p; omega) (by unfold χ p; omega)
    (Rk := x.R x.k) (by omega) ls wd tm (Int.le_of_eq (cancellation h q))
  obtain ⟨_,rk,sl,wi,te,gg,vv,aa,bb,cc,pk,_,cases⟩ := z
  exact ⟨by omega,rk,vv,aa,bb,cc,pk,wi,cases,q,hq,en,gg,sl,te⟩

/-- An absent common endpoint removes at least one site from the union.
This doubled loss is incompatible with the exact width just proved. -/
theorem endpoint_burns (h : x.Run) (E : x.Estimates) {burns : Prop}
    (loss : ¬burns →
      x.M + (x.Bstar - x.b) + 2*x.α - x.β - x.p x.s + 2 ≤ 2*x.V) :
    burns := by
  obtain ⟨_,_,_,_,_,_,_,tight,_⟩ := classify h E
  apply Classical.byContradiction
  intro absent
  have strict := loss absent
  unfold widthGap at tight
  omega

end ReturnData
#print axioms ReturnData.endpoint_burns
#print axioms ReturnData.lag
#print axioms ReturnData.choose_horizon
#print axioms ReturnData.classify

end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn
