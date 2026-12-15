import HHJetFlow
import HHDelivery

/-!
# The two autonomous integration problems for the fold

The centre calculation has eight scalar unknowns on each flight. Each
column calculation has sixteen, even for the direction varying the current.
The time derivatives and implicit event corrections have already been
eliminated. Bounds for these ordinary initial value problems propagate all
the way to the first-return fold.
-/
noncomputable section
open Set Metric HHShooting HHRaw HHVar
namespace HHActual
open HHBound (V radius)

def outputPair (k : ℕ) (x : Pair) := CenterResult k x.1 x.2

def outputQuad (k j : ℕ) (J : ℝ) (x : Quad) :=
  ColumnResult k j J x.1.1 ((drive k j).1,x.1.2) (0,x.2.1) (0,x.2.2)

def inputPair (k : ℕ) : Pair := (state trial k,variation trial k)

def inputQuad (z : V) (k j : ℕ) : Quad :=
  ((state z k,(drive k j).2),(variation z k,0))

def PairFlights : Prop :=
  ∀ k < 48, ∀ T : ℝ, 0 < T → ∀ f : ℝ → Pair,
    f 0 = inputPair k →
    (∀ t ∈ Icc 0 T, HasDerivAt f (centerField (trial 3) (f t)) t) →
    Stop k T (f T).1 → outputPair k (f T)

def QuadFlights : Prop :=
  ∀ z ∈ closedBall trial radius, ∀ k < 48, ∀ j < 5, ¬(k = 0 ∧ j = 0) →
    ∀ T : ℝ, 0 < T → ∀ f : ℝ → Quad, f 0 = inputQuad z k j →
    (∀ t ∈ Icc 0 T, HasDerivAt f (mixedField (z 3) (drive k j).1 (f t)) t) →
    Stop k T (f T).1.1 → outputQuad k j (z 3) (f T)

theorem pair_to_center (h : PairFlights) : CenterAtTime := by
  intro k hk T γ d a b
  obtain ⟨f,init,arr,x,run⟩ := center_trace (p:=(trial 3,state trial k)) d a (variation trial k)
  have l := h k hk T d.pos f init run (by rw [x];exact b)
  rw [arr] at l
  exact l

theorem quad_to_columns (h : QuadFlights) : ColumnsAtTime := by
  intro z hz k hk j hj ok T γ d a b p u v
  obtain ⟨f,init,arr,x,run⟩ := mixed_trace (p:=p) d a u (variation z k)
  have l := h z hz k hk j hj ok T d.pos f init run (by rw [x];exact b)
  rw [arr] at l
  have ⟨e₁,e₂,e₃⟩ := HHVar.current (p:=p) d a u v
  have l₁ : (u.1,(D1 p T (u,0)).2) = D1 p T (u,0) := Prod.ext e₁.symm rfl
  have l₂ : ((0:ℝ),(D1 p T (v,0)).2) = D1 p T (v,0) := Prod.ext e₂.symm rfl
  have l₃ : ((0:ℝ),(D2 p T (u,0) (v,0)).2) = D2 p T (u,0) (v,0) := Prod.ext e₃.symm rfl
  rw [← l₁,← l₂,← l₃]
  exact l

theorem fold_of_integrations (s : StateBounds) (h : PairFlights) (g : QuadFlights) :
    HHFold.Target :=
  fold_of_times s (pair_to_center h) (quad_to_columns g)

#print axioms HHActual.fold_of_integrations
end HHActual
