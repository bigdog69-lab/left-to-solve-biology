import HHTrialRate
import HHDyadicTrial

/-! Soundness of the four-coordinate update and its iteration. -/
noncomputable section
namespace HHTrial
open HHFold HHQ
open HHRate (state scaled rows)

theorem nextGate_in {p k hn den : ℕ} {J : ℝ} {u v : Series} {x : Phase}
    {V : ℕ → ℝ} {rs : Fin 6 → Series} (a b : Fin 6)
    (hd : 0 < den)
    (hu : ∀ i ≤ k, (u i).In p (state ((hn:ℝ)/den) J x i).1)
    (hv : ∀ i ≤ k, (v i).In p (V i))
    (hr : ∀ i : Fin 6, RateBox (rs i) (rows i) p k x) :
    let t := (hn:ℝ)/den
    (nextGate p hn den u v (rs a) (rs b) k).In p
      (HHRate.nextGate t V (scaled a t J x) (scaled b t J x) k) := by
  have src := rate_in hu (hr a)
  have loss : (prod p (rate p (rs b) u) v k).In p
      (HHRate.prod (scaled b ((hn:ℝ)/den) J x) V k) :=
    B.conv_in (fun i hi => rate_in (fun j hj => hu j (hj.trans hi))
      (fun j hj => hr b j (hj.trans hi))) hv
  have z := (src.sub loss).scale hn (by positivity : (0:ℤ) < ((k:ℤ)+1)*den)
  push_cast at z
  dsimp only [nextGate,HHRate.nextGate]
  rw [←mul_div_assoc,div_div,mul_comm (den:ℝ)]
  exact z

def Contains (p : ℕ) (u m n h : Series) (k : ℕ) (z : Phase) : Prop :=
  (u k).In p z.1 ∧ (m k).In p (z.2 0) ∧ (n k).In p (z.2 1) ∧ (h k).In p (z.2 2)

def Recurrence (t J : ℝ) (x : Phase) : Prop :=
  ∀ k : ℕ,
    let u := fun i => (state t J x i).1
    let m := fun i => (state t J x i).2 0
    let n := fun i => (state t J x i).2 1
    let h := fun i => (state t J x i).2 2
    u (k+1) = HHRate.nextU t J u m n h k ∧
    m (k+1) = HHRate.nextGate t m (scaled 2 t J x) (scaled 3 t J x) k ∧
    n (k+1) = HHRate.nextGate t n (scaled 0 t J x) (scaled 1 t J x) k ∧
    h (k+1) = HHRate.nextGate t h (scaled 4 t J x) (scaled 5 t J x) k

theorem passes_sound {p N hn den : ℕ} {j : B} {J : ℝ} {u m n h : Series}
    {x : Phase} {rs : Fin 6 → Series}
    (hd : 0 < den) (hj : j.In p J) (init : Contains p u m n h 0 x)
    (hr : ∀ i : Fin 6, ∀ k < N, (rs i k).In p (16^k * HHRate.rate (rows i) k x.1))
    (recurrence : Recurrence ((hn:ℝ)/den) J x)
    (checked : ∀ k < N, passes p hn den j u m n h rs k = true) :
    ∀ k ≤ N, Contains p u m n h k (state ((hn:ℝ)/den) J x k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simpa [state,HHEnclose.coeff] using init
    | succ k =>
      have ok := checked k hk
      rw [passes,decide_eq_true_iff] at ok
      have f : ∀ i ≤ k, Contains p u m n h i (state ((hn:ℝ)/den) J x i) :=
        fun i hi => ih i (by omega) (by omega)
      have uu := fun i hi => (f i hi).1
      have mm := fun i hi => (f i hi).2.1
      have nn := fun i hi => (f i hi).2.2.1
      have hh := fun i hi => (f i hi).2.2.2
      have rr : ∀ i : Fin 6, RateBox (rs i) (rows i) p k x :=
        fun i l hl => hr i l (by omega)
      have eq := recurrence k
      dsimp only at eq
      unfold Contains
      rw [←ok.1,←ok.2.1,←ok.2.2.1,←ok.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
      exact ⟨nextU_in hd hj uu mm nn hh, nextGate_in _ _ hd uu mm rr,
        nextGate_in _ _ hd uu nn rr, nextGate_in _ _ hd uu hh rr⟩

#print axioms passes_sound
end HHTrial
