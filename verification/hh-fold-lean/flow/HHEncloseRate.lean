import HHEncloseRateBase
import HHEncodeOps

/-! All powers of the voltage increment are shared across rate tables.
The sum is computed on packed natural numbers at double precision. -/
namespace HHQ.Pack.Vec

def voltage (n p : ℕ) (u : ℕ → B) : ℕ → Vec
  | 0 => input n (HHTrial.delta u)
  | i+1 => mul n p (input n (HHTrial.delta u)) (voltage n p u i)

theorem voltage_is {n p : ℕ} (hp : p ≤ 192) (hn : n ≤ 1024) (u : ℕ → B) (i : ℕ) :
    (voltage n p u i).Is (HHTrial.powers p u i) n := by
  induction i with
  | zero => exact input_is n _
  | succ i ih =>
    rw [voltage,powers_shift]
    exact mul_is hp hn (input_is _ _) ih

def rate (n p : ℕ) (r u : ℕ → B) : Vec :=
  let q := voltage n p u
  let m := n-1
  let a := fun j => r (j+1)
  let v := vdot n p a (fun i => (q i).val) m
  ⟨(weight (r 0)).plus v, fits (r 0) && check a m &&
    (List.range m).all (fun i => (q i).ok) && small n v⟩

theorem rate_is {n p : ℕ} (hp : p ≤ 192) (hn : n < 1024) (r u : ℕ → B) :
    (rate n p r u).Is (HHTrial.rate p r u) n := by
  intro h
  simp only [rate,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have e := is_vdot (n:=n) (p:=p) (m:=n-1) (q:=fun i => (voltage n p u i).val)
    (r:=fun j => r (j+1)) (z:=HHTrial.powers p u) hp (by omega) h.1.1.2
    (fun i hi => voltage_is hp hn.le u i (h.1.2 i hi)) h.2
  have s := is_prepend (f:=allDots (n-1) p r u) h.1.1.1 e (allDots_zero _ _ _ _)
  intro k hk
  have t := s k hk
  dsimp only at t
  rw [allDots_eq p r u (show k ≤ n-1 by omega)] at t
  exact t

#print axioms rate_is
end HHQ.Pack.Vec
