import HHEncodeULinear
import HHEncloseScaleCheck
import HHEncodeGateDefs
import HHEncodeShift

/-! The complete voltage step, including the current and the leak. -/
namespace HHQ.Pack

def uLane (N hn den : ℕ) (a b u : Pack) (r : B) : Bool :=
  fits r && scaleCheck N hn (10*den) (voltage a b u r) u.stepOut

namespace Vec4

def na (N p : ℕ) (u m h : Vec4) : Vec4 :=
  let m2 := mul N p m m
  let g := mul N p (mul N p m2 m) h
  mul N p g (shift N p (-115) u)

def potassiumV (N p : ℕ) (u n : Vec4) : Vec4 :=
  let n2 := mul N p n n
  mul N p (mul N p n2 n2) (shift N p 12 u)

def source (p : ℕ) (j : D) := D.add (D.times j 10) (D.scalar (rat p 31839 1000))

def verifyU (N p hn den : ℕ) (j : D) (u m n h : Vec4) : Bool :=
  let a := na N p u m h
  let b := potassiumV N p u n
  let r := source p j
  u.ok && a.ok && b.ok &&
    uLane N hn den a.val.1.1 b.val.1.1 u.val.1.1 r.1.1 &&
    uLane N hn den a.val.1.2 b.val.1.2 u.val.1.2 r.1.2 &&
    uLane N hn den a.val.2.1 b.val.2.1 u.val.2.1 r.2.1 &&
    uLane N hn den a.val.2.2 b.val.2.2 u.val.2.2 r.2.2

private theorem add_assoc' (x y z : D) : D.add (D.add x y) z = D.add x (D.add y z) := by
  simp [D.add,B.add,add_assoc]

def rhs4 (a b u r : D) (k : ℕ) : D :=
  ((rhsU a.1.1 b.1.1 u.1.1 r.1.1 k,rhsU a.1.2 b.1.2 u.1.2 r.1.2 k),
   (rhsU a.2.1 b.2.1 u.2.1 r.2.1 k,rhsU a.2.2 b.2.2 u.2.2 r.2.2 k))

private theorem rewriteU (p hn den : ℕ) (j : D) (u m n h : ℕ → D) (k : ℕ) :
    let a := D.conv p (D.conv p (D.conv p (D.conv p m m) m) h) (D.shift (-115) p u)
    let n2 := D.conv p n n
    let b := D.conv p (D.conv p n2 n2) (D.shift 12 p u)
    D.nextU p hn den j u m n h k =
      D.scale (rhs4 (a k) (b k) (u k) (source p j) k) hn (10*(k+1)*den) := by
  unfold D.nextU rhs4 rhsU source
  dsimp only
  split
  · rw [add_assoc']
    rfl
  · rfl

section
variable {N p hn den k : ℕ}

theorem uLane_eq {a b u : Pack} {A B U : ℕ → HHQ.B} {r : HHQ.B}
    (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ 10*den < 2^64)
    (ha : a.Is A N) (hb : b.Is B N) (hu : u.Is U (N+1))
    (ok : uLane N hn den a b u r = true) (hk : k < N) :
    (rhsU (A k) (B k) (U k) r k).scale hn (10*((k:ℤ)+1)*den) = U (k+1) := by
  rw [uLane,Bool.and_eq_true] at ok
  have out := stepOut_is hu
  have hu' : u.Is U N := fun i hi => hu i (by omega)
  obtain ⟨l,e⟩ := voltage_spec ha hb hu' ok.1
  have hd' : 0 < 10*den ∧ 10*den < 2^64 := by omega
  have z := scaleCheck_ok hN hh hd' l out.toLight ok.2 k hk
  rw [e k hk,is_atB out hk,Int.natCast_mul,Nat.cast_ofNat,
    ← mul_assoc,mul_comm _ (10:ℤ)] at z
  exact z

private theorem four_eq {a b u : HHAlg.Four Pack} {A B U : ℕ → D} {r : D}
    (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ 10*den < 2^64)
    (ha : Is4 a A N) (hb : Is4 b B N) (hu : Is4 u U (N+1))
    (q₁ : uLane N hn den a.1.1 b.1.1 u.1.1 r.1.1 = true)
    (q₂ : uLane N hn den a.1.2 b.1.2 u.1.2 r.1.2 = true)
    (q₃ : uLane N hn den a.2.1 b.2.1 u.2.1 r.2.1 = true)
    (q₄ : uLane N hn den a.2.2 b.2.2 u.2.2 r.2.2 = true)
    (hk : k < N) :
    D.scale (rhs4 (A k) (B k) (U k) r k) hn (10*(k+1)*den) = U (k+1) := by
  have e₁ := uLane_eq (r:=r.1.1) (a:=a.1.1) (b:=b.1.1) (u:=u.1.1)
    (A:=fun i => (A i).1.1) (B:=fun i => (B i).1.1) (U:=fun i => (U i).1.1)
    hN hh hd ha.1 hb.1 hu.1 q₁ hk
  have e₂ := uLane_eq (r:=r.1.2) (a:=a.1.2) (b:=b.1.2) (u:=u.1.2)
    (A:=fun i => (A i).1.2) (B:=fun i => (B i).1.2) (U:=fun i => (U i).1.2)
    hN hh hd ha.2.1 hb.2.1 hu.2.1 q₂ hk
  have e₃ := uLane_eq (r:=r.2.1) (a:=a.2.1) (b:=b.2.1) (u:=u.2.1)
    (A:=fun i => (A i).2.1) (B:=fun i => (B i).2.1) (U:=fun i => (U i).2.1)
    hN hh hd ha.2.2.1 hb.2.2.1 hu.2.2.1 q₃ hk
  have e₄ := uLane_eq (r:=r.2.2) (a:=a.2.2) (b:=b.2.2) (u:=u.2.2)
    (A:=fun i => (A i).2.2) (B:=fun i => (B i).2.2) (U:=fun i => (U i).2.2)
    hN hh hd ha.2.2.2 hb.2.2.2 hu.2.2.2 q₄ hk
  simp only [D.scale,rhs4,e₁,e₂,e₃,e₄]

set_option maxHeartbeats 750000 in
theorem verifyU_eq {u m n h : Vec4} {U M V H : ℕ → D} {j : D}
    (hp : p ≤ 192) (hN : N < 64) (hh : 0 < hn ∧ hn < 2^64) (hd : 0 < den ∧ 10*den < 2^64)
    (hu : u.Is U (N+1)) (hm : m.Is M (N+1)) (hv : n.Is V (N+1)) (ht : h.Is H (N+1))
    (ok : verifyU N p hn den j u m n h = true) (hk : k < N) :
    D.nextU p hn den j U M V H k = U (k+1) := by
  have hn' : N ≤ 1024 := by omega
  have ma := restrict hm
  have va := restrict hv
  have ha := mul_is hp hn' (mul_is hp hn' (mul_is hp hn' (mul_is hp hn' ma ma) ma)
    (restrict ht)) (shift_is (p:=p) (restrict hu) (-115))
  have n2 := mul_is hp hn' va va
  have hb := mul_is hp hn' (mul_is hp hn' n2 n2) (shift_is (p:=p) (restrict hu) 12)
  simp only [verifyU,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ou,oa⟩,ob⟩,q₁⟩,q₂⟩,q₃⟩,q₄⟩ := ok
  have z := hu ou
  have a := ha oa
  have b := hb ob
  rw [rewriteU]
  exact four_eq (r:=source p j) hN hh hd a b z q₁ q₂ q₃ q₄ hk

#print axioms verifyU_eq
end
end Vec4
end HHQ.Pack
