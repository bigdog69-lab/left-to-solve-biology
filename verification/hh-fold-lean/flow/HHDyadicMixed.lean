import HHDyadicAlg
import HHDyadicTrial
import HHEncloseMixed

/-! The interval voltage and gate updates for the four variational columns.
Integer multiples do not introduce additional rounding. -/
namespace HHQ
open HHAlg

namespace D

def times (b : D) (n : ℤ) : D :=
  ((HHTrial.times b.1.1 n,HHTrial.times b.1.2 n),
   (HHTrial.times b.2.1 n,HHTrial.times b.2.2 n))

def shift (n : ℤ) (p : ℕ) (u : ℕ → D) (k : ℕ) : D :=
  if k = 0 then add (u 0) (scalar ⟨n*2^p,0⟩) else u k

def nextU (p hn den : ℕ) (j : D) (u m n h : ℕ → D) (k : ℕ) : D :=
  let m2 := conv p m m
  let g := conv p (conv p m2 m) h
  let n2 := conv p n n
  let a := conv p g (shift (-115) p u) k
  let b := conv p (conv p n2 n2) (shift 12 p u) k
  let c := add (add (times a (-1200)) (times b (-360))) (times (u k) (-3))
  let d := if k = 0 then add (add c (times j 10)) (scalar (rat p 31839 1000)) else c
  scale d hn (10*(k+1)*den)

def nextGate (p hn den : ℕ) (v a b : ℕ → D) (k : ℕ) : D :=
  scale (sub (a k) (conv p b v k)) hn ((k+1)*den)

end D

namespace Covers
variable {p hn den k : ℕ} {j : D} {J : W} {u m n h v a b : ℕ → D}
  {U M N H V A C : ℕ → W}

theorem times (hj : Covers j p J) (n : ℤ) : Covers (D.times j n) p ((n:ℝ) • J) := by
  have h {b : B} {x : ℝ} (e : b.In p x) : (HHTrial.times b n).In p (n*x) := by
    rw [mul_comm]
    exact HHTrial.times_in e n
  exact ⟨h hj.1,h hj.2.1,h hj.2.2.1,h hj.2.2.2⟩

theorem shift (hu : ∀ i ≤ k, Covers (u i) p (U i)) (z : ℤ) :
    ∀ i ≤ k, Covers (D.shift z p u i) p (HHAlg.shift z U i) := by
  intro i hi
  unfold D.shift HHAlg.shift
  split
  · exact (hu 0 (Nat.zero_le _)).add (scalar (by simp [B.In,B.Near]))
  · exact hu i hi

theorem conv_all (hu : ∀ i ≤ k, Covers (u i) p (U i)) (hv : ∀ i ≤ k, Covers (v i) p (V i)) :
    ∀ i ≤ k, Covers (D.conv p u v i) p (HHAlg.conv U V i) :=
  fun _ hi => conv (fun j hj => hu j (hj.trans hi)) (fun j hj => hv j (hj.trans hi))

theorem nextU (hd : 0 < den) (hj : Covers j p J) (hu : ∀ i ≤ k, Covers (u i) p (U i))
    (hm : ∀ i ≤ k, Covers (m i) p (M i)) (hnn : ∀ i ≤ k, Covers (n i) p (N i))
    (hh : ∀ i ≤ k, Covers (h i) p (H i)) :
    Covers (D.nextU p hn den j u m n h k) p
      (HHAlg.nextU ((hn:ℝ)/den) J U M N H k) := by
  have g := conv_all (conv_all (conv_all hm hm) hm) hh
  have n2 := conv_all hnn hnn
  have ha := conv g (shift hu (-115))
  have hb := conv (conv_all n2 n2) (shift hu 12)
  have hc := ((ha.times (-1200)).add (hb.times (-360))).add ((hu k le_rfl).times (-3))
  have he := (hc.add (hj.times 10)).add (scalar (rat_in p 31839 (by decide : (0:ℤ)<1000)))
  push_cast at hc he
  have scale' {e : D} {w : W} (h : Covers e p w) :
      Covers (D.scale e hn (10*(k+1)*den)) p ((((hn:ℝ)/den)/(10*((k:ℝ)+1))) • w) := by
    have s := h.scale hn (by positivity : (0:ℤ) < 10*((k:ℤ)+1)*den)
    push_cast at s
    rw [div_div,mul_comm (den:ℝ)]
    exact s
  unfold D.nextU HHAlg.nextU
  dsimp only
  split
  · exact scale' he
  · exact scale' hc

theorem nextGate (hd : 0 < den) (hv : ∀ i ≤ k, Covers (v i) p (V i))
    (ha : ∀ i ≤ k, Covers (a i) p (A i)) (hb : ∀ i ≤ k, Covers (b i) p (C i)) :
    Covers (D.nextGate p hn den v a b k) p
      (HHAlg.nextGate ((hn:ℝ)/den) V A C k) := by
  have s := ((ha k le_rfl).sub (conv hb hv)).scale hn (by positivity : (0:ℤ) < ((k:ℤ)+1)*den)
  push_cast at s
  rw [HHAlg.nextGate,div_div,mul_comm (den:ℝ)]
  exact s

#print axioms nextU
#print axioms nextGate
end Covers
end HHQ
