import HHEncloseBox
import HHMeshData

/-! Generic packing of one component of the state jet, in the order u, m, n, h.
All pairs of integer endpoints are biased by half the field radix. -/
noncomputable section
open HHMesh
namespace HHBundle

structure Raw where
  ticks : ℕ
  wide : ℕ
  packet : ℕ
  out : ℕ

def degree (P : ℕ) : ℕ := if P=192 then 35 else 24
def columns (P : ℕ) : ℕ := if P=192 then 2 else 12
def denominator (P : ℕ) : ℕ := if P=192 then 2^15 else 2^14

def Raw.time (a : Raw) (P : ℕ) : ℝ := a.ticks / (if P=192 then (2:ℝ)^15 else 2^14)

private def signedField (P x : ℕ) : ℤ := ((x % 2^(P+16) : ℕ) : ℤ) - 2^(P+15)
private def band (P x : ℕ) : Band :=
  ⟨signedField P x,signedField P (x >>> (P+16))⟩

def unpack (P x : ℕ) : Box :=
  ⟨0,band P x,band P (x >>> (2*(P+16))),band P (x >>> (4*(P+16))),band P (x >>> (6*(P+16)))⟩

def Raw.start (a : Raw) (P : ℕ) : Box := unpack P a.packet
def Raw.finish (a : Raw) (P : ℕ) : Box := unpack P a.out
def Raw.tube (a : Raw) (P : ℕ) : Box := unpack P a.wide

private def rows (P n : ℕ) : ℕ → List Box
  | 0 => []
  | k+1 => unpack P n :: rows P (n >>> (8*(P+16))) k

def Raw.coeffs (a : Raw) (P : ℕ) : List Box := rows P a.packet (degree P+2)
def Raw.arith (a : Raw) (P : ℕ) : Bool :=
  (a.tube P).checkP (degree P) (a.finish P) (a.coeffs P)

def schedule (P k : ℕ) : List ℕ :=
  let ts := ((prefixBoxes k).map Box.len) ++ (if k=47 then [endBox.len] else [])
  if P=192 then ts.flatMap (fun t => [t,t]) else ts

def code (P : ℕ) (a : Raw) := a.packet % 2^(8*(P+16))

def linked (P : ℕ) (z : ℕ) : List Raw → Bool
  | [] => true
  | a::xs => (z == code P a) && linked P a.out xs

def checkList (P k : ℕ) (xs : List Raw) : Bool :=
  (xs.map Raw.ticks == schedule P k) &&
  xs.all (fun a => decide (0 < a.ticks) && a.arith P) &&
  match xs with
  | [] => false
  | a::rest => linked P a.out rest

end HHBundle

namespace HHBundle
private theorem rows_length (P n m : ℕ) : (rows P n m).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [rows,ih]

theorem Raw.coeffs_length (a : Raw) (P : ℕ) : (a.coeffs P).length = degree P + 2 :=
  rows_length _ _ _

end HHBundle
