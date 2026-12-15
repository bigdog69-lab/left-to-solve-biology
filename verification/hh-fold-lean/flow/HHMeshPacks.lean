import HHEncloseBox
import HHMeshData

/-! Compact numerical witnesses. Each coefficient row stores eight 136-bit
fields, encoded by adding 2¹³⁵ to the integers measured in units of 2⁻¹²⁸.
Decoding provides proposed bounds only. Every bound used in the conclusions
must pass the kernel arithmetic tests and the coefficient hypotheses. -/
noncomputable section
namespace HHMesh

private def signedField (a : ℕ) : ℤ := ((a % 2^136 : ℕ) : ℤ) - 2^135

private def bandField (a : ℕ) : Band :=
  ⟨signedField a,signedField (a >>> 136)⟩

def rowField (a : ℕ) : Box :=
  ⟨0,bandField a,bandField (a >>> 272),bandField (a >>> 544),bandField (a >>> 816)⟩

private def rows (a : ℕ) : ℕ → List Box
  | 0 => []
  | n+1 => rowField a :: rows (a >>> 1088) n

def table (a : ℕ) := rows a 26

def entry (ns : List ℕ) (out : Box) : Box :=
  match ns with
  | [] => out
  | n::_ => rowField n

def valid : List Box → List ℕ → Box → Bool
  | [],[],_ => true
  | w::ws,n::ns,out => decide (0 < w.len) && w.check (entry ns out) (table n) && valid ws ns out
  | _,_,_ => false

end HHMesh
