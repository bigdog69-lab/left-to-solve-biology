import HHFoldJetChain
import HHFoldJetData

/-!
# Local arc enclosures imply the critical section jet

Columns 0–2 propagate the initial gate basis, column 3 differentiates
in current, and column 4 transports the diagonal second derivative.
The voltage column of the very first state Jacobian is unused. The last
arc projects onto 20 mV, so the last voltage derivatives vanish. Here
we use direct interval propagation and deliberately wider final boxes.
-/
noncomputable section
namespace HHJet
open HHShooting
open HHBound (V)
open Metric
open HHSpectrum (Box)

def row (i : Nat) : Phase →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ HHSpectrum.Vec
  else (HHFold.π ⟨(i-1)%3, by omega⟩).comp
    (ContinuousLinearMap.snd ℝ ℝ HHSpectrum.Vec)

def axis (k j : Nat) : Phase :=
  if j = 0 then (if k = 0 then 0 else (1,0))
  else (0,HHFold.unit ⟨(j-1)%3,by omega⟩)

def D (A : Arcs) (z : V) (k : Nat) : Phase →L[ℝ] Phase :=
  (d1 A z k).comp (ContinuousLinearMap.inr ℝ ℝ Phase)

def force (A : Arcs) (z : V) (k j : Nat) : Phase :=
  if j < 3 then 0 else if j = 3 then d1 A z k (1,0) else d2 A z k

def X (A : Arcs) (z : V) (k j : Nat) : Phase :=
  if hj : j < 3 then L A z k (HHFold.unit ⟨j,hj⟩,0)
  else if j = 3 then L A z k (0,1) else W A z k

/-- A separate set of differential enclosures at each node. -/
structure LocalJets (A : Arcs) (z : V) : Prop where
  state : ∀ k < 48, ∀ i < 4, ∀ j < 4,
    holds (row i (D A z k (axis k j))) (atB (localB k) (i*6+j))
  forcing : ∀ k < 48, ∀ i < 4, ∀ j, 3 ≤ j → j < 5 →
    holds (row i (force A z k j)) (atB (localB k) (i*6+j+1))

variable {A : Arcs} {z : V}

theorem recur (h : ArcSmooth A z) (zero : residual A z = 0) {k : Nat} (lk : k < 48) (j : Nat) :
    X A z (k+1) j = D A z k (X A z k j) + force A z k j := by
  unfold X force
  by_cases j3 : j < 3
  · rw [dif_pos j3,dif_pos j3,if_pos j3,first h zero lk, add_zero]
    rfl
  rw [dif_neg j3,dif_neg j3,if_neg j3]
  by_cases je : j = 3
  · rw [if_pos je,if_pos je,if_pos je,first h zero lk]
    change d1 A z k (1,L A z k (0,1)) =
      d1 A z k (0,L A z k (0,1)) + d1 A z k (1,0)
    rw [← map_add]
    simp
  · rw [if_neg je,if_neg je,if_neg je,second h zero lk]
    rfl

theorem init (A : Arcs) (z : V) (j : ℕ) :
    X A z 0 j = if hj : j < 3 then (0,HHFold.unit ⟨j,hj⟩) else 0 := by
  unfold X L
  rw [dL0,W0]
  split
  · rfl
  · split <;> rfl

theorem basis (A : Arcs) (z : V) (k j : Nat) :
    let x := X A z k j
    x = row 0 x • axis k 0 + row 1 x • axis k 1 +
        (row 2 x • axis k 2 + row 3 x • axis k 3) := by
  intro x
  change x = x.1 • (if k = 0 then (0:Phase) else (1,0)) + x.2 0 • (0,HHFold.unit 0) +
    (x.2 1 • (0,HHFold.unit 1) + x.2 2 • (0,HHFold.unit 2))
  apply Prod.ext
  · by_cases he : k = 0
    · subst k
      simp only [x,init]
      split <;> simp
    · simp [he]
  · ext i
    by_cases he : k = 0 <;> fin_cases i <;> simp [HHFold.unit,he]

theorem scalar (h : ArcSmooth A z) (zero : residual A z = 0) {k : ℕ} (lk : k < 48)
    (i j : ℕ) :
    let x := X A z k j
    let f := fun l => row i (D A z k (axis k l))
    row i (X A z (k+1) j) =
      f 0 * row 0 x + f 1 * row 1 x + (f 2 * row 2 x + f 3 * row 3 x) +
      row i (force A z k j) := by
  dsimp only
  rw [recur h zero lk]
  rw [congrArg (D A z k) (basis A z k j)]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem seeded : ∀ i : Fin 4, ∀ j : Fin 5, atB (globalB 0) (i.val*5+j.val) =
    if i.val = j.val+1 then (O,0,0) else (0,0,0) := by decide +kernel

theorem seed (A : Arcs) (z : V) (i j : ℕ) (hi : i < 4) (hj : j < 5) :
    holds (row i (X A z 0 j)) (atB (globalB 0) (i*5+j)) := by
  have num := seeded ⟨i,hi⟩ ⟨j,hj⟩
  rw [num,init]
  interval_cases i <;> interval_cases j <;>
    norm_num [holds,encl,row,HHFold.π,HHFold.unit]

theorem accumulated (h : ArcSmooth A z) (zero : residual A z = 0) (b : LocalJets A z)
    (k : ℕ) (lk : k ≤ 48) (i j : ℕ) (hi : i < 4) (hj : j < 5) :
    holds (row i (X A z k j)) (atB (globalB k) (i*5+j)) := by
  induction k generalizing i with
  | zero => exact seed A z i j hi hj
  | succ k ih =>
    have test := List.all_eq_true.mp checked k (List.mem_range.mpr lk)
    unfold passed at test
    have t := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_range.mpr hi))
      j (List.mem_range.mpr hj)
    have f : holds (row i (force A z k j))
        (if j < 3 then (0,0,0) else atB (localB k) (i*6+j+1)) := by
      split
      · rename_i lt
        simp [force,lt,holds,encl]
      · exact b.forcing k lk i hi j (by omega) hj
    have u := b.state k lk i hi
    rw [scalar h zero lk i j]
    exact transfer (u 0 (by decide)) (u 1 (by decide)) (u 2 (by decide)) (u 3 (by decide))
      (ih (by omega) 0 (by decide)) (ih (by omega) 1 (by decide))
      (ih (by omega) 2 (by decide)) (ih (by omega) 3 (by decide)) f t


-- Final section coordinates
set_option maxHeartbeats 7000000 in
theorem spectrum (hz : z ∈ closedBall trial HHBound.radius) (h : ArcSmooth A z)
    (zero : residual A z = 0) (bounds : LocalJets A z) :
    HHFold.Enclosed (returnMap A) (start z) (tangent z) := by
  have fin := accumulated h zero bounds 48 le_rfl
  have normed : tangent z 2 = 1 := (lastBlock zero).2.2
  have coord (i : HHBound.I) : |z i - trial i| ≤ HHBound.radius := by
    rw [mem_closedBall, dist_eq_norm] at hz
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm _ i).trans hz
  unfold HHFold.Enclosed
  rw [final_first h zero,final_second h zero]
  constructor
  · change Box (row 1 (X A z 48 0)) _ _
    have cell := fin 1 0 (by decide) (by decide)
    rw [show atB (globalB 48) (1*5+0) =
      (0,33121665632468684930019917575975105234,998343606444498221252825) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 1 (X A z 48 1)) _ _
    have cell := fin 1 1 (by decide) (by decide)
    rw [show atB (globalB 48) (1*5+1) =
      (0,54940125659289473848080428979444203652,488773739546492560971979) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 1 (X A z 48 2)) _ _
    have cell := fin 1 2 (by decide) (by decide)
    rw [show atB (globalB 48) (1*5+2) =
      (0,168171391227755258712568049367274719041,572010032933402915654675) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 2 (X A z 48 0)) _ _
    have cell := fin 2 0 (by decide) (by decide)
    rw [show atB (globalB 48) (2*5+0) =
      (0,46377274205659940717957661794951735661,886728726367179550706151) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 2 (X A z 48 1)) _ _
    have cell := fin 2 1 (by decide) (by decide)
    rw [show atB (globalB 48) (2*5+1) =
      (0,76927691403901544017436767369679470375,434128893617286416072183) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 2 (X A z 48 2)) _ _
    have cell := fin 2 2 (by decide) (by decide)
    rw [show atB (globalB 48) (2*5+2) =
      (0,235475196538751983437564480701492944411,508059120295890438534250) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 3 (X A z 48 0)) _ _
    have cell := fin 3 0 (by decide) (by decide)
    rw [show atB (globalB 48) (3*5+0) =
      (88693663504501682874585866395578388425,0,1556235152845528552499939) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 3 (X A z 48 1)) _ _
    have cell := fin 3 1 (by decide) (by decide)
    rw [show atB (globalB 48) (3*5+1) =
      (147119443577512755339218759023961427754,0,761907449042129198756376) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 3 (X A z 48 2)) _ _
    have cell := fin 3 2 (by decide) (by decide)
    rw [show atB (globalB 48) (3*5+2) =
      (450331723959765939397998998320759661394,0,891654709033742595872083) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (z 4) _ _
    have c := abs_le.mp (coord 4)
    unfold trial at c
    rw [show trialNums.get (Fin.cast trial_length.symm (4 : HHBound.I)) =
      (-2344114073153033240719893331925496540205175421911163076608:ℤ) by decide +kernel] at c
    norm_num [HHBound.radius,Box] at c ⊢
    constructor <;> linarith only [c.1,c.2]
  · change Box (z 5) _ _
    have c := abs_le.mp (coord 5)
    unfold trial at c
    rw [show trialNums.get (Fin.cast trial_length.symm (5 : HHBound.I)) =
      (-3282251030074037001794204021150340443810184774369531985920:ℤ) by decide +kernel] at c
    norm_num [HHBound.radius,Box] at c ⊢
    constructor <;> linarith only [c.1,c.2]
  · rw [normed]
    norm_num [Box]
  · change Box (row 1 (X A z 48 4)) _ _
    have cell := fin 1 4 (by decide) (by decide)
    rw [show atB (globalB 48) (1*5+4) =
      (10958558183579652314671893871672580961809,0,60470032181571060833724100) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 2 (X A z 48 4)) _ _
    have cell := fin 2 4 (by decide) (by decide)
    rw [show atB (globalB 48) (2*5+4) =
      (14778045671472642470129314399993399697230,0,53705549612230687716250031) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 3 (X A z 48 4)) _ _
    have cell := fin 3 4 (by decide) (by decide)
    rw [show atB (globalB 48) (3*5+4) =
      (0,27426166779943498365430537544137998476203,94262707319619828617990919) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 1 (X A z 48 3)) _ _
    have cell := fin 1 3 (by decide) (by decide)
    rw [show atB (globalB 48) (1*5+3) =
      (0,54856478196501479946251334267374892621,87989969833836712422206) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 2 (X A z 48 3)) _ _
    have cell := fin 2 3 (by decide) (by decide)
    rw [show atB (globalB 48) (2*5+3) =
      (0,77202076445356218854139270790432205709,78153276380450233220708) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]
  · change Box (row 3 (X A z 48 3)) _ _
    have cell := fin 3 3 (by decide) (by decide)
    rw [show atB (globalB 48) (3*5+3) =
      (143759054549443748611345586605628226863,0,137154333522036038468447) by decide +kernel] at cell
    norm_num [holds,encl,O,abs_le,Box] at cell ⊢
    constructor <;> linarith only [cell.1,cell.2]

#print axioms HHJet.spectrum
end HHJet
