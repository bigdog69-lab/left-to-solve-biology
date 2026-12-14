import BarrierFive

/-!
# Four positive equilibria of the common field

Subtracting the two velocities fixes the second coordinate. Factoring
the horizontal velocity leaves two choices for the first coordinate.
The two marked points are foci with opposite trace signs. The other
two equilibria have strictly negative determinant.
-/
namespace Chemical.Nests.CapFive
open FourCycles Set
noncomputable section

def w : ℝ := 1/10^45
def h : ℝ := 1-w^2
def v : ℝ := 1+w*(1+1/10^42)

def lowerSaddle : Plane := (2*(1+w),1)
def upperSaddle : Plane := (2*(1-w)*v,v)

theorem left_center : Left.center = (2*(1-w),1) := by
  norm_num [Left.center,w]

theorem right_center : Right.center = (2*(1+w)*v,v) := by
  norm_num [Right.center,w,v]

theorem factor (z : Plane) :
    4*system.X.eval z = (z.1-2*(1-w)*z.2)*(z.1-2*(1+w)*z.2) ∧
    system.Y.eval z-system.X.eval z = h*(z.2-1)*(z.2-v) := by
  constructor <;> norm_num [system,Poly.eval,w,h,v] <;> ring

theorem equilibria :
    {z | system.eval z = 0} = {Left.center,lowerSaddle,upperSaddle,Right.center} := by
  ext z
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · intro he
    have hx : system.X.eval z = 0 := congrArg Prod.fst he
    have hy : system.Y.eval z = 0 := congrArg Prod.snd he
    obtain ⟨ha,hb⟩ := factor z
    rw [hx,mul_zero] at ha
    rw [hx,hy,sub_self] at hb
    have hh : h ≠ 0 := by norm_num [h,w]
    rcases mul_eq_zero.mp hb.symm with hm|hm
    · have hz := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hh)
      rcases mul_eq_zero.mp ha.symm with hj|hj
      · left
        rw [left_center]
        exact Prod.ext (by simpa [hz] using sub_eq_zero.mp hj) hz
      · right; left
        exact Prod.ext (by simpa [hz,lowerSaddle] using sub_eq_zero.mp hj) hz
    · have hz := sub_eq_zero.mp hm
      rcases mul_eq_zero.mp ha.symm with hj|hj
      · right; right; left
        exact Prod.ext (by simpa [hz,upperSaddle] using sub_eq_zero.mp hj) hz
      · right; right; right
        rw [right_center]
        exact Prod.ext (by simpa [hz] using sub_eq_zero.mp hj) hz
  · rintro (rfl|rfl|rfl|rfl) <;> apply Prod.ext <;>
      norm_num [system,Field.eval,Poly.eval,Left.center,Right.center,lowerSaddle,upperSaddle,w,v]

theorem exactly_four : {z | system.eval z = 0}.encard = 4 := by
  apply Set.encard_eq_four.mpr
  refine ⟨Left.center,lowerSaddle,upperSaddle,Right.center,?_,?_,?_,?_,?_,?_,equilibria⟩
  all_goals norm_num [Left.center,Right.center,lowerSaddle,upperSaddle,v,w]

theorem all_positive (z : Plane) (hz : system.eval z = 0) : 0 < z.1 ∧ 0 < z.2 := by
  have he : z ∈ {u | system.eval u = 0} := hz
  rw [equilibria] at he
  simp only [mem_insert_iff,mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl <;>
    norm_num [Left.center,Right.center,lowerSaddle,upperSaddle,v,w]

theorem classification :
    Left.center ∈ system.good ∧ system.trace Left.center < 0 ∧
    Right.center ∈ system.good ∧ 0 < system.trace Right.center ∧
    system.det lowerSaddle < 0 ∧ system.det upperSaddle < 0 := by
  norm_num [system,Field.good,Field.eval,Field.trace,Field.det,Poly.eval,Poly.dx,Poly.dy,
    Left.center,Right.center,lowerSaddle,upperSaddle,w,v]

#print axioms Chemical.Nests.CapFive.equilibria
#print axioms Chemical.Nests.CapFive.exactly_four
#print axioms Chemical.Nests.CapFive.all_positive
#print axioms Chemical.Nests.CapFive.classification
end
end Chemical.Nests.CapFive
