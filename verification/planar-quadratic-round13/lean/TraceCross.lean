import TraceFocal

/-!
# Varying rates of the original network to reach the focal crossing

Only rates change. For any fixed parameter s>0 the coordinate chart inverts
by an affine formula and the time scale k is strictly positive. The linear
trace is R(1−s) with R>0, and the determinant is δs with δ>0.
-/
namespace Chemical.Trace
noncomputable section
open QuadraticODE

/-- Multiply each rate by ℓ raised to the Y exponent of its source. -/
def tune (ℓ : ℝ) (hℓ : 0 < ℓ) (r : Reaction) : Reaction :=
  { r with rate := r.rate * ℓ^(counts r.src).2, pos := mul_pos r.pos (pow_pos hℓ _) }

theorem tune_flow (rs : List Reaction) (ℓ : ℝ) (hℓ : 0 < ℓ) (u v : ℝ) :
    flow (rs.map (tune ℓ hℓ)) (u,v) = flow rs (u,ℓ*v) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,flow,flow,ih]
    congr 1
    apply Prod.ext <;> simp only [term,tune,mul_pow] <;> ring

namespace Params
variable (p : Params)

/-- Entire unfolding in centered coordinates. -/
def family (R s : ℝ) : FourCycles.Field :=
  ⟨⟨p.a,p.b,0,0,1,0⟩,
   ⟨(1-s)*R*p.a-s*p.δ*p.r,(1-s)*R*p.b+s*p.δ*p.w,0,-s*p.δ,(1-s)*R,0⟩⟩

theorem family_eval (R s : ℝ) (z : Point) :
    (p.family R s).eval z = ((p.field z).1,(1-s)*R*(p.field z).1+s*(p.field z).2) := by
  apply Prod.ext <;> simp [family,FourCycles.Field.eval,FourCycles.Poly.eval,field,U,V] <;> ring

@[simp] theorem family_origin (R s : ℝ) : (p.family R s).eval 0 = 0 := by
  simp [p.family_eval,field,U,V]

@[simp] theorem family_center (R : ℝ) (z : Point) : (p.family R 1).eval z = p.field z := by
  simp [p.family_eval]

@[simp] theorem family_det (R s : ℝ) : (p.family R s).det 0 = s*p.δ := by
  simp [family,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy]

@[simp] theorem family_trace (R s : ℝ) : (p.family R s).trace 0 = (1-s)*R := by
  simp [family,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]

theorem transverse (R : ℝ) :
    HasDerivAt (fun s => (p.family R s).trace 0) (-R) 1 := by
  simpa using (((hasDerivAt_id' (1:ℝ)).const_sub 1).mul_const R)

end Params

def chart (x y q R : ℝ) (z : Point) : Point :=
  (x*(1+z.1),y*(1+(R*z.1-z.2)/q))

def linear (x y q R : ℝ) (z : Point) : Point :=
  (x*z.1,y*((R*z.1-z.2)/q))

theorem chart_inv {x y q : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (R : ℝ) (z : Point) :
    let w := chart x y q R z
    (w.1/x-1,R*(w.1/x-1)-q*(w.2/y-1)) = z := by
  dsimp only [chart]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- The same reaction list with rates tuned by L*s undergoes a transverse
trace crossing at s=1, with a strictly negative first focal coefficient.
The relation is an identity of vector fields, for every z and s>0. -/
def Crossing (rs : List Reaction) : Prop :=
  ∃ (p : Params) (R x y q k L : ℝ), 0 < p.δ ∧ 0 < p.N ∧ 0 < R ∧
    0 < x ∧ 0 < y ∧ 0 < q ∧ 0 < k ∧ 1 < L ∧
    ∀ (s : ℝ) (h : 0 < L*s) (z : Point),
      flow (rs.map (tune (L*s) h)) (chart x (y/(L*s)) q R z) =
      k • linear x (y/(L*s)) q R ((p.family R s).eval z)

private theorem realize {rs : List Reaction} {x y q k R L : ℝ} {p : Params}
    {F : Point → Point} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hq : 0 < q)
    (hR : 0 < R) (hL : 1 < L) (hδ : 0 < p.δ) (hN : 0 < p.N)
    (hr : ∀ z : Point, flow rs (x*z.1,y*z.2) = (x*k*(F z).1,y*k*(F z).2))
    (he : ∀ z, ((F (chart 1 1 q R z)).1, R*(F (chart 1 1 q R z)).1-q*L*(F (chart 1 1 q R z)).2) = p.field z) : Crossing rs := by
  refine ⟨p,R,x,y,q,k,L,hδ,hN,hR,hx,hy,hq,hk,hL,?_⟩
  intro s h z
  have H : 0 < L := by linarith
  have hs : 0 < s := pos_of_mul_pos_right h H.le
  have aux : flow (rs.map (tune (L*s) h)) (chart x (y/(L*s)) q R z) =
      flow rs (x*(chart 1 1 q R z).1,y*(chart 1 1 q R z).2) := by
    unfold chart
    rw [tune_flow]
    congr 2 <;> dsimp <;> field_simp
  rw [aux,hr,Params.family_eval,← he]
  apply Prod.ext <;> simp only [linear, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp
  ring

def par9 (c d e L : ℝ) : Params :=
  ⟨L*det9 c d e,c^2,1+c,1-c,1⟩

def par10 (c d e L : ℝ) : Params :=
  ⟨2*L*det10 c d e,c,1,1/2,0⟩

theorem realize9 {rs : List Reaction} {c d e x y k : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hc : 0 ≤ c) (hd : 0 < d)
    (ht : 0 < 1-c-d) (hdet : 0 < det9 c d e)
    (hr : ∀ z : Point, flow rs (x*z.1,y*z.2) = (x*k*(sys9 c d e z).1,y*k*(sys9 c d e z).2)) :
    Crossing rs := by
  let L := (1-c)/d
  have hR : 0 < 1-c := by linarith
  have hL : 1 < L := (lt_div_iff₀ hd).mpr (by linarith)
  have hL' : 0 < L := by linarith
  refine realize (p := par9 c d e L) hx hy hk zero_lt_one hR hL
    (mul_pos hL' hdet) ?_ hr ?_
  · simp only [Params.N,par9]
    positivity
  intro z
  apply Prod.ext <;> simp only [Params.field,Params.U,Params.V,par9,L,det9,
    sys9,affineY,chart] <;> field_simp <;> ring

theorem realize10 {rs : List Reaction} {c d e x y k : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hc : 0 < c) (he : 0 < e)
    (ht : 0 < 1-c-e) (hdet : 0 < det10 c d e)
    (hr : ∀ z : Point, flow rs (x*z.1,y*z.2) = (x*k*(sys10 c d e z).1,y*k*(sys10 c d e z).2)) :
    Crossing rs := by
  let L := (1-c)/e
  have hR : 0 < 1-c := by linarith
  have hL : 1 < L := (lt_div_iff₀ he).mpr (by linarith)
  have hL' : 0 < L := by linarith
  have hq : 0 < 1+c := by positivity
  refine realize (p := par10 c d e L) hx hy hk hq hR hL
    (mul_pos (by positivity) hdet) ?_ hr ?_
  · simp only [Params.N,par10]
    positivity
  intro z
  apply Prod.ext <;> simp only [Params.field,Params.U,Params.V,par10,L,det10,
    sys10,affineY,chart] <;> field_simp <;> ring

end
end Chemical.Trace
