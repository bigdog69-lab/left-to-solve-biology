import HHFoldArcSmooth
/-!
Transporting the first and second return derivatives. At a shooting
solution the variational node stored in the residual is exactly the
input to the second derivative of the next flight.
-/
noncomputable section
open Filter Topology
namespace HHJet
open HHShooting
open HHBound (V)

variable {A : Arcs} {z : V}

def path (A : Arcs) (k : ℕ) (p : Point) := orbit A p.2 k p.1
def d1 (A : Arcs) (z : V) (k : ℕ) := fderiv ℝ (joint A k) (z 3,state z k)
def d2 (A : Arcs) (z : V) (k : ℕ) :=
  fderiv ℝ (fderiv ℝ (joint A k)) (z 3,state z k) (0,variation z k) (0,variation z k)
def base (z : V) : Point := (tangent z,0)
def L (A : Arcs) (z : V) (k : ℕ) := fderiv ℝ (path A k) (start z)
def W (A : Arcs) (z : V) (k : ℕ) :=
  fderiv ℝ (fderiv ℝ (path A k)) (start z) (base z) (base z)

theorem smooth (h : ArcSmooth A z) (zero : residual A z = 0) (k : ℕ) (lk : k ≤ 48) :
    ContDiffAt ℝ 2 (path A k) (start z) := by
  induction k with
  | zero => exact contDiffAt_const.prodMk contDiffAt_fst
  | succ k ih =>
    have hh := h k (by omega)
    rw [← (transport zero (arc_partial h) k (by omega)).1] at hh
    exact hh.comp (start z) (contDiffAt_snd.prodMk (ih (by omega)))

theorem der (h : ArcSmooth A z) (zero : residual A z = 0) (k : ℕ) (lk : k ≤ 48) :
    HasFDerivAt (path A k) (L A z k) (start z) :=
  ((smooth h zero k lk).differentiableAt (by decide)).hasFDerivAt

theorem first (h : ArcSmooth A z) (zero : residual A z = 0) {k : ℕ} (lk : k < 48)
    (u : Point) : L A z (k+1) u = d1 A z k (u.2,L A z k u) := by
  have e := (transport zero (arc_partial h) k (by omega)).1
  change path A k (start z) = _ at e
  unfold d1
  rw [← e]
  have a := h k lk
  rw [← e] at a
  have diff := ((a.differentiableAt (by decide)).hasFDerivAt).comp (start z)
    ((HHFold.current.hasFDerivAt).prodMk (der h zero k lk.le))
  exact DFunLike.congr_fun ((der h zero (k+1) lk).unique diff) u

theorem tangent_path (h : ArcSmooth A z) (zero : residual A z = 0) {k : ℕ} (lk : k < 48) :
    L A z k (base z) = variation z k := by
  have hi := (hasFDerivAt_id (𝕜:=ℝ) (start z).1).prodMk
    (hasFDerivAt_const (𝕜:=ℝ) (z 3) (start z).1)
  have ht := (der h zero k lk.le).comp (start z).1 hi
  exact (DFunLike.congr_fun ht.fderiv.symm (tangent z)).trans
    (transport zero (arc_partial h) k (by omega)).2.2

theorem dL0 (A : Arcs) (p : Point) :
    fderiv ℝ (path A 0) p = (0 : Point →L[ℝ] ℝ).prod HHFold.gates :=
  ((hasFDerivAt_const (𝕜:=ℝ) (20:ℝ) p).prodMk HHFold.gates.hasFDerivAt).fderiv

theorem W0 (A : Arcs) (z : V) : W A z 0 = 0 := by
  unfold W
  rw [show fderiv ℝ (path A 0) = fun _ => (0 : Point →L[ℝ] ℝ).prod HHFold.gates
    from funext (dL0 A),fderiv_fun_const]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chain {f : Point → Phase} {Q : ℝ × Phase → E} {x : Point}
    (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 Q (x.2,f x)) (u : Point) :
    fderiv ℝ (fderiv ℝ (fun p : Point => Q (p.2,f p))) x u u =
      fderiv ℝ Q (x.2,f x) (0,fderiv ℝ (fderiv ℝ f) x u u) +
      fderiv ℝ (fderiv ℝ Q) (x.2,f x) (u.2,fderiv ℝ f x u) (u.2,fderiv ℝ f x u) := by
  let F := fun p : Point => (p.2,f p)
  let P := Q ∘ F
  let e := ContinuousLinearMap.apply ℝ E u
  let d := ContinuousLinearMap.apply ℝ Phase u
  have hF : ContDiffAt ℝ 2 F x := contDiffAt_snd.prodMk hf
  have hP : ContDiffAt ℝ 2 P x := hq.comp x hF
  have heq : e ∘ fderiv ℝ P =ᶠ[𝓝 x]
      (fun p => fderiv ℝ Q (F p) (u.2,d (fderiv ℝ f p))) := by
    filter_upwards [hf.eventually (by decide),
      hF.continuousAt.eventually (hq.eventually (by decide))] with p fp qp
    have hi := ((qp.differentiableAt (by decide)).hasFDerivAt).comp p
      (HHFold.current.hasFDerivAt.prodMk ((fp.differentiableAt (by decide)).hasFDerivAt))
    change e (fderiv ℝ P p) = _
    have ei : fderiv ℝ P p = _ := hi.fderiv
    rw [ei]; rfl
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have hq' : ContDiffAt ℝ 1 (fderiv ℝ Q) (F x) := hq.fderiv_right le_rfl
  have hp' : ContDiffAt ℝ 1 (fderiv ℝ P) x := hP.fderiv_right le_rfl
  have he := e.hasFDerivAt.comp x (hp'.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (hasFDerivAt_const (𝕜:=ℝ) u.2 x).prodMk
    (d.hasFDerivAt.comp x (hf'.differentiableAt one_ne_zero).hasFDerivAt)
  have hQ := (hq'.differentiableAt one_ne_zero).hasFDerivAt.comp x
    (HHFold.current.hasFDerivAt.prodMk ((hf.differentiableAt (by decide)).hasFDerivAt))
  have H := he.unique ((hQ.clm_apply hd).congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun H u

theorem second (h : ArcSmooth A z) (zero : residual A z = 0) {k : ℕ} (lk : k < 48) :
    W A z (k+1) = d1 A z k (0,W A z k) + d2 A z k := by
  have e := (transport zero (arc_partial h) k (by omega)).1
  change path A k (start z) = _ at e
  have a := h k lk
  rw [← e] at a
  have r := chain (smooth h zero k lk.le) a (base z)
  change W A z (k+1) = fderiv ℝ (joint A k) (z 3,path A k (start z)) (0,W A z k) +
    fderiv ℝ (fderiv ℝ (joint A k)) (z 3,path A k (start z))
      (0,L A z k (base z)) (0,L A z k (base z)) at r
  rw [e,tangent_path h zero lk] at r
  exact r

theorem final_first (h : ArcSmooth A z) (zero : residual A z = 0) :
    fderiv ℝ (returnMap A) (start z) = (ContinuousLinearMap.snd ℝ ℝ HHSpectrum.Vec).comp (L A z 48) :=
  (der h zero 48 le_rfl).snd.fderiv

theorem final_second (h : ArcSmooth A z) (zero : residual A z = 0) :
    HHFold.jet (returnMap A) (start z) (tangent z) = (W A z 48).2 := by
  let Q : ℝ × Phase →L[ℝ] HHSpectrum.Vec :=
    (ContinuousLinearMap.snd ℝ ℝ HHSpectrum.Vec).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
  have c := chain (smooth h zero 48 le_rfl) (Q:=Q) Q.contDiff.contDiffAt (base z)
  rw [show fderiv ℝ Q = fun _ => Q from funext fun _ => Q.hasFDerivAt.fderiv, fderiv_fun_const] at c
  simp only [Pi.zero_apply,zero_apply,add_zero] at c
  exact c
end HHJet
