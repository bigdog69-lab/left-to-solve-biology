import HHProjectTests

/-!
# A mixed certificate already contains the physical enclosure

Project the differential equation, including the remainder at every point
of the tube. Auxiliary inputs may be chosen independently at each point.
-/
noncomputable section
open HHBundle HHMesh HHVar HHMixed HHEnclose HHFold
open HHShooting (trial)
namespace HHJoint

def Grid (J : ℝ) (k : ℕ) : Prop :=
  CertList 128 (mixedField J (HHRaw.drive k 1).1) quadRead (quadRows k 1)

private theorem pick {b : Box} (ok : populated b = true) :
    ∃ x, b.InP 128 x := by
  have h {a : Band} (e : a.lo ≤ a.hi) : a.InP 128 (a.lo / (2^128:ℝ)) := by
    unfold Band.InP
    rw [div_mul_cancel₀ _ (by positivity)]
    exact ⟨le_rfl, by exact_mod_cast e⟩
  rw [populated,decide_eq_true_eq] at ok
  exact ⟨(b.u.lo / (2^128:ℝ), ![b.m.lo / (2^128:ℝ),b.n.lo / (2^128:ℝ),b.h.lo / (2^128:ℝ)]),
    h ok.1,h ok.2.1,h ok.2.2.1,h ok.2.2.2⟩

private theorem extend {s : Column → Box} (ok : ∀ i, populated (s i) = true)
    (x : Phase) (h : (s (false,false)).InP 128 x) :
    ∃ y : Quad, y.1.1 = x ∧ ∀ i, (s i).InP 128 (quadRead i y) := by
  obtain ⟨a,ha⟩ := pick (ok (false,true))
  obtain ⟨b,hb⟩ := pick (ok (true,false))
  obtain ⟨c,hc⟩ := pick (ok (true,true))
  refine ⟨((x,a),(b,c)),rfl,?_⟩
  rintro ⟨u,v⟩
  cases u <;> cases v
  · exact h
  · exact ha
  · exact hb
  · exact hc

private theorem restore {x : Phase} {b : Box} (h : b.InP 128 x) : b.In x := by
  simpa only [Box.In,Box.InP,Band.In,Band.InP,HHMesh.unit,Int.cast_pow,Int.cast_ofNat] using h

private theorem transfer {k n a : ℕ} {w : Box} {J : ℝ}
    (g : Grid J k) (ok : agrees k n w a = true) :
    ∀ x, (rowField a).In x → w.Cert (table a) J x := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  let r := rowsAt k n
  have t : (r (false,false)).time 128 = w.time := by
    rw [Raw.time,show (r (false,false)).ticks = w.len from ok.1.1.1.1]
    rfl
  have p (i : ℕ) (hi : i < 26) (y : Quad)
      (u : (Box.row ((r (false,false)).coeffs 128) i).InP 128 (quadRead (false,false)
        ((r (false,false)).time 128 ^ i • coeff (mixedField J (HHRaw.drive k 1).1) i y))) :
      (Box.row (table a) i).In (w.time ^ i • coeff (rhs J) i y.1.1) := by
    have e := coeff_map (smooth_mixed J (HHRaw.drive k 1).1) (smooth_at_current J)
      (quadRead (false,false)) (fun _ => rfl) i y
    rw [t,map_smul,← e] at u
    exact restore (fits_sound (List.all_eq_true.mp ok.1.2 i (List.mem_range.mpr hi)) u)
  intro x hx
  obtain ⟨y,rfl,hy⟩ := extend (s:=fun i => (r i).start 128) (fun i => (ok.2 i).2.1) x
    (fits_sound ok.1.1.1.2 (HHMatch.convert hx))
  have cert := g n (fun i => (ok.2 i).1) y hy (false,false)
  constructor
  · intro i hi
    exact p i (by omega) y (cert.1 i hi)
  · intro z hz
    obtain ⟨q,rfl,hq⟩ := extend (s:=fun i => (r i).tube 128) (fun i => (ok.2 i).2.2) z
      (fits_sound ok.1.1.2 (HHMatch.convert hz))
    exact p 25 (by decide) q (cert.2 q hq)

private theorem chain {k n : ℕ} {J : ℝ} {ws : List Box} {ns : List ℕ}
    (g : Grid J k) (h : agreesAll k n ws ns = true) : Local J ws ns := by
  induction ws generalizing n ns with
  | nil => cases ns <;> simp_all only [agreesAll,Local,Bool.false_eq_true]
  | cons w ws ih =>
    cases ns with
    | nil => simp [agreesAll] at h
    | cons a as =>
      rw [agreesAll,Bool.and_eq_true] at h
      exact ⟨transfer g h.1,ih h.2⟩

theorem project (h : ∀ J : ℝ, |J - trial 3| ≤ HHWindow.width → ∀ k < 48, Grid J k) :
    HHMesh.Coefficients := by
  intro J hj
  constructor
  · intro k hk
    exact chain (h J hj k hk) (n:=0) (matching hk)
  · have e : rowField lastPacket = output 47 := by rfl
    rw [← e]
    exact transfer (h J hj 47 (by decide)) agree_last

#print axioms project
end HHJoint
