import ThreeArcs
import Ends

/-!
# Splitting a positive loop at zero damping

Eliminate the second concentration without changing the clock. The speed
B is positive by the first nullcline at the left turn. The loop crosses
the zero of the damping coefficient strictly, because along the loop
the derivative of G(x)+w²/2 is −B f(x) w².
-/
namespace Chemical.Three
open FourCycles Trace Set
noncomputable section

private theorem flat {T : ℝ} (hT : 0 < T) {U D : ℝ → ℝ}
    (per : Function.Periodic U T) (hd : ∀ t, HasDerivAt U (D t) t)
    (hn : ∀ t, 0 ≤ D t) (t : ℝ) : D t = 0 := by
  have mono := monotone_of_hasDerivAt_nonneg hd hn
  apply IsLocalMin.hasDerivAt_eq_zero _ (hd t)
  apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
  intro r _
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-r)/T)
  calc U t
    _ ≤ U (r + n*T) := mono (by linarith [(div_lt_iff₀ hT).mp hn])
    _ = U r := per.nat_mul n r

private theorem bracket {T a b r A : ℝ} {x w B f g G : ℝ → ℝ}
    (hT : 0 < T) (hab : a < b) (px : Function.Periodic x T) (pw : Function.Periodic w T)
    (low : ∀ t, x a ≤ x t) (high : ∀ t, x t ≤ x b) (hr : ∀ t, r < x t)
    (hB : ∀ t, 0 < B t) (up : ∀ t ∈ Ioo a b, 0 < w t)
    (dx : ∀ t, HasDerivAt x (B t * w t) t)
    (dw : ∀ t, HasDerivAt w (B t * (-g (x t) - f (x t) * w t)) t)
    (dG : ∀ t, HasDerivAt G (g (x t)) (x t))
    (hf : StrictAntiOn f (Ioi r)) (hA : r < A) (hz : f A = 0) :
    x a < A ∧ A < x b := by
  let U := fun t => G (x t) + w t ^ 2 / 2
  have pu : Function.Periodic U T := by intro t; unfold U; rw [px t,pw t]
  have du : ∀ t, HasDerivAt U (B t * (-f (x t)) * w t ^ 2) t := by
    intro t
    convert ((dG t).comp t (dx t)).fun_add (((dw t).fun_pow 2).div_const 2) using 1
    · rfl
    ring
  obtain ⟨m,hm⟩ := exists_between hab
  have hw := up m hm
  have hnx := (mul_pos (hB m) hw).ne'
  have la : x a < x m := (low m).lt_of_ne fun h => hnx <|
    IsLocalMin.hasDerivAt_eq_zero (IsMinOn.isLocalMin (s := univ)
      (fun t _ => h ▸ low t) Filter.univ_mem) (dx m)
  have lb : x m < x b := (high m).lt_of_ne fun h => hnx <|
    IsLocalMax.hasDerivAt_eq_zero (IsMaxOn.isLocalMax (s := univ)
      (fun t _ => h.symm ▸ high t) Filter.univ_mem) (dx m)
  constructor
  · by_contra! h
    have nn : ∀ t, 0 ≤ B t * (-f (x t)) * w t ^ 2 := by
      intro t
      have hn := hf.antitoneOn hA (hr t) (h.trans (low t))
      rw [hz] at hn
      exact mul_nonneg (mul_nonneg (hB t).le (neg_nonneg.mpr hn)) (sq_nonneg _)
    have hn := hf hA (hr m) (h.trans_lt la)
    rw [hz] at hn
    exact (mul_pos (mul_pos (hB m) (neg_pos.mpr hn))
      (sq_pos_of_pos hw)).ne' (flat hT pu du nn m)
  · by_contra! h
    have nn : ∀ t, 0 ≤ -(B t * (-f (x t)) * w t ^ 2) := by
      intro t
      have hn := hf.antitoneOn (hr t) hA ((high t).trans h)
      rw [hz] at hn
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hB t).le (neg_nonpos.mpr hn)) (sq_nonneg _))
    have hn := hf (hr m) hA (lb.trans_le h)
    rw [hz] at hn
    have eq := flat hT (show Function.Periodic (fun s => -U s) T by
      intro s; exact congrArg Neg.neg (pu s)) (fun s => (du s).neg) nn m
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hB m) (neg_neg_of_pos hn))
      (sq_pos_of_pos hw)).ne (neg_eq_zero.mp eq)

variable {H : FourCycles.Field} {L : Loop H}

structure Lienard (z : TwoArcs L) (r A : ℝ) (f g : ℝ → ℝ) where
  B : ℝ → ℝ
  w : ℝ → ℝ
  lt : r < (L.z z.a).1
  left : (L.z z.a).1 < A
  right : A < (L.z z.b).1
  wa : w z.a = 0
  wb : w z.b = 0
  wc : w z.c = 0
  up : ∀ t ∈ Ioo z.a z.b, 0 < w t
  down : ∀ t ∈ Ioo z.b z.c, w t < 0
  hp : ∀ t, 0 < B t
  dx : ∀ t, HasDerivAt (fun s => (L.z s).1) (B t * w t) t
  dw : ∀ t, HasDerivAt w (B t * (-g (L.z t).1 - f (L.z t).1 * w t)) t
  db : ∀ t, HasDerivAt B ((H.trace (L.z t) + B t * f (L.z t).1) * B t) t
  closed : B z.a = B z.c

theorem reduceLoop {p r b r₀ A : ℝ} {D E G f g : ℝ → ℝ}
    (z : TwoArcs L) (hpos : ∀ t, Pos (L.z t))
    (hp : 0 < p) (hb : 0 ≤ b) (er : r/p = r₀)
    (eval : H.eval = affineY p r b D E)
    (trace : ∀ v : Plane, H.trace v = 2*v.1 - p*v.2 + E v.1)
    (ef : ∀ u, r₀ < u → damp p r b E u / (p*u-r)^2 = f u)
    (eg : ∀ u, r₀ < u → restore p r b D E u / (p*u-r)^2 = g u)
    (primitive : ∀ u, 0 < u → 0 < p*u-r → HasDerivAt G
      (restore p r b D E u / (p*u-r)^2) u)
    (hf : StrictAntiOn f (Ioi r₀)) (hA : r₀ < A) (hz : f A = 0) :
    Nonempty (Lienard z r₀ A f g) := by
  let x := fun t => (L.z t).1
  let y := fun t => (L.z t).2
  let B := fun t => p*x t-r
  let w := fun t => (x t^2+b)/B t - y t
  have hB : ∀ t, 0 < B t := by
    have h := z.turn_a
    rw [eval] at h
    change x z.a^2 + b - B z.a * y z.a = 0 at h
    have ha := pos_of_mul_pos_left
      (show 0 < B z.a * y z.a by linarith [sq_pos_of_pos (hpos z.a).1])
      (hpos z.a).2.le
    intro t
    change 0 < p*(L.z t).1-r
    change 0 < p*(L.z z.a).1-r at ha
    linarith only [ha,mul_le_mul_of_nonneg_left (z.low t) hp.le]
  have hr : ∀ t, r₀ < x t := by
    intro t
    rw [← er]
    have h : 0 < p*x t-r := hB t
    exact (div_lt_iff₀ hp).mpr (by linarith)
  have rate : ∀ t, (H.eval (L.z t)).1 = B t * w t := by
    intro t
    rw [eval]
    change x t ^ 2 + b - B t * y t = B t * ((x t^2+b)/B t - y t)
    field_simp [(hB t).ne']
  have dx : ∀ t, HasDerivAt x (B t * w t) t := by
    intro t
    rw [← rate]
    simpa using (L.ode t).hasFDerivAt.fst.hasDerivAt
  have dy : ∀ t, HasDerivAt y (D (x t) + E (x t)*y t) t := by
    intro t
    have h := (L.ode t).hasFDerivAt.snd.hasDerivAt
    rw [eval] at h
    simpa [affineY] using h
  have db : ∀ t, HasDerivAt B (p * (B t * w t)) t :=
    fun t => ((dx t).const_mul p).sub_const r
  have dw : ∀ t, HasDerivAt w (B t * (-g (x t) - f (x t) * w t)) t := by
    intro t
    rw [← eg _ (hr t),← ef _ (hr t)]
    have dN := ((dx t).fun_pow 2).add_const b
    convert (dN.fun_div (db t) (hB t).ne').fun_sub (dy t) using 1
    have hn : B t ≠ 0 := (hB t).ne'
    simp only [damp,restore,w,show p*x t-r = B t from rfl]
    field_simp
    ring
  have db' : ∀ t, HasDerivAt B ((H.trace (L.z t) + B t * f (x t)) * B t) t := by
    intro t
    rw [trace,← ef _ (hr t)]
    convert db t using 1
    change (2*x t - p*y t + E (x t) + B t * (damp p r b E (x t) / B t^2)) * B t = _
    have hn : B t ≠ 0 := (hB t).ne'
    simp only [damp,w,show p*x t-r = B t from rfl]
    field_simp
    ring
  have wu : ∀ t ∈ Ioo z.a z.b, 0 < w t := by
    intro t ht
    have h := z.rising t ht
    rw [rate] at h
    exact pos_of_mul_pos_right h (hB t).le
  have px : Function.Periodic x L.T := L.per.comp Prod.fst
  have pw : Function.Periodic w L.T := by
    intro t
    unfold w B x y
    rw [L.per t]
  have dG : ∀ t, HasDerivAt G (g (x t)) (x t) := by
    intro t
    rw [← eg _ (hr t)]
    exact primitive _ (hpos t).1 (hB t)
  obtain ⟨hl,hu⟩ := bracket L.pos z.ab px pw z.low z.high hr hB wu dx dw dG hf hA hz
  have stop : ∀ t, (H.eval (L.z t)).1 = 0 → w t = 0 := by
    intro t h
    exact (mul_eq_zero.mp ((rate t).symm.trans h)).resolve_left (hB t).ne'
  refine ⟨⟨B,w,hr z.a,hl,hu,stop _ z.turn_a,stop _ z.turn_b,stop _ ?_,wu,?_,
    hB,dx,dw,db',?_⟩⟩
  · rw [z.closed,z.turn_a]
  · intro t ht
    have h := z.falling t ht
    rw [rate] at h
    exact neg_of_mul_neg_right h (hB t).le
  · unfold B x
    rw [z.closed]

theorem Nine.reduce {c d e A : ℝ} (h : Nine c d e) (hA : c/(1+c) < A)
    (hf : Positive.f9 c d e A = 0) {L : Loop (f9 c d e)} (z : TwoArcs L)
    (hp : ∀ t, Pos (L.z t)) :
    Nonempty (Lienard z (c/(1+c)) A (Positive.f9 c d e) (Positive.g9 c d e)) := by
  have n : Positive.Nine c d e := ⟨h.hc,h.hd.le,h.trace,h.focus,h.arith⟩
  have hc := h.hc
  refine reduceLoop (p := 1+c) (r := c) (b := 0)
    (D := fun x => d*x^2) (E := fun x => e*x-(d+e)) (G := pot9 c d e)
    z hp (by positivity) le_rfl rfl (f9_eval c d e) ?_ ?_ ?_
    (fun _ _ ha => pot9_deriv hc ha) n.falling hA hf
  · intro v
    simp only [f9,FourCycles.Field.trace,Poly.dx,Poly.dy]
    ring
  · intro x hx
    have hh := (n.stripPos hx).2
    unfold damp Positive.f9
    field_simp
    ring
  · intro x _
    unfold restore Positive.g9 Positive.restoring
    congr 1
    ring

theorem Ten.reduce {c d e A : ℝ} (h : Ten c d e) (hA : 0 < A)
    (hf : Positive.f10 c e A = 0) {L : Loop (f10 c d e)} (z : TwoArcs L)
    (hp : ∀ t, Pos (L.z t)) :
    Nonempty (Lienard z 0 A (Positive.f10 c e) (Positive.g10 c d e)) := by
  have n : Positive.Ten c d e := ⟨h.hc,h.trace,h.det⟩
  have hc := h.hc
  refine reduceLoop (p := 1+c) (r := 0) (b := c)
    (D := fun x => d*x^2+e-d) (E := fun x => -e*x) (G := pot10 c d e)
    z hp (by positivity) hc.le (zero_div _) (f10_eval c d e) ?_ ?_ ?_
    (fun _ ha _ => pot10_deriv hc.le ha) n.falling hA hf
  · intro v
    simp only [f10,FourCycles.Field.trace,Poly.dx,Poly.dy]
    ring
  · intro x hx
    unfold damp Positive.f10
    rw [sub_zero]
    field_simp
    ring
  · intro x hx
    unfold restore Positive.g10
    rw [sub_zero]
    field_simp
    ring

end
end Chemical.Three
