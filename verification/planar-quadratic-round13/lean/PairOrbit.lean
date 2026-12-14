import PositivePair
import FourCycles.SaddleFlight

/-!
# The two flights of a periodically traversed Liénard curve

The decomposition follows Gerko's `FourCycles.Saddle.TwoArcs` argument.
Here the original velocity is already a coordinate. A positive clock
factor cancels on the open legs. Inverting compact monotone arcs gives
continuity even at the two turning points and at the section `f = 0`.
-/

namespace Chemical.Positive
open FourCycles.Excursion Set Function Filter
open FourCycles.Saddle (continuous_inverse)
open scoped Topology
noncomputable section

structure Curve (r A : ℝ) (F f g : ℝ → ℝ) where
  x : ℝ → ℝ
  w : ℝ → ℝ
  B : ℝ → ℝ
  J : ℝ → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  cf : ContinuousOn f (Ioi r)
  cg : ContinuousOn g (Ioi r)
  ab : a < b
  bc : b < c
  closed : x c = x a
  valid : r < x a
  below : x a < A
  above : A < x b
  wa : w a = 0
  wb : w b = 0
  wc : w c = 0
  rise : ∀ t ∈ Ioo a b, 0 < w t
  fall : ∀ t ∈ Ioo b c, w t < 0
  hp : ∀ t, 0 < B t
  dx : ∀ t, HasDerivAt x (B t * w t) t
  dw : ∀ t, HasDerivAt w (B t * (-g (x t) - f (x t) * w t)) t
  dj : ∀ t, HasDerivAt J (B t * (-f (x t))) t
  primitive : ∀ y, r < y → HasDerivAt F (f y) y
  fp : ∀ y, r < y → y < A → 0 < f y
  fn : ∀ y, A < y → f y < 0

namespace Curve
variable {r A : ℝ} {F f g : ℝ → ℝ} (d : Curve r A F f g)
def lo := d.x d.a
def hi := d.x d.b
theorem middle : d.lo < A ∧ A < d.hi := ⟨d.below,d.above⟩

theorem x_cont : Continuous d.x :=
  continuous_iff_continuousAt.mpr fun t => (d.dx t).continuousAt

theorem w_cont : Continuous d.w :=
  continuous_iff_continuousAt.mpr fun t => (d.dw t).continuousAt

theorem J_cont : Continuous d.J :=
  continuous_iff_continuousAt.mpr fun t => (d.dj t).continuousAt

structure Arc (ε : ℝ) where
  τ : ℝ → ℝ
  unit : ε ^ 2 = 1
  cont : ContinuousOn τ (Icc d.lo d.hi)
  ordinate : ∀ z ∈ Icc d.lo d.hi, d.x (τ z) = z
  sign : ∀ z ∈ Ioo d.lo d.hi, 0 < ε * d.w (τ z)
  bottom : d.w (τ d.lo) = 0
  top : d.w (τ d.hi) = 0

def riseTime := invFunOn d.x (Icc d.a d.b)
def fallTime := invFunOn d.x (Icc d.b d.c)

theorem rising_mono : StrictMonoOn d.x (Icc d.a d.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) d.x_cont.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(d.dx t).deriv]
  exact mul_pos (d.hp t) (d.rise t ht)

theorem falling_anti : StrictAntiOn d.x (Icc d.b d.c) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) d.x_cont.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(d.dx t).deriv]
  exact mul_neg_of_pos_of_neg (d.hp t) (d.fall t ht)

theorem rise_end : d.riseTime d.lo = d.a ∧ d.riseTime d.hi = d.b :=
  ⟨d.rising_mono.injOn.leftInvOn_invFunOn ⟨le_rfl,d.ab.le⟩,
    d.rising_mono.injOn.leftInvOn_invFunOn ⟨d.ab.le,le_rfl⟩⟩

theorem fall_end : d.fallTime d.lo = d.c ∧ d.fallTime d.hi = d.b := by
  rw [lo, ← d.closed]
  exact ⟨d.falling_anti.injOn.leftInvOn_invFunOn ⟨d.bc.le,le_rfl⟩,
    d.falling_anti.injOn.leftInvOn_invFunOn ⟨le_rfl,d.bc.le⟩⟩

def up : d.Arc 1 := by
  have hs : SurjOn d.x (Icc d.a d.b) (Icc d.lo d.hi) :=
    intermediate_value_Icc d.ab.le d.x_cont.continuousOn
  refine ⟨d.riseTime, by norm_num, continuous_inverse isCompact_Icc d.x_cont.continuousOn
    hs.mapsTo_invFunOn d.rising_mono.injOn.leftInvOn_invFunOn hs.rightInvOn_invFunOn,
    hs.rightInvOn_invFunOn, ?_, ?_, ?_⟩
  · intro y hy
    have ht : d.riseTime y ∈ Icc d.a d.b := hs.mapsTo_invFunOn ⟨hy.1.le,hy.2.le⟩
    have he : d.x (d.riseTime y) = y := hs.rightInvOn_invFunOn ⟨hy.1.le,hy.2.le⟩
    rw [one_mul]
    apply d.rise
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hx; rw [← hx] at he; exact hy.1.ne he
    · intro hx; rw [hx] at he; exact hy.2.ne' he
  · rw [d.rise_end.1]; exact d.wa
  · rw [d.rise_end.2]; exact d.wb

def down : d.Arc (-1) := by
  have hs : SurjOn d.x (Icc d.b d.c) (Icc d.lo d.hi) := by
    rw [lo, ← d.closed]
    exact intermediate_value_Icc' d.bc.le d.x_cont.continuousOn
  refine ⟨d.fallTime, by norm_num, continuous_inverse isCompact_Icc d.x_cont.continuousOn
    hs.mapsTo_invFunOn d.falling_anti.injOn.leftInvOn_invFunOn hs.rightInvOn_invFunOn,
    hs.rightInvOn_invFunOn, ?_, ?_, ?_⟩
  · intro y hy
    have ht : d.fallTime y ∈ Icc d.b d.c := hs.mapsTo_invFunOn ⟨hy.1.le,hy.2.le⟩
    have he : d.x (d.fallTime y) = y := hs.rightInvOn_invFunOn ⟨hy.1.le,hy.2.le⟩
    rw [neg_one_mul,neg_pos]
    apply d.fall
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hx; rw [← hx] at he; exact hy.2.ne' he
    · intro hx; rw [hx,d.closed] at he; exact hy.1.ne he
  · rw [d.fall_end.1]; exact d.wc
  · rw [d.fall_end.2]; exact d.wb

theorem Arc.deriv {d : Curve r A F f g} {ε y : ℝ} (z : d.Arc ε) (hy : y ∈ Ioo d.lo d.hi) :
    HasDerivAt z.τ (d.B (z.τ y) * d.w (z.τ y))⁻¹ y := by
  have ht : Icc d.lo d.hi ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  apply HasDerivAt.of_local_left_inverse (z.cont.continuousAt ht) (d.dx (z.τ y))
    (mul_ne_zero (d.hp _).ne' (right_ne_zero_of_mul (z.sign y hy).ne'))
  filter_upwards [ht] with t ht'
  exact z.ordinate t ht'

/-- The fold at the unique zero of the damping coefficient. -/
def H (_ : Curve r A F f g) (y : ℝ) := F A - F y

theorem H_zero : d.H A = 0 := sub_self _
theorem H_deriv {y : ℝ} (hy : r < y) : HasDerivAt d.H (-f y) y :=
  (d.primitive y hy).const_sub (F A)

theorem H_cont : ContinuousOn d.H (Icc d.lo d.hi) :=
  fun _ hy => (d.H_deriv (d.valid.trans_le hy.1)).continuousAt.continuousWithinAt

theorem H_anti : StrictAntiOn d.H (Icc d.lo A) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (d.H_cont.mono (Icc_subset_Icc_right d.above.le))
  rw [interior_Icc]
  intro y hy
  have hr := d.valid.trans hy.1
  rw [(d.H_deriv hr).deriv]
  exact neg_neg_of_pos (d.fp _ hr hy.2)

theorem H_mono : StrictMonoOn d.H (Icc A d.hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (d.H_cont.mono (Icc_subset_Icc_left d.below.le))
  rw [interior_Icc]
  intro y hy
  rw [(d.H_deriv ((d.valid.trans d.below).trans hy.1)).deriv]
  exact neg_pos.mpr (d.fn _ hy.1)

def left := invFunOn d.H (Icc d.lo A)
def right := invFunOn d.H (Icc A d.hi)
theorem left_start : d.left 0 = A := by
  rw [← d.H_zero]
  exact d.H_anti.injOn.leftInvOn_invFunOn ⟨d.below.le,le_rfl⟩
theorem right_start : d.right 0 = A := by
  rw [← d.H_zero]
  exact d.H_mono.injOn.leftInvOn_invFunOn ⟨le_rfl,d.above.le⟩
theorem left_end : d.left (d.H d.lo) = d.lo :=
  d.H_anti.injOn.leftInvOn_invFunOn ⟨le_rfl,d.below.le⟩
theorem right_end : d.right (d.H d.hi) = d.hi :=
  d.H_mono.injOn.leftInvOn_invFunOn ⟨d.above.le,le_rfl⟩

structure Wing (Y : ℝ → ℝ) where
  h : ℝ
  pos : 0 < h
  zero : Y 0 = A
  stop : Y h = d.lo ∨ Y h = d.hi
  cont : ContinuousOn Y (Icc 0 h)
  map : MapsTo Y (Icc 0 h) (Icc d.lo d.hi)
  middle : MapsTo Y (Ioo 0 h) (Ioo d.lo d.hi)
  eq : ∀ t ∈ Icc 0 h, d.H (Y t) = t

def inner : d.Wing d.left := by
  have hc := d.H_cont.mono (Icc_subset_Icc_right d.above.le)
  have hs : SurjOn d.H (Icc d.lo A) (Icc 0 (d.H d.lo)) := by
    rw [← d.H_zero]
    exact intermediate_value_Icc' d.below.le hc
  refine ⟨d.H d.lo, ?_,d.left_start,.inl d.left_end,
    continuous_inverse isCompact_Icc hc hs.mapsTo_invFunOn d.H_anti.injOn.leftInvOn_invFunOn
      hs.rightInvOn_invFunOn,?_,?_,hs.rightInvOn_invFunOn⟩
  · rw [← d.H_zero]
    exact d.H_anti ⟨le_rfl,d.below.le⟩ ⟨d.below.le,le_rfl⟩ d.below
  · intro t ht
    exact Icc_subset_Icc_right d.above.le (hs.mapsTo_invFunOn ht)
  · intro t ht
    have hy : d.left t ∈ Icc d.lo A := hs.mapsTo_invFunOn ⟨ht.1.le,ht.2.le⟩
    have he : d.H (d.left t) = t := hs.rightInvOn_invFunOn ⟨ht.1.le,ht.2.le⟩
    refine ⟨lt_of_le_of_ne hy.1 ?_,hy.2.trans_lt d.above⟩
    intro hx; rw [← hx] at he; exact ht.2.ne' he

def outer : d.Wing d.right := by
  have hc := d.H_cont.mono (Icc_subset_Icc_left d.below.le)
  have hs : SurjOn d.H (Icc A d.hi) (Icc 0 (d.H d.hi)) := by
    rw [← d.H_zero]
    exact intermediate_value_Icc d.above.le hc
  refine ⟨d.H d.hi, ?_,d.right_start,.inr d.right_end,
    continuous_inverse isCompact_Icc hc hs.mapsTo_invFunOn d.H_mono.injOn.leftInvOn_invFunOn
      hs.rightInvOn_invFunOn,?_,?_,hs.rightInvOn_invFunOn⟩
  · rw [← d.H_zero]
    exact d.H_mono ⟨le_rfl,d.above.le⟩ ⟨d.above.le,le_rfl⟩ d.above
  · intro t ht
    exact Icc_subset_Icc_left d.below.le (hs.mapsTo_invFunOn ht)
  · intro t ht
    have hy : d.right t ∈ Icc A d.hi := hs.mapsTo_invFunOn ⟨ht.1.le,ht.2.le⟩
    have he : d.H (d.right t) = t := hs.rightInvOn_invFunOn ⟨ht.1.le,ht.2.le⟩
    refine ⟨d.below.trans_le hy.1, lt_of_le_of_ne hy.2 ?_⟩
    intro hx; rw [hx] at he; exact ht.2.ne' he

namespace Wing
variable {d : Curve r A F f g} {Y : ℝ → ℝ} (u : d.Wing Y)
  {ε : ℝ} (z : d.Arc ε)

theorem away {t : ℝ} (ht : t ∈ Ioc 0 u.h) : Y t ≠ A := by
  intro he
  have h := u.eq t ⟨ht.1.le,ht.2⟩
  rw [he,d.H_zero] at h
  exact ht.1.ne h

theorem nz {t : ℝ} (ht : t ∈ Ioc 0 u.h) : f (Y t) ≠ 0 := by
  rcases (u.away ht).lt_or_gt with hl | hr
  · exact (d.fp _ (d.valid.trans_le (u.map ⟨ht.1.le,ht.2⟩).1) hl).ne'
  · exact (d.fn _ hr).ne

theorem deriv {t : ℝ} (ht : t ∈ Ioo 0 u.h) :
    HasDerivAt Y (-f (Y t))⁻¹ t := by
  have hn : Icc 0 u.h ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  apply HasDerivAt.of_local_left_inverse (u.cont.continuousAt hn)
    (d.H_deriv (d.valid.trans (u.middle ht).1)) (neg_ne_zero.mpr (u.nz ⟨ht.1,ht.2.le⟩))
  filter_upwards [hn] with t' ht' using u.eq t' ht'

def time (_ : d.Wing Y) (z : d.Arc ε) (t : ℝ) := z.τ (Y t)
def speed (t : ℝ) := ε * d.w (u.time z t)
def elapsed (t : ℝ) := ε * (d.J (u.time z t) - d.J (z.τ A))

theorem x_time {t : ℝ} (ht : t ∈ Icc 0 u.h) : d.x (u.time z t) = Y t :=
  z.ordinate _ (u.map ht)

theorem time_cont : ContinuousOn (u.time z) (Icc 0 u.h) := z.cont.comp u.cont u.map

theorem speed_pos {t : ℝ} (ht : Y t ∈ Ioo d.lo d.hi) : 0 < u.speed z t :=
  z.sign _ ht

theorem speed_zero : u.speed z 0 = ε * d.w (z.τ A) := by simp only [speed,time,u.zero]
theorem elapsed_zero : u.elapsed z 0 = 0 := by simp [elapsed,time,u.zero]

theorem speed_stop : u.speed z u.h = 0 := by
  unfold speed time
  rcases u.stop with he | he
  · rw [he,z.bottom,mul_zero]
  · rw [he,z.top,mul_zero]

theorem time_deriv {t : ℝ} (ht : t ∈ Ioo 0 u.h) :
    HasDerivAt (u.time z)
      ((d.B (u.time z t) * d.w (u.time z t))⁻¹ * (-f (Y t))⁻¹) t :=
  (z.deriv (u.middle ht)).comp t (u.deriv ht)

theorem equations {t : ℝ} (ht : t ∈ Ioo 0 u.h) :
    HasDerivAt (fun s => u.speed z s ^ 2 / 2) (ε * u.speed z t - push f g (Y t)) t ∧
      HasDerivAt (u.elapsed z) (1 / u.speed z t) t := by
  have hy := u.x_time z ⟨ht.1.le,ht.2.le⟩
  have hf := u.nz ⟨ht.1,ht.2.le⟩
  have hp := d.hp (u.time z t)
  have hs := (u.speed_pos z (u.middle ht)).ne'
  have heps : ε ≠ 0 := left_ne_zero_of_mul hs
  have hv : d.w (u.time z t) ≠ 0 := right_ne_zero_of_mul hs
  have hd := u.time_deriv z ht
  have hvel := (d.dw _).comp t hd
  have hclock := (d.dj _).comp t hd
  rw [hy] at hvel hclock
  constructor
  · convert! ((hvel.const_mul ε).pow 2).div_const 2 using 1
    simp only [speed,push,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    linear_combination -g (Y t) * z.unit
  · convert! (hclock.sub_const (d.J (z.τ A))).const_mul ε using 1
    unfold speed
    field_simp
    exact z.unit.symm

def leg : Leg 0 u.h ε (push f g ∘ Y) where
  speed := u.speed z
  clock := u.elapsed z
  cont := continuousOn_const.mul (d.w_cont.comp_continuousOn (u.time_cont z))
  ctime := continuousOn_const.mul ((d.J_cont.comp_continuousOn (u.time_cont z)).sub continuousOn_const)
  pos _ ht := u.speed_pos z (u.middle ht)
  energy _ ht := (u.equations z ht).1
  time _ ht := (u.equations z ht).2

def flight : Flight (push f g ∘ Y) where
  h := u.h
  h_pos := u.pos
  p := u.leg d.down
  n := u.leg d.up
  p_zero := u.elapsed_zero d.down
  n_zero := u.elapsed_zero d.up
  p_rest := u.speed_stop d.down
  n_rest := u.speed_stop d.up
  p_pos := u.speed_pos d.down (by rw [u.zero]; exact d.middle)
  n_pos := u.speed_pos d.up (by rw [u.zero]; exact d.middle)
  continuous := by
    have m : MapsTo Y (Ioc 0 u.h) (Ioi r) :=
      fun t ht => d.valid.trans_le (u.map ⟨ht.1.le,ht.2⟩).1
    have c : ContinuousOn Y (Ioc 0 u.h) := u.cont.mono Ioc_subset_Icc_self
    exact (d.cg.comp c m).neg.div (d.cf.comp c m) (fun _ ht => u.nz ht)

theorem common {Z : ℝ → ℝ} (v : d.Wing Z) : u.flight.Match v.flight :=
  ⟨(u.speed_zero d.down).trans (v.speed_zero d.down).symm,
    (u.speed_zero d.up).trans (v.speed_zero d.up).symm⟩

theorem duration :
    u.flight.duration = d.J (d.fallTime A) - d.J (d.fallTime (Y u.h)) +
      d.J (d.riseTime (Y u.h)) - d.J (d.riseTime A) := by
  change (-1) * (d.J (d.fallTime (Y u.h)) - d.J (d.fallTime A)) +
    1 * (d.J (d.riseTime (Y u.h)) - d.J (d.riseTime A)) = _
  ring

end Wing

def paired : Paired r A F f g where
  l := d.left
  n := d.right
  i := d.inner.flight
  e := d.outer.flight
  common := d.inner.common d.outer
  left t ht := by
    have ht' : t ∈ Icc 0 d.inner.h := ⟨ht.1.le,ht.2⟩
    have he := d.inner.eq t ht'
    have hL : d.left t ∈ Icc d.lo A := invFunOn_pos (f := d.H) (s := Icc d.lo A)
      (by
        have hc := d.H_cont.mono (Icc_subset_Icc_right d.above.le)
        apply intermediate_value_Icc' d.below.le hc
        rw [d.H_zero]
        exact ht') |>.1
    exact ⟨d.valid.trans_le hL.1,hL.2.lt_of_ne (d.inner.away ht),by unfold H at he; linarith⟩
  right t ht := by
    have ht' : t ∈ Icc 0 d.outer.h := ⟨ht.1.le,ht.2⟩
    have he := d.outer.eq t ht'
    have hR : d.right t ∈ Icc A d.hi := invFunOn_pos (f := d.H) (s := Icc A d.hi)
      (by
        have hc := d.H_cont.mono (Icc_subset_Icc_left d.below.le)
        apply intermediate_value_Icc d.above.le hc
        rw [d.H_zero]
        exact ht') |>.1
    exact ⟨hR.1.lt_of_ne (d.outer.away ht).symm,by unfold H at he; linarith⟩

theorem paired_duration : d.paired.e.duration - d.paired.i.duration = d.J d.c - d.J d.a := by
  have hl : d.left d.inner.h = d.lo := d.left_end
  have hr : d.right d.outer.h = d.hi := d.right_end
  change d.outer.flight.duration - d.inner.flight.duration = _
  rw [Wing.duration,Wing.duration,hr,hl,d.rise_end.1,d.rise_end.2,d.fall_end.1,d.fall_end.2]
  ring

end Curve

theorem paired_of_arcs {r A s a b c : ℝ} {F f g q x w B J : ℝ → ℝ}
    (h : Comparison r A s F f g q)
    (cf : ContinuousOn f (Ioi r)) (cg : ContinuousOn g (Ioi r))
    (ha : a < b) (hb : b < c) (hc : x c = x a)
    (hl : r < x a) (hm : x a < A) (hn : A < x b)
    (wa : w a = 0) (wb : w b = 0) (wc : w c = 0)
    (up : ∀ t ∈ Ioo a b, 0 < w t) (down : ∀ t ∈ Ioo b c, w t < 0)
    (hp : ∀ t, 0 < B t) (dx : ∀ t, HasDerivAt x (B t * w t) t)
    (dw : ∀ t, HasDerivAt w (B t * (-g (x t) - f (x t) * w t)) t)
    (dj : ∀ t, HasDerivAt J (B t * (-f (x t))) t) :
    ∃ p : Paired r A F f g, p.e.duration - p.i.duration = J c - J a := by
  have fp (y : ℝ) (hy : r < y) (hy' : y < A) : 0 < f y := by
    rw [← h.damp]
    exact h.falling (mem_Ioi.mpr hy) (mem_Ioi.mpr h.root) hy'
  have fn (y : ℝ) (hy : A < y) : f y < 0 := by
    rw [← h.damp]
    exact h.falling (mem_Ioi.mpr h.root) (mem_Ioi.mpr (h.root.trans hy)) hy
  let d : Curve r A F f g := ⟨x,w,B,J,a,b,c,cf,cg,ha,hb,hc,hl,hm,hn,wa,wb,wc,up,down,hp,dx,dw,dj,
    fun y hy => (h.primitive y hy).hasDerivAt,fp,fn⟩
  exact ⟨d.paired,d.paired_duration⟩

variable {c d e : ℝ}

theorem Nine.cf (h : Nine c d e) : ContinuousOn (f9 c d e) (Ioi (c/(1+c))) := by
  intro x hx
  have hp := (h.stripPos hx).2
  unfold f9
  fun_prop (disch := positivity)

theorem Nine.cg (h : Nine c d e) : ContinuousOn (g9 c d e) (Ioi (c/(1+c))) := by
  intro x hx
  have hp := (h.stripPos hx).2
  unfold g9 restoring
  fun_prop (disch := positivity)

theorem Ten.cf (_h : Ten c d e) : ContinuousOn (f10 c e) (Ioi 0) := by
  intro x hx
  have hp : 0 < x := hx
  unfold f10
  fun_prop (disch := positivity)

theorem Ten.cg (_h : Ten c d e) : ContinuousOn (g10 c d e) (Ioi 0) := by
  intro x hx
  have hp : 0 < x := hx
  unfold g10
  fun_prop (disch := positivity)

end
end Chemical.Positive
