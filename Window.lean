import Contract
import Before
import Tail
import Decay
import Mass
import Height
import PostMass

/-! From the last rising-arc estimates of U3 through U6. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
open Function Set MeasureTheory

/-- Numerical information on the last ascent into the crest, in fast time. -/
structure Ascent (h : ℝ) (u v w : Path) : Prop where
  low : ∃ t, w t ≤ 5/100
  height : 35/100 ≤ u 0
  speed : 655/1000 ≤ v 0 - h
  crossing : ∃ σ : ℝ, σ ≤ 0 ∧ w σ = 1/10 ∧
    ∀ t ∈ Icc σ 0, w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ v t-h*w t

theorem FastCycle.estimates {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w)
    (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11) (rise : Ascent h u v w) :
    111/100+95/100*(h+a) ≤ h*T*a ∧
    ∃ s r : ℝ, s ≤ r ∧ r ≤ s+T ∧ High.MomentData u s r ∧
      ∀ t ∈ Icc r (s+T), u t ≤ h^3/100 := by
  obtain ⟨σ,hs,hσ,hr⟩ := rise.crossing
  have hu := fun t => (z.pos t).1
  have hw := fun t => (z.pos t).2.2
  have hv := fun t => (z.pos t).2.1.le
  have eqs := fun t => And.intro (z.du t) (And.intro (z.dv t) (z.dw t))
  have pos := fun t => And.intro (hu t).le (And.intro (hv t) (hw t).le)
  obtain ⟨uc,_,hs2,hs4⟩ := High.height hh ha hal z.posT z.pu z.pv z.pw hu hw
    z.du z.dv z.dw hs z.w0 hσ hr
  have vc : 655/1000 ≤ v 0 := by linarith only [rise.speed,hh]
  have post := High.post z hh ha rise.speed rise.height uc (after hh ha hal eqs pos vc z.w0)
  have total := z.total hh ha rise.low (after hh ha hal eqs pos vc z.w0) post
  let s := σ - (13/10)/h
  let r := (11/10)/h
  have s2 : s ≤ -2 - (13/10)/h := by unfold s; linarith only [hs2]
  have start : s ≤ -(3/2) := by linarith only [s2,show 0 < (13/10)/h by positivity]
  have finish : 4 ≤ r := (le_div_iff₀ hh).mpr (by linarith only [ha,hal])
  have ht : 12 < h*T := by
    have h := mul_le_mul_of_nonneg_left hal (mul_pos hh z.posT).le
    linarith only [h,total,hh,ha]
  have hrs : r ≤ s+T := by
    change (11/10)/h ≤ σ - (13/10)/h + T
    rw [sub_add_eq_add_sub,le_sub_iff_add_le,← add_div,div_le_iff₀ hh]
    linarith only [ht,mul_le_mul_of_nonneg_right hs4 hh.le,ha,hal]
  obtain ⟨center,late⟩ := pulse_decay hh ha hal (show r = (11/10)/h from rfl) eqs pos uc vc z.w0
  have d : High.MomentData u s r :=
    ⟨continuous_iff_continuousAt.mpr fun t => (z.du t).continuousAt, start, finish,
      High.before hh hs le_rfl hu hv z.du z.dw uc z.w0 hσ hr, center, late⟩
  exact ⟨total,s,r,by linarith only [start,finish],hrs,d,
    d.tail hh (ha.trans hal) s2 le_rfl (z.pu s) z.single⟩

theorem Minors.stable {T : ℝ} {v w : Path} {b m ρ : ℝ} {X : Path}
    (f : Minors b T ρ X) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hm : 11*(1-b) ≤ m) (hx : ∀ t, 0 < X t)
    (z : FastCycle ((1-b)/m) (b/m) (m*T) (fun t => b*(1-b)*X (t/m)/m^3) v w)
    (rise : Ascent (b/m) (fun t => b*(1-b)*X (t/m)/m^3) v w) : ρ < 1 := by
  have ho : b ≤ 1-b := by linarith only [hb']
  have hc := hb.trans_le ho
  have hm0 : 0 < m := by linarith only [hc,hm]
  have hh := div_pos hb hm0
  have ha := div_le_div_of_nonneg_right ho hm0.le
  have hal : (1-b)/m ≤ 1/11 := (div_le_iff₀ hm0).mpr (by linarith only [hm])
  obtain ⟨lower,s,r,hs,hr,d,tail⟩ := z.estimates hh ha hal rise
  obtain ⟨l,n,p,pos,eqs,init,back⟩ := f.shift hm0 hb ho hx s
  have aux : (1+b/(1-b))/(m/(1-b)) = b/m+(1-b)/m := by
    field_simp
    ring
  let data : PulseData (m/(1-b)) (b/(1-b)) ρ := {
    A := b/m*(m*T)*((1-b)/m)
    a := (1-b)/m
    h := b/m
    d := (1-b)/m-9/10*(b/m)
    s := s
    r := r
    T := m*T
    u := fun t => b*(1-b)*X (t/m)/m^3
    l := l
    n := n
    p := p
    ha := by rw [one_div,inv_div]
    hh := by field_simp
    hd := rfl
    time := by field_simp
    hsr := hs
    hrs := hr
    hu := d.cont
    pos := pos
    eqs := eqs
    init := init
    back := back
    lower := by rw [mul_div_assoc (95/100:ℝ),aux]; exact lower
    area := z.portion hs hr
    wm := d.minus.le
    wp := d.plus.le
    tail := tail }
  exact data.stable ((le_div_iff₀ hc).mpr hm) (div_pos hb hc)
    ((div_le_iff₀ hc).mpr (by linarith only [hb']))

#print axioms FastCycle.estimates
#print axioms Minors.stable
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
