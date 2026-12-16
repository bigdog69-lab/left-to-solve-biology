import Std

/-!
Delayed paths on the honeycomb in adjusted coordinates, for the C-row argument.
Heights, coordinates and turn numbers use signed integers. A site is (X,Y,Z).
The fire dynamics here enter through local predecessor and spread rules and
row bounds. The final injection is conditional on these rules, the run and
the available time. No assumption of disjointness of paths is needed.
-/

namespace Honeycomb.Paths

abbrev Site := Int × Int × Int

def X (q : Site) := q.1
def Y (q : Site) := q.2.1
def Z (q : Site) := q.2.2
def parity (q : Site) := X q + Y q + Z q
def A (q : Site) := 2 * X q - parity q
def C (q : Site) := 2 * Z q - parity q
def D (q : Site) := - A q

/-- Allowed honeycomb edges in the adjusted coordinates. -/
def Edge (p q : Site) : Prop :=
  (parity p = 0 ∧
    (q = (X p + 1, Y p, Z p) ∨ q = (X p, Y p + 1, Z p) ∨ q = (X p, Y p, Z p + 1))) ∨
  (parity p = 1 ∧
    (q = (X p - 1, Y p, Z p) ∨ q = (X p, Y p - 1, Z p) ∨ q = (X p, Y p, Z p - 1)))

/-- An edge gaining one unit of C cannot increase X. If the child is odd,
its parent has parity zero and the step is the positive Z step. -/
theorem edge_bounds {p q : Site} (e : Edge p q) :
    C q ≤ C p + 1 ∧
    (C q = C p + 1 → X q ≤ X p ∧ (C q % 2 = 1 → 2 * X q = A p)) := by
  rcases e with ⟨h,rfl|rfl|rfl⟩ | ⟨h,rfl|rfl|rfl⟩ <;>
    simp only [C, A, parity, X, Y, Z] at * <;> omega

/-- Starting at a splitting site (x,1-x-m,m), take j pairs of steps
in directions -Y,+X, followed by pairs in directions -Y,+Z.
The argument n counts steps elapsed, so n = 0 gives the starting site. -/
def route (x m j n : Int) : Site :=
  (x + min j (n / 2), 1 - x - m - (n + 1) / 2, m + max 0 (n / 2 - j))

theorem route_edge (x m j n : Int) : Edge (route x m j n) (route x m j (n+1)) := by
  simp only [Edge, parity, route, X, Y, Z, Prod.mk.injEq]
  by_cases h : n % 2 = 0
  · right; exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
  · left
    refine ⟨by omega, ?_⟩
    by_cases h : n / 2 < j
    · left; omega
    · right; right; omega

theorem route_start {x m j : Int} (hj : 0 ≤ j) :
    route x m j 0 = (x, 1 - x - m, m) := by
  simp only [route, Prod.mk.injEq]
  omega

theorem route_first {x m j : Int} (hj : 0 ≤ j) :
    route x m j 1 = (x, -x - m, m) := by
  simp only [route, Prod.mk.injEq]
  omega

/-- The first segment stays at Z = m. Above that level the route stays
at X = x+j. This describes the whole path, independently of its clock. -/
theorem route_shape {x m j n : Int} (hj : 1 ≤ j) (hn : 0 ≤ n) :
    x ≤ X (route x m j n) ∧ X (route x m j n) ≤ x+j ∧
    m ≤ Z (route x m j n) ∧
    (m < Z (route x m j n) → X (route x m j n) = x+j) ∧
    (2 ≤ n → x < X (route x m j n)) ∧
    (1 ≤ n → Y (route x m j n) < 1 - x - m) := by
  simp only [route, X, Y, Z]
  omega

/-- This compares arbitrary elapsed times, including visits on different turns. -/
theorem route_disjoint {x m j n y w k t : Int}
    (hm : m < w) (hx : y ≤ x) (hk : 1 ≤ k) (hj : k < j)
    (hn : 0 ≤ n) (ht : 0 ≤ t) : route x m j n ≠ route y w k t := by
  obtain ⟨_, _, _, right, _⟩ :=
    route_shape (x := x) (m := m) (j := j) (Int.le_trans hk (Int.le_of_lt hj)) hn
  obtain ⟨_, cap, low, _⟩ := route_shape (x := y) (m := w) hk ht
  intro eq
  rw [eq] at right
  omega

/-- The walk covers exactly the height gap d after its 2j-step detour. -/
theorem route_heights {x m j n d : Int} (hd : 1 ≤ d) (stop : n ≤ d + 2*j) :
    2*m - 1 ≤ C (route x m j n) ∧ C (route x m j n) ≤ 2*m - 1 + d ∧
    (C (route x m j n) = 2*m - 1 → Z (route x m j n) = m) ∧
    (n = d + 2*j → C (route x m j n) = 2*m - 1 + d) := by
  simp only [C, parity, route, X, Y, Z]
  omega

/-- Rank j is one-based, with smaller ranks belonging to later splits.
The parity condition and strict order alone give the spacing estimate. -/
theorem rank_bound {L : Nat} {u : Fin L → Int} {i c : Int}
    (order : ∀ a b, a.val < b.val → u b < u a)
    (odd : ∀ a, (c + u a - i) % 2 = 1)
    (before : ∀ a, u a < i) (a : Fin L) :
    2 * ((a.val : Int) + 1) ≤ i - u a + 1 := by
  obtain ⟨n,hn⟩ := a
  induction n with
  | zero => have := before ⟨0,hn⟩; simp only at *; omega
  | succ n ih =>
    have h : n < L := by omega
    have hu := order ⟨n,h⟩ ⟨n+1,hn⟩ (Nat.lt_succ_self n)
    have h₁ := odd ⟨n,h⟩
    have h₂ := odd ⟨n+1,hn⟩
    have := ih h
    simp only at *
    omega

/-- Local facts about the run. The C maximum on [l-1,i] is Ci+v-i,
and earlier burns have height at most that of turn l-1. The A bound
on [l,i) reflects its final stall at i. "burn q v" means burned by v,
whereas "due q v" means first exposed as a guard at v. -/
structure Run where
  l : Int
  r : Int
  i : Int
  T : Int
  Ai : Int
  Ci : Int
  CT : Int
  yD : Int
  x : Int → Int
  burn : Site → Int → Prop
  due : Site → Int → Prop
  restart : l ≤ r ∧ r ≤ l+1
  horizon : i ≤ T ∧ Ci ≤ CT
  grow : ∀ {q v w}, burn q v → v ≤ w → burn q w
  pred : ∀ {q v}, l ≤ v → burn q v → ¬ burn q (v-1) →
    ∃ p, burn p (v-1) ∧ Edge p q
  threat : ∀ {q v}, due q v → ∃ p, burn p (v-1) ∧ Edge p q
  spread : ∀ {p q v}, burn p v → Edge p q →
    burn q (v+1) ∨ ∃ w, w ≤ v+1 ∧ due q w
  capC : ∀ {q v}, burn q v → C q ≤ Ci + max (l-1) v - i
  capA : ∀ {q v}, l ≤ v → v < i → burn q v → A q ≤ Ai + v - i + 1
  capD : ∀ {q v}, l ≤ v → v ≤ i → burn q v → D q ≤ Ci + v - i + 2*yD
  row : ∀ v, l ≤ v → v ≤ i →
    (∃ q, burn q v ∧ C q = Ci + v - i ∧ X q = x v) ∧
      ∀ q, burn q v → C q = Ci + v - i → X q ≤ x v

namespace Run

variable (b : Run)

/-- Linear C height during the run. -/
def c (u : Int) := b.Ci + u - b.i
def m (u : Int) := (b.c u + 1) / 2
def deadline := b.T - (b.CT + 1 - b.Ci)

def P (q : Site) : Prop :=
  Y q < b.yD ∧ X q ≤ (b.Ai + 1)/2 ∧ 2 * Z q ≥ b.c b.r + 1

/-- Useful splitting turns after the restart, excluding the restart itself. -/
structure Useful (u : Int) : Prop where
  afterRestart : b.l < u
  beforeEnd : u < b.i
  split : b.c u % 2 = 1
  child : b.burn (b.x u, -b.x u - b.m u, b.m u) (u+1)
  clear : ∀ q, Z q = b.m u → b.x u < X q → ¬ b.due q u

def path (u j n : Int) := route (b.x u) (b.m u) j n

/-- Each site on an advancing row beyond the restart has a parent
on the previous row. -/
theorem row_pred {v : Int} {q : Site} (lo : b.l < v)
    (fire : b.burn q v) (top : C q = b.c v) :
    ∃ p, b.burn p (v-1) ∧ C p = b.c (v-1) ∧ Edge p q := by
  have old : ¬ b.burn q (v-1) := by
    intro was
    have := b.capC was
    unfold c at top
    omega
  obtain ⟨p,hp,e⟩ := b.pred (by omega) fire old
  have cap := b.capC hp
  have lim := (edge_bounds e).1
  refine ⟨p,hp,?_,e⟩
  unfold c at *
  omega

theorem step_x {v : Int} (lo : b.l < v) (hi : v ≤ b.i) :
    b.x v ≤ b.x (v-1) := by
  obtain ⟨q,hq,hc,hx⟩ := (b.row v (by omega) hi).1
  obtain ⟨p,hp,hc',e⟩ := b.row_pred lo hq hc
  have bound := (b.row (v-1) (by omega) (by omega)).2 p hp hc'
  have eq : C q = C p + 1 := by unfold c at hc'; omega
  have := ((edge_bounds e).2 eq).1
  omega

/-- C-forward steps never move to the right. -/
theorem x_anti {u v : Int} (lo : b.l ≤ u) (ord : u ≤ v) (hi : v ≤ b.i) :
    b.x v ≤ b.x u := by
  suffices h : ∀ n : Nat, ∀ t : Int, t = u + n → t ≤ b.i → b.x t ≤ b.x u by
    exact h (v-u).toNat v (by omega) hi
  intro n
  induction n with
  | zero =>
    intro t ht _
    rw [show t = u by omega]
    exact Int.le_refl _
  | succ n ih =>
    intro t ht hit
    exact Int.le_trans (b.step_x (by omega) hit) (ih (t-1) (by omega) (by omega))

/-- The top C site at an odd splitting turn arrived by a positive Z step.
The parent's A height bounds twice the child's X. -/
theorem split_x {u : Int} (h : b.Useful u) :
    2 * b.x u ≤ b.Ai + u - b.i := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  obtain ⟨q,hq,hc,hx⟩ := (b.row u (by omega) (by omega)).1
  obtain ⟨p,hp,hc',e⟩ := b.row_pred lo hq hc
  have bound := b.capA (by omega) (by omega) hp
  have eq : C q = C p + 1 := by unfold c at hc'; omega
  have odd : C q % 2 = 1 := by rw [hc]; exact h.split
  have := ((edge_bounds e).2 eq).2 odd
  omega

theorem split_y {u : Int} (h : b.Useful u) :
    1 - b.x u - b.m u ≤ b.yD := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  have odd := h.split
  obtain ⟨q,hq,hc,hx⟩ := (b.row u (by omega) (by omega)).1
  have bound := b.capD (by omega) (by omega) hq
  have e := b.row_pred lo hq hc
  obtain ⟨p,_,hc',edge⟩ := e
  have hp : parity q = 1 := by
    unfold c at odd
    rcases edge with ⟨_,rfl|rfl|rfl⟩ | ⟨_,rfl|rfl|rfl⟩ <;>
      simp only [parity, C, X, Y, Z] at * <;> omega
  unfold m c D A C at *
  omega

/-- Every visited site after the start, including the first child, stays
in the strip P. The only rank restriction needed is the spacing bound. -/
theorem path_mem {u j n : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i - u + 1) (hn : 1 ≤ n) : b.P (b.path u j n) := by
  have lo := h.afterRestart
  have range := b.restart
  have odd := h.split
  have y := b.split_y h
  have x := b.split_x h
  obtain ⟨_,hX,hZ,_,_,hY⟩ :=
    route_shape (x := b.x u) (m := b.m u) (n := n) hj (by omega)
  have y' := hY hn
  unfold P path
  unfold m c at *
  omega

/-- On the physical path, not just at the scheduled arrival times, C
stays between the two promised heights. -/
theorem path_range {u j n : Int} (h : b.Useful u) (stop : n ≤ b.i-u+2*j) :
    b.c u ≤ C (b.path u j n) ∧ C (b.path u j n) ≤ b.Ci ∧
    (C (b.path u j n) = b.c u → Z (b.path u j n) = b.m u) ∧
    (n = b.i-u+2*j → C (b.path u j n) = b.Ci) := by
  have hi := h.beforeEnd
  have split := h.split
  have eq : 2 * b.m u - 1 = b.c u := by unfold m; omega
  have bound := route_heights (m := b.m u) (x := b.x u) (by omega) stop
  rw [eq, show b.c u + (b.i-u) = b.Ci by unfold c; omega] at bound
  exact bound

theorem path_right {u j n : Int} (hj : 1 ≤ j) (hn : 2 ≤ n) :
    b.x u < X (b.path u j n) :=
  (route_shape (x := b.x u) (m := b.m u) (n := n) hj (by omega)).2.2.2.2.1 hn

/-- Ordinary guards arising from the early C steps have this property. -/
def G₀ (q : Site) : Prop :=
  ∃ v, b.r < v ∧ v ≤ b.i ∧ b.due q v ∧ C q = b.c v

/-- Extra guards avoid G₀ by definition. The height bound separates them
from all later-layer guards, which have strictly greater C than Ci. -/
def G₂ (q : Site) : Prop :=
  b.P q ∧ C q ≤ b.Ci ∧ (∃ v, b.r < v ∧ v ≤ b.T ∧ b.due q v) ∧ ¬ b.G₀ q

def S (q : Site) : Prop := b.P q ∧ C q = b.Ci ∧ b.burn q b.deadline
def V (q : Site) : Prop := b.P q ∧ C q = b.Ci ∧ b.burn q b.i

/-- A guard on or above the starting height was not due before the split.
This uses the C bound through the turn preceding the restart. -/
theorem due_lower {u v : Int} {q : Site} (h : b.Useful u) (high : b.c u ≤ C q)
    (guard : b.due q v) : u ≤ v := by
  have lo := h.afterRestart
  obtain ⟨p,hp,e⟩ := b.threat guard
  have cap := b.capC hp
  have step := (edge_bounds e).1
  unfold c at high
  omega

/-- No path site after the first child can be an ordinary guard.
At the split itself, use the clear endpoint. Later, the parent would be
on a C row whose largest X is already too small. -/
theorem avoid_ordinary {u j n : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (hn : 2 ≤ n) (stop : n ≤ b.i-u+2*j) : ¬ b.G₀ (b.path u j n) := by
  rintro ⟨v,_,hi,guard,top⟩
  have lo := h.afterRestart
  obtain ⟨low,_,atStart,_⟩ := b.path_range h stop
  have right := b.path_right (u := u) hj hn
  have bound := b.due_lower h low guard
  by_cases eq : u = v
  · subst v
    exact h.clear _ (atStart top) right guard
  obtain ⟨p,hp,e⟩ := b.threat guard
  have cap := b.capC hp
  have step := (edge_bounds e).1
  have pre : C p = b.c (v-1) := by unfold c at *; omega
  have inc : C (b.path u j n) = C p + 1 := by unfold c at *; omega
  have parent := ((edge_bounds e).2 inc).1
  have rowX := (b.row (v-1) (by omega) (by omega)).2 p hp pre
  have anti := b.x_anti (u := u) (v := v-1) (by omega) (by omega) (by omega)
  omega

/-- At any later step a guard reached by its scheduled time is available
as an extra guard, even if it was placed before the split. -/
theorem guard_extra {u j n v : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline)
    (hn : 2 ≤ n) (stop : n ≤ b.i-u+2*j)
    (guard : b.due (b.path u j n) v) (byThen : v ≤ u+n) :
    b.G₂ (b.path u j n) := by
  obtain ⟨low,cap,atStart,_⟩ := b.path_range h stop
  have lower := b.due_lower h low guard
  have lo := h.afterRestart
  have restart := b.restart
  have horizon := b.horizon
  have strict : u < v := by
    by_cases eq : u = v
    · subst v
      obtain ⟨p,hp,e⟩ := b.threat guard
      have cap := b.capC hp
      have step := (edge_bounds e).1
      have eq : C (b.path u j n) = b.c u := by unfold c at *; omega
      exact False.elim (h.clear _ (atStart eq) (b.path_right hj hn) guard)
    omega
  refine ⟨b.path_mem h hj rank (by omega),cap,⟨v,by omega,?_,guard⟩,
    b.avoid_ordinary h hj hn stop⟩
  unfold deadline at clock
  omega

/-- If a path is unblocked then its endpoint is a new burn in S. -/
theorem endpoint_extra {u j : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline)
    (burning : b.burn (b.path u j (b.i-u+2*j)) (b.i+2*j)) :
    b.S (b.path u j (b.i-u+2*j)) ∧ ¬ b.V (b.path u j (b.i-u+2*j)) := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  have top := (b.path_range (j := j) h (Int.le_refl (b.i-u+2*j))).2.2.2 rfl
  refine ⟨⟨b.path_mem h hj rank (by omega),top,b.grow burning clock⟩,?_⟩
  rintro ⟨_,_,old⟩
  have right := b.path_right (u := u) (n := b.i-u+2*j) hj (by omega)
  have cap := (b.row b.i (by omega) (Int.le_refl _)).2 _ old (by omega)
  have anti := b.x_anti (u := u) (v := b.i) (by omega) (by omega) (by omega)
  omega

/-- One useful split supplies a guard or an extra endpoint on the path.
After the first child, spread follows the actual edges. A guard exposed
earlier than its scheduled encounter is counted using its actual due time. -/
theorem path_witness {u j : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline) :
    ∃ n : Int, 1 ≤ n ∧ n ≤ b.i-u+2*j ∧
      (b.G₂ (b.path u j n) ∨ b.S (b.path u j n) ∧ ¬ b.V (b.path u j n)) := by
  by_cases hit : ∃ n : Int, 2 ≤ n ∧ n ≤ b.i-u+2*j ∧ b.G₂ (b.path u j n)
  · obtain ⟨n,hn,stop,guard⟩ := hit
    exact ⟨n,by omega,stop,Or.inl guard⟩
  have through : ∀ n : Nat, ∀ k : Int, k = n+1 → k ≤ b.i-u+2*j →
      b.burn (b.path u j k) (u+k) := by
    intro n
    induction n with
    | zero =>
      intro k hk _
      rw [show k = 1 by omega, path, route_first (by omega)]
      exact h.child
    | succ n ih =>
      intro k hk stop
      have fire := ih (k-1) (by omega) (by omega)
      have e := route_edge (b.x u) (b.m u) j (k-1)
      rw [show k-1+1 = k by omega] at e
      have next := b.spread fire e
      rw [show u+(k-1)+1 = u+k by omega] at next
      rcases next with hq | ⟨v,byThen,guard⟩
      · exact hq
      · exact False.elim (hit ⟨k,by omega,stop,
          b.guard_extra h hj rank clock (by omega) stop guard byThen⟩)
  have hi := h.beforeEnd
  have fire := through (b.i-u+2*j-1).toNat (b.i-u+2*j) (by omega) (by omega)
  rw [show u+(b.i-u+2*j) = b.i+2*j by omega] at fire
  exact ⟨_,by omega,Int.le_refl _,Or.inr (b.endpoint_extra h hj rank clock fire)⟩

/-- An earlier useful split has smaller initial Z, starts weakly farther
right, and receives strictly larger rank. -/
theorem disjoint_paths {u v j k n t : Int} (hu : b.Useful u) (hv : b.Useful v)
    (order : u < v) (hk : 1 ≤ k) (hj : k < j) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    b.path u j n ≠ b.path v k t := by
  have lo := hu.afterRestart
  have hi := hv.beforeEnd
  have cu := hu.split
  have cv := hv.split
  have hm : b.m u < b.m v := by unfold m c at *; omega
  exact route_disjoint hm (b.x_anti (by omega) (Int.le_of_lt order) (by omega)) hk hj hn ht

/-- A list of L useful splits in reverse chronological order produces
L distinct charges. The deadline premise is the output of the stall
calculation. There is no bound on L or on the length of any path. -/
theorem path_injection {L : Nat} {u : Fin L → Int}
    (useful : ∀ a, b.Useful (u a))
    (order : ∀ a d, a.val < d.val → u d < u a)
    (clock : ∀ j : Int, 1 ≤ j → j ≤ L → b.i + 2*j ≤ b.deadline) :
    ∃ f : Fin L → Site, (∀ a, b.G₂ (f a) ∨ b.S (f a) ∧ ¬ b.V (f a)) ∧
      Function.Injective f := by
  let j (a : Fin L) := (a.val : Int) + 1
  have witness (a : Fin L) := b.path_witness (useful a) (j := j a)
    (by unfold j; omega)
    (rank_bound (i := b.i) (c := b.Ci) order
      (fun d => (useful d).split) (fun d => (useful d).beforeEnd) a)
    (clock (j a) (by unfold j; omega) (by unfold j; omega))
  let n (a : Fin L) := Classical.choose (witness a)
  have lower (a : Fin L) : 0 ≤ n a :=
    Int.le_trans (by decide : (0 : Int) ≤ 1) (Classical.choose_spec (witness a)).1
  let f (a : Fin L) := b.path (u a) (j a) (n a)
  have distinct (a d : Fin L) (lt : a.val < d.val) : f d ≠ f a :=
    b.disjoint_paths (useful d) (useful a) (order a d lt)
      (by unfold j; omega) (by unfold j; omega) (lower d) (lower a)
  refine ⟨f,fun a => (Classical.choose_spec (witness a)).2.2,?_⟩
  intro a d eq
  apply Fin.ext
  have ad : ¬ a.val < d.val := fun lt => distinct a d lt eq.symm
  have da : ¬ d.val < a.val := fun lt => distinct d a lt eq
  omega

end Run

#print axioms route_edge
#print axioms route_disjoint
#print axioms route_heights
#print axioms rank_bound
#print axioms Run.path_mem
#print axioms Run.guard_extra
#print axioms Run.endpoint_extra
#print axioms Run.path_injection

end Honeycomb.Paths
