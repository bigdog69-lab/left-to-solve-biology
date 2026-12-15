import Table
import Sym

namespace Eleven
open AndNetSaturation
variable {V : Type} {n m : Nat} {P N : V → V → Prop}

theorem labeled_screen (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬AndNetSinks.Fixed P N x) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs)
    (e : Fin n → V) (lab : Labels (rows P N) n m e) :
    Screen n m (fun i j => Anc (rows P N) (e i) (e j)) (fun i j => Adj (rows P N) (e i) (e j)) (fun i j => Delta (rows P N) (e i) (e j)) := by
  classical
  let F := rows P N
  let A := fun i j => Anc F (e i) (e j)
  let G := fun i j => Adj F (e i) (e j)
  let D := fun i j => Delta F (e i) (e j)
  have pin0 := AndNetSinks.clamps_of_minimal d cl mi
  have cz := pin pin0
  have nf := no_fixed bad
  have safe := bridge d cl
  have sep := apart_of_clamps cz nf safe
  have origin (i : Fin n) : ¬Sender F (e i) ↔ i.val < m := by rw [lab.send]; omega
  have incoming (i : Fin n) : ∃ j, D j i := by
    obtain ⟨x,⟨j,eq,h⟩,u⟩ := all_sets d cl bad mi vs full (fun t => t = e i)
      ⟨e i,rfl⟩ (by rintro _ _ rfl rfl; exact sep.noLoop _)
    obtain ⟨q,rfl⟩ := lab.onto x
    exact ⟨q,show Delta F (e q) (e i) from eq ▸ u j eq h⟩
  have gsym (i j : Fin n) (g : G i j) : G j i := Adj.symm g
  refine ⟨?_,?_,?_,gsym,fun i => sep.noLoop (e i),?_,?_,?_,?_,?_,?_,?_,?_,
    incoming,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j a
    obtain ⟨z,_,h⟩ := show Anc F (e i) (e j) from a
    exact ⟨(lab.send i).mp ⟨z,h⟩,lab.dec i j a⟩
  · intro i h
    obtain ⟨s,u,r⟩ := sinks_above pin0 bad vs full ((lab.send i).mpr h)
    obtain ⟨j,rfl⟩ := lab.onto s
    exact ⟨j,(origin j).mp u,r⟩
  · exact fun _ _ _ a b => Up.push (Anc.up b) a
  · exact fun i j a g => sep.noLoop (e j) (Adj.left g (Anc.up a))
  · exact fun _ _ _ a g => Adj.left g (Anc.up a)
  · exact fun _ _ h => .inl h.1
  · exact fun _ _ h u => h.2.1 u.1
  · exact fun _ _ _ h a => h.2.2 _ a
  · exact fun _ _ _ h a u => Delta.backwards h a ⟨Adj.symm u.1,u.2⟩
  · exact fun _ _ _ a h t => t.2.1 (Attack.left h.1 (Anc.up a))
  · intro i h
    obtain ⟨z,hit⟩ := sink_arrow cz nf sep _ ((origin i).mpr h)
    obtain ⟨j,rfl⟩ := lab.onto z
    exact ⟨j,hit⟩
  · exact fun _ _ _ ij jk => no_directed_triangle vs full sep safe ij jk
  · intro i j k ij jk ik u v
    apply two_step vs full cz nf safe ij jk ik
    · intro z
      obtain ⟨p,rfl⟩ := lab.onto z
      exact u p
    · intro z
      obtain ⟨p,rfl⟩ := lab.onto z
      exact v p
  · intro i j k ij jk ki a b c
    apply ki.2
    exact triangle_filter vs full cz nf safe
      (fun ⦃_ _⦄ h => h) (fun ⦃_ _⦄ h => h) (fun ⦃_ _⦄ h => h)
      (forced_check lab ij.1 a) (forced_check lab jk.1 b) (forced_check lab (gsym k i ki.1) c)
      ij.2 jk.2
  · intro T h indep
    let T' := fun z => ∃ i, T i ∧ e i = z
    obtain ⟨i,hi⟩ := h
    have independent : ∀ x y, T' x → T' y → ¬ Adj F x y := by
      rintro x y ⟨i,t,rfl⟩ ⟨j,s,rfl⟩
      exact indep i j t s
    obtain ⟨x,⟨y,⟨j,t,rfl⟩,g⟩,u⟩ := all_sets d cl bad mi vs full T' ⟨e i,i,hi,rfl⟩ independent
    obtain ⟨a,rfl⟩ := lab.onto x
    exact ⟨a,⟨j,t,g⟩,fun z tz bz => bz.2 (u (e z) ⟨z,tz,rfl⟩ (gsym _ _ bz.1))⟩
  · intro i hi
    obtain ⟨s,mis,off,req⟩ := sink_witness vs full cz nf sep _ ((origin i).mpr hi)
    have ri := (req _ off).mpr rfl
    have hot := (enabled_iff mis _).mpr ri
    have ancestor := closure_on (fun _ t => maximal_on mis t) hot
    refine ⟨fun j => s (e j) = true,fun _ _ u v => mis.1 u v,by simp [off],
      fun _ a => ancestor a,fun z h b => b.2 (ri _ h (gsym _ _ b.1)),?_⟩
    intro j ne f
    have z := (Bool.not_eq_true _).mp f
    apply Classical.byContradiction
    intro none
    apply ne
    apply lab.inj
    apply (req _ z).mp
    intro q t g
    obtain ⟨a,rfl⟩ := lab.onto q
    exact Classical.byContradiction (fun miss => none ⟨a,t,Adj.symm g,miss⟩)
  · intro i
    obtain ⟨u,v,su,sv,_,ne,nv,g⟩ :=
      AndNetSinks.away_edge bad pin0 (AndNetSinks.one_minus_of_clean cl) full (e i)
    obtain ⟨a,rfl⟩ := lab.onto u
    obtain ⟨b,rfl⟩ := lab.onto v
    exact ⟨a,b,(origin a).mp (sink_iff.mpr su),(origin b).mp (sink_iff.mpr sv),
      fun h => ne (congrArg e h),fun h => nv (congrArg e h),adj_iff.mpr g⟩
  · exact pullSafe lab (fun t => (auxiliary_preserves vs full sep).2 t (safe t))

end Eleven

namespace Eleven
open AndNetSaturation

theorem lifts {V : Type} {P N : V → V → Prop}
    (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬AndNetSinks.Fixed P N x) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs)
    (e : Fin 9 → V) (lab : Labels (rows P N) 9 3 e) :
    Nonempty NineSAT.Model := by
  classical
  obtain ⟨f,h,lex⟩ := lexmin e lab
  have q := labeled_screen d cl bad mi vs full f h
  let w := fun i : Fin 9 => if u : i.val < 3 then Classical.choose (q.privateSet i u) else fun _ => False
  refine ⟨⟨_,_,_,w,q,lex,?_⟩⟩
  intro i u
  simp only [w,dif_pos u]
  exact Classical.choose_spec (q.privateSet i u)

/-- Reduction to the 9-vertex, three-sink resolution certificate. -/
theorem ten_of_nine (small : Small 5) (impossible : NineSAT.Model → False)
    {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : AndNetSinks.Disjoint P N) (clean : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬ AndNetSinks.Fixed P N x)
    (vs : List V) (allV : ∀ i, i ∈ vs) : 10 ≤ vs.length := by
  refine AndNetSinks.lift_bound ?_ d clean bad vs allV
  intro V inst P N d clean bad mi vs allV
  obtain ⟨n,m,le,lo,hi,e,lab⟩ := canonical small d clean bad mi vs allV
  apply Classical.byContradiction
  intro no
  have nn : n = 9 := by omega
  have mm : m = 3 := by omega
  subst n m
  exact (lifts d clean bad mi vs allV e lab).elim impossible
end Eleven
