import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8968 (r : Model) : Yes (asgn r) (seeds 8968) :=
  moveClause r 8968 (sparseMask 0xa500ab01190480066116201622162416261628) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq84 r) rfl
  let h2 := neg h (eq87 r) rfl
  let h3 := pos h (eq577 r) rfl
  let h4 := neg h (eq818 r) rfl
  let h5 := pos h (eq2923 r) rfl
  let h6 := pos h (eq2924 r) rfl
  let h7 := pos h (eq2925 r) rfl
  let h8 := pos h (eq2926 r) rfl
  let h9 := pos h (eq2927 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8982 (r : Model) : Yes (asgn r) (seeds 8982) :=
  moveClause r 8982 (sparseMask 0xdf00e5011905820679162a162c162e16301632) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq116 r) rfl
  let h3 := pos h (eq706 r) rfl
  let h4 := neg h (eq830 r) rfl
  let h5 := pos h (eq2928 r) rfl
  let h6 := pos h (eq2929 r) rfl
  let h7 := pos h (eq2930 r) rfl
  let h8 := pos h (eq2931 r) rfl
  let h9 := pos h (eq2932 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8997 (r : Model) : Yes (asgn r) (seeds 8997) :=
  moveClause r 8997 (sparseMask 0x3b0119011b06080691163416361638163a) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq31 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq773 r) rfl
  let h4 := neg h (eq842 r) rfl
  let h5 := pos h (eq2933 r) rfl
  let h6 := pos h (eq2934 r) rfl
  let h7 := pos h (eq2935 r) rfl
  let h8 := pos h (eq2936 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9009 (r : Model) : Yes (asgn r) (seeds 9009) :=
  moveClause r 9009 (sparseMask 0x450119011f060e06a7163c163e1640) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq145 r) rfl
  let h3 := pos h (eq776 r) rfl
  let h4 := neg h (eq853 r) rfl
  let h5 := pos h (eq2937 r) rfl
  let h6 := pos h (eq2938 r) rfl
  let h7 := pos h (eq2939 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 7 eb
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9018 (r : Model) : Yes (asgn r) (seeds 9018) :=
  moveClause r 9018 (sparseMask 0x4f01190123061406bb16421644) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq779 r) rfl
  let h4 := neg h (eq863 r) rfl
  let h5 := pos h (eq2940 r) rfl
  let h6 := pos h (eq2941 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact r.q.gir 8 eb
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9025 (r : Model) : Yes (asgn r) (seeds 9025) :=
  moveClause r 9025 (sparseMask 0x5901190127061a06cd1646) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq782 r) rfl
  let h4 := neg h (eq872 r) rfl
  let h5 := pos h (eq2942 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
      · exact r.q.gir 9 eb
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 9 (by decide) hz
      · exact nos r 1 9 (by decide) hz
      · exact nos r 2 9 (by decide) hz
      · exact nos r 3 9 (by decide) hz
      · exact nos r 4 9 (by decide) hz
      · exact nos r 5 9 (by decide) hz
      · exact nos r 6 9 (by decide) hz
      · exact nos r 7 9 (by decide) hz
      · exact nos r 8 9 (by decide) hz
      · exact nos r 9 9 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9029 (r : Model) : Yes (asgn r) (seeds 9029) :=
  moveClause r 9029 (sparseMask 0x630119012b062006db) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq51 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq785 r) rfl
  let h4 := neg h (eq879 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
      · exact (h4).1 ⟨hz,eb⟩
      · exact r.q.gir 10 eb
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 10 (by decide) hz
      · exact nos r 1 10 (by decide) hz
      · exact nos r 2 10 (by decide) hz
      · exact nos r 3 10 (by decide) hz
      · exact nos r 4 10 (by decide) hz
      · exact nos r 5 10 (by decide) hz
      · exact nos r 6 10 (by decide) hz
      · exact nos r 7 10 (by decide) hz
      · exact nos r 8 10 (by decide) hz
      · exact nos r 9 10 (by decide) hz
      · exact nos r 10 10 (by decide) hz

theorem seed9044 (r : Model) : Yes (asgn r) (seeds 9044) :=
  moveClause r 9044 (sparseMask 0x5002f011a026906051648164a164c164e1650) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq4 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq142 r) rfl
  let h4 := neg h (eq772 r) rfl
  let h5 := pos h (eq2943 r) rfl
  let h6 := pos h (eq2944 r) rfl
  let h7 := pos h (eq2945 r) rfl
  let h8 := pos h (eq2946 r) rfl
  let h9 := pos h (eq2947 r) rfl
  by
    refine h3 (r.q.shortcut 5 1 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9062 (r : Model) : Yes (asgn r) (seeds 9062) :=
  moveClause r 9062 (sparseMask 0x7102030269037806491652165416561658165a) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq259 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := pos h (eq445 r) rfl
  let h4 := neg h (eq806 r) rfl
  let h5 := pos h (eq2948 r) rfl
  let h6 := pos h (eq2949 r) rfl
  let h7 := pos h (eq2950 r) rfl
  let h8 := pos h (eq2951 r) rfl
  let h9 := pos h (eq2952 r) rfl
  by
    refine h3 (r.q.shortcut 5 1 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9081 (r : Model) : Yes (asgn r) (seeds 9081) :=
  moveClause r 9081 (sparseMask 0xab0225026904800661165c165e166016621664) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq87 r) rfl
  let h3 := pos h (eq577 r) rfl
  let h4 := neg h (eq818 r) rfl
  let h5 := pos h (eq2953 r) rfl
  let h6 := pos h (eq2954 r) rfl
  let h7 := pos h (eq2955 r) rfl
  let h8 := pos h (eq2956 r) rfl
  let h9 := pos h (eq2957 r) rfl
  by
    refine h3 (r.q.shortcut 5 1 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9092 (r : Model) : Yes (asgn r) (seeds 9092) :=
  moveClause r 9092 (sparseMask 0xe5024702690582067916661668166a166c166e) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq116 r) rfl
  let h3 := pos h (eq706 r) rfl
  let h4 := neg h (eq830 r) rfl
  let h5 := pos h (eq2958 r) rfl
  let h6 := pos h (eq2959 r) rfl
  let h7 := pos h (eq2960 r) rfl
  let h8 := pos h (eq2961 r) rfl
  let h9 := pos h (eq2962 r) rfl
  by
    refine h3 (r.q.shortcut 5 1 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9108 (r : Model) : Yes (asgn r) (seeds 9108) :=
  moveClause r 9108 (sparseMask 0x11b01e30269060806911670167216741676) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq773 r) rfl
  let h4 := neg h (eq842 r) rfl
  let h5 := pos h (eq2963 r) rfl
  let h6 := pos h (eq2964 r) rfl
  let h7 := pos h (eq2965 r) rfl
  let h8 := pos h (eq2966 r) rfl
  by
    refine h3 (r.q.shortcut 5 1 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

end ElevenFiveSAT
