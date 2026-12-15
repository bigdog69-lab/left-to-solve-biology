import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8805 (r : Model) : Yes (asgn r) (seeds 8805) :=
  moveClause r 8805 (sparseMask 0x249024c025602c5051f053915a815aa15ac15ae15b0) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq294 r) rfl
  let h3 := pos h (eq295 r) rfl
  let h4 := neg h (eq670 r) rfl
  let h5 := pos h (eq2858 r) rfl
  let h6 := pos h (eq2859 r) rfl
  let h7 := pos h (eq2860 r) rfl
  let h8 := pos h (eq2861 r) rfl
  let h9 := pos h (eq300 r) rfl
  let h10 := pos h (eq2862 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8815 (r : Model) : Yes (asgn r) (seeds 8815) :=
  moveClause r 8815 (sparseMask 0x357035a036403d3051f055515b215b415b615b815ba) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq430 r) rfl
  let h4 := neg h (eq684 r) rfl
  let h5 := pos h (eq2863 r) rfl
  let h6 := pos h (eq2864 r) rfl
  let h7 := pos h (eq2865 r) rfl
  let h8 := pos h (eq2866 r) rfl
  let h9 := pos h (eq435 r) rfl
  let h10 := pos h (eq2867 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8824 (r : Model) : Yes (asgn r) (seeds 8824) :=
  moveClause r 8824 (sparseMask 0x45f0462046c04db051f057115bc15be15c015c215c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq561 r) rfl
  let h3 := pos h (eq562 r) rfl
  let h4 := neg h (eq698 r) rfl
  let h5 := pos h (eq2868 r) rfl
  let h6 := pos h (eq2869 r) rfl
  let h7 := pos h (eq2870 r) rfl
  let h8 := pos h (eq2871 r) rfl
  let h9 := pos h (eq567 r) rfl
  let h10 := pos h (eq2872 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8831 (r : Model) : Yes (asgn r) (seeds 8831) :=
  moveClause r 8831 (sparseMask 0xe50508051f058d067606c315c615c815ca15cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq116 r) rfl
  let h3 := pos h (eq645 r) rfl
  let h4 := neg h (eq712 r) rfl
  let h5 := pos h (eq2873 r) rfl
  let h6 := pos h (eq2874 r) rfl
  let h7 := pos h (eq2875 r) rfl
  let h8 := pos h (eq828 r) rfl
  let h9 := pos h (eq2876 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact r.q.gir 5 eb
      · exact (h4).2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed8841 (r : Model) : Yes (asgn r) (seeds 8841) :=
  moveClause r 8841 (sparseMask 0xe9050e051f05a7074c079315ce15d015d2) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq648 r) rfl
  let h4 := neg h (eq725 r) rfl
  let h5 := pos h (eq2877 r) rfl
  let h6 := pos h (eq2878 r) rfl
  let h7 := pos h (eq935 r) rfl
  let h8 := pos h (eq2879 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed8848 (r : Model) : Yes (asgn r) (seeds 8848) :=
  moveClause r 8848 (sparseMask 0xed0514051f05bf080c084d15d415d6) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq120 r) rfl
  let h3 := pos h (eq651 r) rfl
  let h4 := neg h (eq737 r) rfl
  let h5 := pos h (eq2880 r) rfl
  let h6 := pos h (eq1031 r) rfl
  let h7 := pos h (eq2881 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed8853 (r : Model) : Yes (asgn r) (seeds 8853) :=
  moveClause r 8853 (sparseMask 0xf1051a051f05d508b608f115d8) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq654 r) rfl
  let h4 := neg h (eq748 r) rfl
  let h5 := pos h (eq1116 r) rfl
  let h6 := pos h (eq2882 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed8857 (r : Model) : Yes (asgn r) (seeds 8857) :=
  moveClause r 8857 (sparseMask 0xf9051f052605f9090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := pos h (eq660 r) rfl
  let h4 := neg h (eq766 r) rfl
  by
    refine h3 (r.q.shortcut 4 9 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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

theorem seed8865 (r : Model) : Yes (asgn r) (seeds 8865) :=
  moveClause r 8865 (sparseMask 0x249024c025802d50525053915da15dc15de15e015e2) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq294 r) rfl
  let h3 := pos h (eq295 r) rfl
  let h4 := neg h (eq670 r) rfl
  let h5 := pos h (eq2888 r) rfl
  let h6 := pos h (eq2889 r) rfl
  let h7 := pos h (eq2890 r) rfl
  let h8 := pos h (eq2891 r) rfl
  let h9 := pos h (eq2892 r) rfl
  let h10 := pos h (eq301 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed8877 (r : Model) : Yes (asgn r) (seeds 8877) :=
  moveClause r 8877 (sparseMask 0x357035a036603e30525055515e415e615e815ea15ec) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq430 r) rfl
  let h4 := neg h (eq684 r) rfl
  let h5 := pos h (eq2893 r) rfl
  let h6 := pos h (eq2894 r) rfl
  let h7 := pos h (eq2895 r) rfl
  let h8 := pos h (eq2896 r) rfl
  let h9 := pos h (eq2897 r) rfl
  let h10 := pos h (eq436 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed8885 (r : Model) : Yes (asgn r) (seeds 8885) :=
  moveClause r 8885 (sparseMask 0x45f0462046e04eb0525057115ee15f015f215f415f6) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq561 r) rfl
  let h3 := pos h (eq562 r) rfl
  let h4 := neg h (eq698 r) rfl
  let h5 := pos h (eq2898 r) rfl
  let h6 := pos h (eq2899 r) rfl
  let h7 := pos h (eq2900 r) rfl
  let h8 := pos h (eq2901 r) rfl
  let h9 := pos h (eq2902 r) rfl
  let h10 := pos h (eq568 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed8893 (r : Model) : Yes (asgn r) (seeds 8893) :=
  moveClause r 8893 (sparseMask 0xe505080525058d067806d115f815fa15fc15fe) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq116 r) rfl
  let h3 := pos h (eq645 r) rfl
  let h4 := neg h (eq712 r) rfl
  let h5 := pos h (eq2903 r) rfl
  let h6 := pos h (eq2904 r) rfl
  let h7 := pos h (eq2905 r) rfl
  let h8 := pos h (eq2906 r) rfl
  let h9 := pos h (eq829 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact r.q.gir 5 eb
      · exact (h4).2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩

theorem seed8903 (r : Model) : Yes (asgn r) (seeds 8903) :=
  moveClause r 8903 (sparseMask 0xe9050e052505a7074e079f160016021604) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq648 r) rfl
  let h4 := neg h (eq725 r) rfl
  let h5 := pos h (eq2907 r) rfl
  let h6 := pos h (eq2908 r) rfl
  let h7 := pos h (eq2909 r) rfl
  let h8 := pos h (eq936 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩

theorem seed8912 (r : Model) : Yes (asgn r) (seeds 8912) :=
  moveClause r 8912 (sparseMask 0xed0514052505bf080e085716061608) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq120 r) rfl
  let h3 := pos h (eq651 r) rfl
  let h4 := neg h (eq737 r) rfl
  let h5 := pos h (eq2910 r) rfl
  let h6 := pos h (eq2911 r) rfl
  let h7 := pos h (eq1032 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩

theorem seed8917 (r : Model) : Yes (asgn r) (seeds 8917) :=
  moveClause r 8917 (sparseMask 0xf1051a052505d508b808f7160a) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq654 r) rfl
  let h4 := neg h (eq748 r) rfl
  let h5 := pos h (eq2912 r) rfl
  let h6 := pos h (eq1117 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩

theorem seed8921 (r : Model) : Yes (asgn r) (seeds 8921) :=
  moveClause r 8921 (sparseMask 0xf50520052505e90940096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq657 r) rfl
  let h4 := neg h (eq758 r) rfl
  let h5 := pos h (eq1185 r) rfl
  by
    refine h3 (r.q.shortcut 4 10 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨eb,hz⟩

theorem seed8936 (r : Model) : Yes (asgn r) (seeds 8936) :=
  moveClause r 8936 (sparseMask 0x100090119026a0631160c160e161016121614) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := pos h (eq310 r) rfl
  let h4 := neg h (eq794 r) rfl
  let h5 := pos h (eq2913 r) rfl
  let h6 := pos h (eq2914 r) rfl
  let h7 := pos h (eq2915 r) rfl
  let h8 := pos h (eq2916 r) rfl
  let h9 := pos h (eq2917 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8953 (r : Model) : Yes (asgn r) (seeds 8953) :=
  moveClause r 8953 (sparseMask 0x6b007101190378064916161618161a161c161e) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq55 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := pos h (eq445 r) rfl
  let h4 := neg h (eq806 r) rfl
  let h5 := pos h (eq2918 r) rfl
  let h6 := pos h (eq2919 r) rfl
  let h7 := pos h (eq2920 r) rfl
  let h8 := pos h (eq2921 r) rfl
  let h9 := pos h (eq2922 r) rfl
  by
    refine h3 (r.q.shortcut 5 0 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

end ElevenFiveSAT
