import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed17820 (r : Model) : Yes (asgn r) (seeds 17820) :=
  moveClause r 17820 (sparseMask 0x9e425b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5069 r) rfl
  let h1 := pos h (eq1267 r) rfl
  h1 h0.1

theorem seed17821 (r : Model) : Yes (asgn r) (seeds 17821) :=
  moveClause r 17821 (sparseMask 0x257625b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5069 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17822 (r : Model) : Yes (asgn r) (seeds 17822) :=
  moveClause r 17822 (sparseMask 0x9e3257525b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5069 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17823 (r : Model) : Yes (asgn r) (seeds 17823) :=
  moveClause r 17823 (sparseMask 0xad225b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5070 r) rfl
  let h1 := pos h (eq1386 r) rfl
  h1 h0.1

theorem seed17824 (r : Model) : Yes (asgn r) (seeds 17824) :=
  moveClause r 17824 (sparseMask 0x257a25b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5070 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17825 (r : Model) : Yes (asgn r) (seeds 17825) :=
  moveClause r 17825 (sparseMask 0xad1257925b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5070 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17826 (r : Model) : Yes (asgn r) (seeds 17826) :=
  moveClause r 17826 (sparseMask 0x257c25b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5071 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17827 (r : Model) : Yes (asgn r) (seeds 17827) :=
  moveClause r 17827 (sparseMask 0x2f425b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5072 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.1

theorem seed17828 (r : Model) : Yes (asgn r) (seeds 17828) :=
  moveClause r 17828 (sparseMask 0x257e25b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5072 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17829 (r : Model) : Yes (asgn r) (seeds 17829) :=
  moveClause r 17829 (sparseMask 0x2f3257d25ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5072 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17830 (r : Model) : Yes (asgn r) (seeds 17830) :=
  moveClause r 17830 (sparseMask 0x2fa25bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5073 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.1

theorem seed17831 (r : Model) : Yes (asgn r) (seeds 17831) :=
  moveClause r 17831 (sparseMask 0x258025bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5073 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17832 (r : Model) : Yes (asgn r) (seeds 17832) :=
  moveClause r 17832 (sparseMask 0x2f9257f25bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5073 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17833 (r : Model) : Yes (asgn r) (seeds 17833) :=
  moveClause r 17833 (sparseMask 0x30025bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5074 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.1

theorem seed17834 (r : Model) : Yes (asgn r) (seeds 17834) :=
  moveClause r 17834 (sparseMask 0x258225bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5074 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17835 (r : Model) : Yes (asgn r) (seeds 17835) :=
  moveClause r 17835 (sparseMask 0x2ff258125be) (by decide +kernel) fun h =>
  let h0 := pos h (eq5074 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17836 (r : Model) : Yes (asgn r) (seeds 17836) :=
  moveClause r 17836 (sparseMask 0x30625bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5075 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.1

theorem seed17837 (r : Model) : Yes (asgn r) (seeds 17837) :=
  moveClause r 17837 (sparseMask 0x258425bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5075 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17838 (r : Model) : Yes (asgn r) (seeds 17838) :=
  moveClause r 17838 (sparseMask 0x305258325c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5075 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17839 (r : Model) : Yes (asgn r) (seeds 17839) :=
  moveClause r 17839 (sparseMask 0x30c25c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5076 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.1

theorem seed17840 (r : Model) : Yes (asgn r) (seeds 17840) :=
  moveClause r 17840 (sparseMask 0x258625c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5076 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17841 (r : Model) : Yes (asgn r) (seeds 17841) :=
  moveClause r 17841 (sparseMask 0x30b258525c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5076 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17842 (r : Model) : Yes (asgn r) (seeds 17842) :=
  moveClause r 17842 (sparseMask 0x31225c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5077 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.1

theorem seed17843 (r : Model) : Yes (asgn r) (seeds 17843) :=
  moveClause r 17843 (sparseMask 0x258825c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5077 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17844 (r : Model) : Yes (asgn r) (seeds 17844) :=
  moveClause r 17844 (sparseMask 0x311258725c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5077 r) rfl
  let h1 := neg h (eq394 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17845 (r : Model) : Yes (asgn r) (seeds 17845) :=
  moveClause r 17845 (sparseMask 0x257825b225b425b625b825ba25bc25be25c025c225c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5039 r) rfl
  let h1 := pos h (eq5068 r) rfl
  let h2 := pos h (eq5069 r) rfl
  let h3 := pos h (eq5070 r) rfl
  let h4 := pos h (eq5071 r) rfl
  let h5 := pos h (eq5072 r) rfl
  let h6 := pos h (eq5073 r) rfl
  let h7 := pos h (eq5074 r) rfl
  let h8 := pos h (eq5075 r) rfl
  let h9 := pos h (eq5076 r) rfl
  let h10 := pos h (eq5077 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 2 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 2 b.1
    · exact h3 ⟨⟨b.2,(swap r 3 2 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 2 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 2 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 2 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 2 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 2 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 2 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 2 b.1)⟩,t⟩

theorem seed17846 (r : Model) : Yes (asgn r) (seeds 17846) :=
  moveClause r 17846 (sparseMask 0x6d25732577) (by decide +kernel) fun h =>
  let h0 := neg h (eq5039 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq56 r) rfl
  (r.wit 4 (by decide)).1 2 0 h0 h1 (swap r 0 2 h2)

theorem seed17847 (r : Model) : Yes (asgn r) (seeds 17847) :=
  moveClause r 17847 (sparseMask 0x20525752577) (by decide +kernel) fun h =>
  let h0 := neg h (eq5039 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq260 r) rfl
  (r.wit 4 (by decide)).1 2 1 h0 h1 (swap r 1 2 h2)

theorem seed17848 (r : Model) : Yes (asgn r) (seeds 17848) :=
  moveClause r 17848 (sparseMask 0xadf2579) (by decide +kernel) fun h =>
  let h0 := neg h (eq5040 r) rfl
  let h1 := neg h (eq1393 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 3 h0 ⟨h1.2,h1.1⟩

theorem seed17849 (r : Model) : Yes (asgn r) (seeds 17849) :=
  moveClause r 17849 (sparseMask 0xac225c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5078 r) rfl
  let h1 := pos h (eq1378 r) rfl
  h1 h0.1

theorem seed17850 (r : Model) : Yes (asgn r) (seeds 17850) :=
  moveClause r 17850 (sparseMask 0x257425c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5078 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17851 (r : Model) : Yes (asgn r) (seeds 17851) :=
  moveClause r 17851 (sparseMask 0xac1257325c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5078 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17852 (r : Model) : Yes (asgn r) (seeds 17852) :=
  moveClause r 17852 (sparseMask 0x9fa25c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5079 r) rfl
  let h1 := pos h (eq1278 r) rfl
  h1 h0.1

theorem seed17853 (r : Model) : Yes (asgn r) (seeds 17853) :=
  moveClause r 17853 (sparseMask 0x257625c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5079 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17854 (r : Model) : Yes (asgn r) (seeds 17854) :=
  moveClause r 17854 (sparseMask 0x9f9257525c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5079 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17855 (r : Model) : Yes (asgn r) (seeds 17855) :=
  moveClause r 17855 (sparseMask 0xa6e25c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5080 r) rfl
  let h1 := pos h (eq1336 r) rfl
  h1 h0.1

theorem seed17856 (r : Model) : Yes (asgn r) (seeds 17856) :=
  moveClause r 17856 (sparseMask 0x257825c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5080 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17857 (r : Model) : Yes (asgn r) (seeds 17857) :=
  moveClause r 17857 (sparseMask 0xa6d257725ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5080 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17858 (r : Model) : Yes (asgn r) (seeds 17858) :=
  moveClause r 17858 (sparseMask 0x257c25cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5081 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17859 (r : Model) : Yes (asgn r) (seeds 17859) :=
  moveClause r 17859 (sparseMask 0x40225cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5082 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.1

theorem seed17860 (r : Model) : Yes (asgn r) (seeds 17860) :=
  moveClause r 17860 (sparseMask 0x257e25cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5082 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17861 (r : Model) : Yes (asgn r) (seeds 17861) :=
  moveClause r 17861 (sparseMask 0x401257d25ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5082 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17862 (r : Model) : Yes (asgn r) (seeds 17862) :=
  moveClause r 17862 (sparseMask 0x40825cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5083 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.1

theorem seed17863 (r : Model) : Yes (asgn r) (seeds 17863) :=
  moveClause r 17863 (sparseMask 0x258025cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5083 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17864 (r : Model) : Yes (asgn r) (seeds 17864) :=
  moveClause r 17864 (sparseMask 0x407257f25d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5083 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17865 (r : Model) : Yes (asgn r) (seeds 17865) :=
  moveClause r 17865 (sparseMask 0x40e25d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5084 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.1

theorem seed17866 (r : Model) : Yes (asgn r) (seeds 17866) :=
  moveClause r 17866 (sparseMask 0x258225d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5084 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17867 (r : Model) : Yes (asgn r) (seeds 17867) :=
  moveClause r 17867 (sparseMask 0x40d258125d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5084 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17868 (r : Model) : Yes (asgn r) (seeds 17868) :=
  moveClause r 17868 (sparseMask 0x41425d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5085 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.1

theorem seed17869 (r : Model) : Yes (asgn r) (seeds 17869) :=
  moveClause r 17869 (sparseMask 0x258425d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5085 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17870 (r : Model) : Yes (asgn r) (seeds 17870) :=
  moveClause r 17870 (sparseMask 0x413258325d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5085 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17871 (r : Model) : Yes (asgn r) (seeds 17871) :=
  moveClause r 17871 (sparseMask 0x41a25d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5086 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.1

theorem seed17872 (r : Model) : Yes (asgn r) (seeds 17872) :=
  moveClause r 17872 (sparseMask 0x258625d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5086 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17873 (r : Model) : Yes (asgn r) (seeds 17873) :=
  moveClause r 17873 (sparseMask 0x419258525d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5086 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17874 (r : Model) : Yes (asgn r) (seeds 17874) :=
  moveClause r 17874 (sparseMask 0x42025d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5087 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.1

theorem seed17875 (r : Model) : Yes (asgn r) (seeds 17875) :=
  moveClause r 17875 (sparseMask 0x258825d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5087 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17876 (r : Model) : Yes (asgn r) (seeds 17876) :=
  moveClause r 17876 (sparseMask 0x41f258725d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5087 r) rfl
  let h1 := neg h (eq529 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17877 (r : Model) : Yes (asgn r) (seeds 17877) :=
  moveClause r 17877 (sparseMask 0x257a25c625c825ca25cc25ce25d025d225d425d625d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5040 r) rfl
  let h1 := pos h (eq5078 r) rfl
  let h2 := pos h (eq5079 r) rfl
  let h3 := pos h (eq5080 r) rfl
  let h4 := pos h (eq5081 r) rfl
  let h5 := pos h (eq5082 r) rfl
  let h6 := pos h (eq5083 r) rfl
  let h7 := pos h (eq5084 r) rfl
  let h8 := pos h (eq5085 r) rfl
  let h9 := pos h (eq5086 r) rfl
  let h10 := pos h (eq5087 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 3 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 3 b.1
    · exact h4 ⟨⟨b.2,(swap r 4 3 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 3 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 3 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 3 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 3 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 3 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 3 b.1)⟩,t⟩

theorem seed17878 (r : Model) : Yes (asgn r) (seeds 17878) :=
  moveClause r 17878 (sparseMask 0xa725732579) (by decide +kernel) fun h =>
  let h0 := neg h (eq5040 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq85 r) rfl
  (r.wit 4 (by decide)).1 3 0 h0 h1 (swap r 0 3 h2)

theorem seed17879 (r : Model) : Yes (asgn r) (seeds 17879) :=
  moveClause r 17879 (sparseMask 0x22725752579) (by decide +kernel) fun h =>
  let h0 := neg h (eq5040 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq277 r) rfl
  (r.wit 4 (by decide)).1 3 1 h0 h1 (swap r 1 3 h2)

theorem seed17880 (r : Model) : Yes (asgn r) (seeds 17880) :=
  moveClause r 17880 (sparseMask 0x33525772579) (by decide +kernel) fun h =>
  let h0 := neg h (eq5040 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq412 r) rfl
  (r.wit 4 (by decide)).1 3 2 h0 h1 (swap r 2 3 h2)

theorem seed17881 (r : Model) : Yes (asgn r) (seeds 17881) :=
  moveClause r 17881 (sparseMask 0x509257d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5042 r) rfl
  let h1 := neg h (eq646 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 5 h0 ⟨(swap r 4 5 h1.2),h1.1⟩

theorem seed17882 (r : Model) : Yes (asgn r) (seeds 17882) :=
  moveClause r 17882 (sparseMask 0xff257e) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 5 h0)

theorem seed17883 (r : Model) : Yes (asgn r) (seeds 17883) :=
  moveClause r 17883 (sparseMask 0xb8225d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5088 r) rfl
  let h1 := pos h (eq1474 r) rfl
  h1 h0.1

theorem seed17884 (r : Model) : Yes (asgn r) (seeds 17884) :=
  moveClause r 17884 (sparseMask 0x257425d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5088 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17885 (r : Model) : Yes (asgn r) (seeds 17885) :=
  moveClause r 17885 (sparseMask 0xb81257325da) (by decide +kernel) fun h =>
  let h0 := pos h (eq5088 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17886 (r : Model) : Yes (asgn r) (seeds 17886) :=
  moveClause r 17886 (sparseMask 0xa1e25db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5089 r) rfl
  let h1 := pos h (eq1296 r) rfl
  h1 h0.1

theorem seed17887 (r : Model) : Yes (asgn r) (seeds 17887) :=
  moveClause r 17887 (sparseMask 0x257625db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5089 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17888 (r : Model) : Yes (asgn r) (seeds 17888) :=
  moveClause r 17888 (sparseMask 0xa1d257525dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5089 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17889 (r : Model) : Yes (asgn r) (seeds 17889) :=
  moveClause r 17889 (sparseMask 0xa8c25dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5090 r) rfl
  let h1 := pos h (eq1351 r) rfl
  h1 h0.1

theorem seed17890 (r : Model) : Yes (asgn r) (seeds 17890) :=
  moveClause r 17890 (sparseMask 0x257825dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5090 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17891 (r : Model) : Yes (asgn r) (seeds 17891) :=
  moveClause r 17891 (sparseMask 0xaee25df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5091 r) rfl
  let h1 := pos h (eq1400 r) rfl
  h1 h0.1

theorem seed17892 (r : Model) : Yes (asgn r) (seeds 17892) :=
  moveClause r 17892 (sparseMask 0x257a25df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5091 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17893 (r : Model) : Yes (asgn r) (seeds 17893) :=
  moveClause r 17893 (sparseMask 0xaed257925e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5091 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17894 (r : Model) : Yes (asgn r) (seeds 17894) :=
  moveClause r 17894 (sparseMask 0x257c25e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5092 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17895 (r : Model) : Yes (asgn r) (seeds 17895) :=
  moveClause r 17895 (sparseMask 0x60a25e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5093 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.1

theorem seed17896 (r : Model) : Yes (asgn r) (seeds 17896) :=
  moveClause r 17896 (sparseMask 0x258025e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5093 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17897 (r : Model) : Yes (asgn r) (seeds 17897) :=
  moveClause r 17897 (sparseMask 0x609257f25e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5093 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17898 (r : Model) : Yes (asgn r) (seeds 17898) :=
  moveClause r 17898 (sparseMask 0x61025e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5094 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.1

theorem seed17899 (r : Model) : Yes (asgn r) (seeds 17899) :=
  moveClause r 17899 (sparseMask 0x258225e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5094 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17900 (r : Model) : Yes (asgn r) (seeds 17900) :=
  moveClause r 17900 (sparseMask 0x60f258125e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5094 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17901 (r : Model) : Yes (asgn r) (seeds 17901) :=
  moveClause r 17901 (sparseMask 0x61625e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5095 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.1

theorem seed17902 (r : Model) : Yes (asgn r) (seeds 17902) :=
  moveClause r 17902 (sparseMask 0x258425e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5095 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17903 (r : Model) : Yes (asgn r) (seeds 17903) :=
  moveClause r 17903 (sparseMask 0x615258325e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5095 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17904 (r : Model) : Yes (asgn r) (seeds 17904) :=
  moveClause r 17904 (sparseMask 0x61c25e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5096 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.1

theorem seed17905 (r : Model) : Yes (asgn r) (seeds 17905) :=
  moveClause r 17905 (sparseMask 0x258625e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5096 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17906 (r : Model) : Yes (asgn r) (seeds 17906) :=
  moveClause r 17906 (sparseMask 0x62225eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5097 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.1

theorem seed17907 (r : Model) : Yes (asgn r) (seeds 17907) :=
  moveClause r 17907 (sparseMask 0x258825eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5097 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17908 (r : Model) : Yes (asgn r) (seeds 17908) :=
  moveClause r 17908 (sparseMask 0x621258725ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5097 r) rfl
  let h1 := neg h (eq786 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17909 (r : Model) : Yes (asgn r) (seeds 17909) :=
  moveClause r 17909 (sparseMask 0x257e25da25dc25de25e025e225e425e625e825ea25ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5042 r) rfl
  let h1 := pos h (eq5088 r) rfl
  let h2 := pos h (eq5089 r) rfl
  let h3 := pos h (eq5090 r) rfl
  let h4 := pos h (eq5091 r) rfl
  let h5 := pos h (eq5092 r) rfl
  let h6 := pos h (eq5093 r) rfl
  let h7 := pos h (eq5094 r) rfl
  let h8 := pos h (eq5095 r) rfl
  let h9 := pos h (eq5096 r) rfl
  let h10 := pos h (eq5097 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 5 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 5 b.1
    · exact h6 ⟨⟨b.2,(swap r 6 5 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 5 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 5 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 5 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 5 b.1)⟩,t⟩

theorem seed17910 (r : Model) : Yes (asgn r) (seeds 17910) :=
  moveClause r 17910 (sparseMask 0x2f2573257d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5042 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq25 r) rfl
  (r.wit 4 (by decide)).1 5 0 h0 h1 (swap r 0 5 h2)

theorem seed17911 (r : Model) : Yes (asgn r) (seeds 17911) :=
  moveClause r 17911 (sparseMask 0x92575257d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5042 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq6 r) rfl
  (r.wit 4 (by decide)).1 5 1 h0 h1 (swap r 1 5 h2)

theorem seed17912 (r : Model) : Yes (asgn r) (seeds 17912) :=
  moveClause r 17912 (sparseMask 0x712577257d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5042 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq58 r) rfl
  (r.wit 4 (by decide)).1 5 2 h0 h1 (swap r 2 5 h2)

theorem seed17913 (r : Model) : Yes (asgn r) (seeds 17913) :=
  moveClause r 17913 (sparseMask 0xab2579257d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5042 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq87 r) rfl
  (r.wit 4 (by decide)).1 5 3 h0 h1 (swap r 3 5 h2)

theorem seed17914 (r : Model) : Yes (asgn r) (seeds 17914) :=
  moveClause r 17914 (sparseMask 0x50f257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq649 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 6 h0 ⟨(swap r 4 6 h1.2),h1.1⟩

theorem seed17915 (r : Model) : Yes (asgn r) (seeds 17915) :=
  moveClause r 17915 (sparseMask 0x1032580) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 6 h0)

theorem seed17916 (r : Model) : Yes (asgn r) (seeds 17916) :=
  moveClause r 17916 (sparseMask 0xbc825ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5098 r) rfl
  let h1 := pos h (eq1509 r) rfl
  h1 h0.1

theorem seed17917 (r : Model) : Yes (asgn r) (seeds 17917) :=
  moveClause r 17917 (sparseMask 0x257425ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5098 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17918 (r : Model) : Yes (asgn r) (seeds 17918) :=
  moveClause r 17918 (sparseMask 0xbc7257325ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5098 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17919 (r : Model) : Yes (asgn r) (seeds 17919) :=
  moveClause r 17919 (sparseMask 0xa2c25ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5099 r) rfl
  let h1 := pos h (eq1303 r) rfl
  h1 h0.1

theorem seed17920 (r : Model) : Yes (asgn r) (seeds 17920) :=
  moveClause r 17920 (sparseMask 0x257625ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5099 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17921 (r : Model) : Yes (asgn r) (seeds 17921) :=
  moveClause r 17921 (sparseMask 0xa2b257525f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5099 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17922 (r : Model) : Yes (asgn r) (seeds 17922) :=
  moveClause r 17922 (sparseMask 0xa9825f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5100 r) rfl
  let h1 := pos h (eq1357 r) rfl
  h1 h0.1

theorem seed17923 (r : Model) : Yes (asgn r) (seeds 17923) :=
  moveClause r 17923 (sparseMask 0x257825f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5100 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17924 (r : Model) : Yes (asgn r) (seeds 17924) :=
  moveClause r 17924 (sparseMask 0xa97257725f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5100 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17925 (r : Model) : Yes (asgn r) (seeds 17925) :=
  moveClause r 17925 (sparseMask 0xafa25f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5101 r) rfl
  let h1 := pos h (eq1406 r) rfl
  h1 h0.1

theorem seed17926 (r : Model) : Yes (asgn r) (seeds 17926) :=
  moveClause r 17926 (sparseMask 0x257a25f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5101 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17927 (r : Model) : Yes (asgn r) (seeds 17927) :=
  moveClause r 17927 (sparseMask 0xaf9257925f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5101 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17928 (r : Model) : Yes (asgn r) (seeds 17928) :=
  moveClause r 17928 (sparseMask 0x257c25f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5102 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17929 (r : Model) : Yes (asgn r) (seeds 17929) :=
  moveClause r 17929 (sparseMask 0x6e825f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5103 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.1

theorem seed17930 (r : Model) : Yes (asgn r) (seeds 17930) :=
  moveClause r 17930 (sparseMask 0x257e25f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5103 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17931 (r : Model) : Yes (asgn r) (seeds 17931) :=
  moveClause r 17931 (sparseMask 0x6e7257d25f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5103 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17932 (r : Model) : Yes (asgn r) (seeds 17932) :=
  moveClause r 17932 (sparseMask 0x6ee25f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5104 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.1

theorem seed17933 (r : Model) : Yes (asgn r) (seeds 17933) :=
  moveClause r 17933 (sparseMask 0x258225f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5104 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17934 (r : Model) : Yes (asgn r) (seeds 17934) :=
  moveClause r 17934 (sparseMask 0x6ed258125fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5104 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17935 (r : Model) : Yes (asgn r) (seeds 17935) :=
  moveClause r 17935 (sparseMask 0x6f425fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5105 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.1

theorem seed17936 (r : Model) : Yes (asgn r) (seeds 17936) :=
  moveClause r 17936 (sparseMask 0x258425fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5105 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17937 (r : Model) : Yes (asgn r) (seeds 17937) :=
  moveClause r 17937 (sparseMask 0x6f3258325fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5105 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17938 (r : Model) : Yes (asgn r) (seeds 17938) :=
  moveClause r 17938 (sparseMask 0x6fa25fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5106 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.1

theorem seed17939 (r : Model) : Yes (asgn r) (seeds 17939) :=
  moveClause r 17939 (sparseMask 0x258625fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5106 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17940 (r : Model) : Yes (asgn r) (seeds 17940) :=
  moveClause r 17940 (sparseMask 0x6f9258525fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5106 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17941 (r : Model) : Yes (asgn r) (seeds 17941) :=
  moveClause r 17941 (sparseMask 0x70025ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5107 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.1

theorem seed17942 (r : Model) : Yes (asgn r) (seeds 17942) :=
  moveClause r 17942 (sparseMask 0x258825ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5107 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17943 (r : Model) : Yes (asgn r) (seeds 17943) :=
  moveClause r 17943 (sparseMask 0x6ff25872600) (by decide +kernel) fun h =>
  let h0 := pos h (eq5107 r) rfl
  let h1 := neg h (eq897 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17944 (r : Model) : Yes (asgn r) (seeds 17944) :=
  moveClause r 17944 (sparseMask 0x258025ee25f025f225f425f625f825fa25fc25fe2600) (by decide +kernel) fun h =>
  let h0 := pos h (eq5043 r) rfl
  let h1 := pos h (eq5098 r) rfl
  let h2 := pos h (eq5099 r) rfl
  let h3 := pos h (eq5100 r) rfl
  let h4 := pos h (eq5101 r) rfl
  let h5 := pos h (eq5102 r) rfl
  let h6 := pos h (eq5103 r) rfl
  let h7 := pos h (eq5104 r) rfl
  let h8 := pos h (eq5105 r) rfl
  let h9 := pos h (eq5106 r) rfl
  let h10 := pos h (eq5107 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 6 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 6 b.1
    · exact h7 ⟨⟨b.2,(swap r 7 6 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 6 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 6 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 6 b.1)⟩,t⟩

theorem seed17945 (r : Model) : Yes (asgn r) (seeds 17945) :=
  moveClause r 17945 (sparseMask 0x392573257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq30 r) rfl
  (r.wit 4 (by decide)).1 6 0 h0 h1 (swap r 0 6 h2)

theorem seed17946 (r : Model) : Yes (asgn r) (seeds 17946) :=
  moveClause r 17946 (sparseMask 0xf2575257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq9 r) rfl
  (r.wit 4 (by decide)).1 6 1 h0 h1 (swap r 1 6 h2)

theorem seed17947 (r : Model) : Yes (asgn r) (seeds 17947) :=
  moveClause r 17947 (sparseMask 0x752577257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq60 r) rfl
  (r.wit 4 (by decide)).1 6 2 h0 h1 (swap r 2 6 h2)

theorem seed17948 (r : Model) : Yes (asgn r) (seeds 17948) :=
  moveClause r 17948 (sparseMask 0xaf2579257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq89 r) rfl
  (r.wit 4 (by decide)).1 6 3 h0 h1 (swap r 3 6 h2)

theorem seed17949 (r : Model) : Yes (asgn r) (seeds 17949) :=
  moveClause r 17949 (sparseMask 0x11b257d257f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5043 r) rfl
  let h1 := neg h (eq5042 r) rfl
  let h2 := neg h (eq143 r) rfl
  (r.wit 4 (by decide)).1 6 5 h0 h1 (swap r 5 6 h2)

theorem seed17950 (r : Model) : Yes (asgn r) (seeds 17950) :=
  moveClause r 17950 (sparseMask 0x5152581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq652 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 7 h0 ⟨(swap r 4 7 h1.2),h1.1⟩

theorem seed17951 (r : Model) : Yes (asgn r) (seeds 17951) :=
  moveClause r 17951 (sparseMask 0x1072582) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 7 h0)

theorem seed17952 (r : Model) : Yes (asgn r) (seeds 17952) :=
  moveClause r 17952 (sparseMask 0xc0c2601) (by decide +kernel) fun h =>
  let h0 := neg h (eq5108 r) rfl
  let h1 := pos h (eq1543 r) rfl
  h1 h0.1

theorem seed17953 (r : Model) : Yes (asgn r) (seeds 17953) :=
  moveClause r 17953 (sparseMask 0x25742601) (by decide +kernel) fun h =>
  let h0 := neg h (eq5108 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17954 (r : Model) : Yes (asgn r) (seeds 17954) :=
  moveClause r 17954 (sparseMask 0xc0b25732602) (by decide +kernel) fun h =>
  let h0 := pos h (eq5108 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17955 (r : Model) : Yes (asgn r) (seeds 17955) :=
  moveClause r 17955 (sparseMask 0xa382603) (by decide +kernel) fun h =>
  let h0 := neg h (eq5109 r) rfl
  let h1 := pos h (eq1309 r) rfl
  h1 h0.1

theorem seed17956 (r : Model) : Yes (asgn r) (seeds 17956) :=
  moveClause r 17956 (sparseMask 0x25762603) (by decide +kernel) fun h =>
  let h0 := neg h (eq5109 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17957 (r : Model) : Yes (asgn r) (seeds 17957) :=
  moveClause r 17957 (sparseMask 0xa3725752604) (by decide +kernel) fun h =>
  let h0 := pos h (eq5109 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17958 (r : Model) : Yes (asgn r) (seeds 17958) :=
  moveClause r 17958 (sparseMask 0xaa22605) (by decide +kernel) fun h =>
  let h0 := neg h (eq5110 r) rfl
  let h1 := pos h (eq1362 r) rfl
  h1 h0.1

theorem seed17959 (r : Model) : Yes (asgn r) (seeds 17959) :=
  moveClause r 17959 (sparseMask 0x25782605) (by decide +kernel) fun h =>
  let h0 := neg h (eq5110 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17960 (r : Model) : Yes (asgn r) (seeds 17960) :=
  moveClause r 17960 (sparseMask 0xaa125772606) (by decide +kernel) fun h =>
  let h0 := pos h (eq5110 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17961 (r : Model) : Yes (asgn r) (seeds 17961) :=
  moveClause r 17961 (sparseMask 0xb042607) (by decide +kernel) fun h =>
  let h0 := neg h (eq5111 r) rfl
  let h1 := pos h (eq1411 r) rfl
  h1 h0.1

theorem seed17962 (r : Model) : Yes (asgn r) (seeds 17962) :=
  moveClause r 17962 (sparseMask 0x257a2607) (by decide +kernel) fun h =>
  let h0 := neg h (eq5111 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17963 (r : Model) : Yes (asgn r) (seeds 17963) :=
  moveClause r 17963 (sparseMask 0xb0325792608) (by decide +kernel) fun h =>
  let h0 := pos h (eq5111 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17964 (r : Model) : Yes (asgn r) (seeds 17964) :=
  moveClause r 17964 (sparseMask 0x257c2609) (by decide +kernel) fun h =>
  let h0 := neg h (eq5112 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17965 (r : Model) : Yes (asgn r) (seeds 17965) :=
  moveClause r 17965 (sparseMask 0x7b2260b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5113 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.1

theorem seed17966 (r : Model) : Yes (asgn r) (seeds 17966) :=
  moveClause r 17966 (sparseMask 0x257e260b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5113 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17967 (r : Model) : Yes (asgn r) (seeds 17967) :=
  moveClause r 17967 (sparseMask 0x7b1257d260c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5113 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17968 (r : Model) : Yes (asgn r) (seeds 17968) :=
  moveClause r 17968 (sparseMask 0x7b6260d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5114 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.1

theorem seed17969 (r : Model) : Yes (asgn r) (seeds 17969) :=
  moveClause r 17969 (sparseMask 0x2580260d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5114 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17970 (r : Model) : Yes (asgn r) (seeds 17970) :=
  moveClause r 17970 (sparseMask 0x7b5257f260e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5114 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17971 (r : Model) : Yes (asgn r) (seeds 17971) :=
  moveClause r 17971 (sparseMask 0x7bc260f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5115 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.1

theorem seed17972 (r : Model) : Yes (asgn r) (seeds 17972) :=
  moveClause r 17972 (sparseMask 0x2584260f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5115 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17973 (r : Model) : Yes (asgn r) (seeds 17973) :=
  moveClause r 17973 (sparseMask 0x7bb25832610) (by decide +kernel) fun h =>
  let h0 := pos h (eq5115 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17974 (r : Model) : Yes (asgn r) (seeds 17974) :=
  moveClause r 17974 (sparseMask 0x7c22611) (by decide +kernel) fun h =>
  let h0 := neg h (eq5116 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.1

theorem seed17975 (r : Model) : Yes (asgn r) (seeds 17975) :=
  moveClause r 17975 (sparseMask 0x25862611) (by decide +kernel) fun h =>
  let h0 := neg h (eq5116 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17976 (r : Model) : Yes (asgn r) (seeds 17976) :=
  moveClause r 17976 (sparseMask 0x7c125852612) (by decide +kernel) fun h =>
  let h0 := pos h (eq5116 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17977 (r : Model) : Yes (asgn r) (seeds 17977) :=
  moveClause r 17977 (sparseMask 0x7c82613) (by decide +kernel) fun h =>
  let h0 := neg h (eq5117 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.1

theorem seed17978 (r : Model) : Yes (asgn r) (seeds 17978) :=
  moveClause r 17978 (sparseMask 0x25882613) (by decide +kernel) fun h =>
  let h0 := neg h (eq5117 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17979 (r : Model) : Yes (asgn r) (seeds 17979) :=
  moveClause r 17979 (sparseMask 0x7c725872614) (by decide +kernel) fun h =>
  let h0 := pos h (eq5117 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17980 (r : Model) : Yes (asgn r) (seeds 17980) :=
  moveClause r 17980 (sparseMask 0x25822602260426062608260a260c260e261026122614) (by decide +kernel) fun h =>
  let h0 := pos h (eq5044 r) rfl
  let h1 := pos h (eq5108 r) rfl
  let h2 := pos h (eq5109 r) rfl
  let h3 := pos h (eq5110 r) rfl
  let h4 := pos h (eq5111 r) rfl
  let h5 := pos h (eq5112 r) rfl
  let h6 := pos h (eq5113 r) rfl
  let h7 := pos h (eq5114 r) rfl
  let h8 := pos h (eq5115 r) rfl
  let h9 := pos h (eq5116 r) rfl
  let h10 := pos h (eq5117 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 7 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 7 b.1
    · exact h8 ⟨⟨b.2,(swap r 8 7 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 7 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 7 b.1)⟩,t⟩

theorem seed17981 (r : Model) : Yes (asgn r) (seeds 17981) :=
  moveClause r 17981 (sparseMask 0x4325732581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq35 r) rfl
  (r.wit 4 (by decide)).1 7 0 h0 h1 (swap r 0 7 h2)

theorem seed17982 (r : Model) : Yes (asgn r) (seeds 17982) :=
  moveClause r 17982 (sparseMask 0x1525752581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq12 r) rfl
  (r.wit 4 (by decide)).1 7 1 h0 h1 (swap r 1 7 h2)

theorem seed17983 (r : Model) : Yes (asgn r) (seeds 17983) :=
  moveClause r 17983 (sparseMask 0x7925772581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq62 r) rfl
  (r.wit 4 (by decide)).1 7 2 h0 h1 (swap r 2 7 h2)

theorem seed17984 (r : Model) : Yes (asgn r) (seeds 17984) :=
  moveClause r 17984 (sparseMask 0xb325792581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq91 r) rfl
  (r.wit 4 (by decide)).1 7 3 h0 h1 (swap r 3 7 h2)

theorem seed17985 (r : Model) : Yes (asgn r) (seeds 17985) :=
  moveClause r 17985 (sparseMask 0x11f257d2581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5042 r) rfl
  let h2 := neg h (eq145 r) rfl
  (r.wit 4 (by decide)).1 7 5 h0 h1 (swap r 5 7 h2)

theorem seed17986 (r : Model) : Yes (asgn r) (seeds 17986) :=
  moveClause r 17986 (sparseMask 0x14b257f2581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5044 r) rfl
  let h1 := neg h (eq5043 r) rfl
  let h2 := neg h (eq167 r) rfl
  (r.wit 4 (by decide)).1 7 6 h0 h1 (swap r 6 7 h2)

theorem seed17987 (r : Model) : Yes (asgn r) (seeds 17987) :=
  moveClause r 17987 (sparseMask 0x51b2583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq655 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 8 h0 ⟨(swap r 4 8 h1.2),h1.1⟩

theorem seed17988 (r : Model) : Yes (asgn r) (seeds 17988) :=
  moveClause r 17988 (sparseMask 0x10b2584) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 8 h0)

theorem seed17989 (r : Model) : Yes (asgn r) (seeds 17989) :=
  moveClause r 17989 (sparseMask 0xc4e2615) (by decide +kernel) fun h =>
  let h0 := neg h (eq5118 r) rfl
  let h1 := pos h (eq1576 r) rfl
  h1 h0.1

theorem seed17990 (r : Model) : Yes (asgn r) (seeds 17990) :=
  moveClause r 17990 (sparseMask 0x25742615) (by decide +kernel) fun h =>
  let h0 := neg h (eq5118 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17991 (r : Model) : Yes (asgn r) (seeds 17991) :=
  moveClause r 17991 (sparseMask 0xc4d25732616) (by decide +kernel) fun h =>
  let h0 := pos h (eq5118 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17992 (r : Model) : Yes (asgn r) (seeds 17992) :=
  moveClause r 17992 (sparseMask 0xa422617) (by decide +kernel) fun h =>
  let h0 := neg h (eq5119 r) rfl
  let h1 := pos h (eq1314 r) rfl
  h1 h0.1

theorem seed17993 (r : Model) : Yes (asgn r) (seeds 17993) :=
  moveClause r 17993 (sparseMask 0x25762617) (by decide +kernel) fun h =>
  let h0 := neg h (eq5119 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17994 (r : Model) : Yes (asgn r) (seeds 17994) :=
  moveClause r 17994 (sparseMask 0xa4125752618) (by decide +kernel) fun h =>
  let h0 := pos h (eq5119 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17995 (r : Model) : Yes (asgn r) (seeds 17995) :=
  moveClause r 17995 (sparseMask 0xaaa2619) (by decide +kernel) fun h =>
  let h0 := neg h (eq5120 r) rfl
  let h1 := pos h (eq1366 r) rfl
  h1 h0.1

theorem seed17996 (r : Model) : Yes (asgn r) (seeds 17996) :=
  moveClause r 17996 (sparseMask 0x25782619) (by decide +kernel) fun h =>
  let h0 := neg h (eq5120 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17997 (r : Model) : Yes (asgn r) (seeds 17997) :=
  moveClause r 17997 (sparseMask 0xaa92577261a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5120 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17998 (r : Model) : Yes (asgn r) (seeds 17998) :=
  moveClause r 17998 (sparseMask 0xb0c261b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5121 r) rfl
  let h1 := pos h (eq1415 r) rfl
  h1 h0.1

theorem seed17999 (r : Model) : Yes (asgn r) (seeds 17999) :=
  moveClause r 17999 (sparseMask 0x257a261b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5121 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

end ElevenFiveSAT
