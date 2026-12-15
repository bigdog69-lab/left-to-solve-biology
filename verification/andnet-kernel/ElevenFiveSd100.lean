import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18000 (r : Model) : Yes (asgn r) (seeds 18000) :=
  moveClause r 18000 (sparseMask 0xb0b2579261c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5121 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18001 (r : Model) : Yes (asgn r) (seeds 18001) :=
  moveClause r 18001 (sparseMask 0x257c261d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5122 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed18002 (r : Model) : Yes (asgn r) (seeds 18002) :=
  moveClause r 18002 (sparseMask 0x866261f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5123 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.1

theorem seed18003 (r : Model) : Yes (asgn r) (seeds 18003) :=
  moveClause r 18003 (sparseMask 0x257e261f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5123 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed18004 (r : Model) : Yes (asgn r) (seeds 18004) :=
  moveClause r 18004 (sparseMask 0x865257d2620) (by decide +kernel) fun h =>
  let h0 := pos h (eq5123 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18005 (r : Model) : Yes (asgn r) (seeds 18005) :=
  moveClause r 18005 (sparseMask 0x86a2621) (by decide +kernel) fun h =>
  let h0 := neg h (eq5124 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.1

theorem seed18006 (r : Model) : Yes (asgn r) (seeds 18006) :=
  moveClause r 18006 (sparseMask 0x25802621) (by decide +kernel) fun h =>
  let h0 := neg h (eq5124 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed18007 (r : Model) : Yes (asgn r) (seeds 18007) :=
  moveClause r 18007 (sparseMask 0x869257f2622) (by decide +kernel) fun h =>
  let h0 := pos h (eq5124 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18008 (r : Model) : Yes (asgn r) (seeds 18008) :=
  moveClause r 18008 (sparseMask 0x86e2623) (by decide +kernel) fun h =>
  let h0 := neg h (eq5125 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.1

theorem seed18009 (r : Model) : Yes (asgn r) (seeds 18009) :=
  moveClause r 18009 (sparseMask 0x25822623) (by decide +kernel) fun h =>
  let h0 := neg h (eq5125 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed18010 (r : Model) : Yes (asgn r) (seeds 18010) :=
  moveClause r 18010 (sparseMask 0x86d25812624) (by decide +kernel) fun h =>
  let h0 := pos h (eq5125 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18011 (r : Model) : Yes (asgn r) (seeds 18011) :=
  moveClause r 18011 (sparseMask 0x8742625) (by decide +kernel) fun h =>
  let h0 := neg h (eq5126 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.1

theorem seed18012 (r : Model) : Yes (asgn r) (seeds 18012) :=
  moveClause r 18012 (sparseMask 0x25862625) (by decide +kernel) fun h =>
  let h0 := neg h (eq5126 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed18013 (r : Model) : Yes (asgn r) (seeds 18013) :=
  moveClause r 18013 (sparseMask 0x87325852626) (by decide +kernel) fun h =>
  let h0 := pos h (eq5126 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18014 (r : Model) : Yes (asgn r) (seeds 18014) :=
  moveClause r 18014 (sparseMask 0x87a2627) (by decide +kernel) fun h =>
  let h0 := neg h (eq5127 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.1

theorem seed18015 (r : Model) : Yes (asgn r) (seeds 18015) :=
  moveClause r 18015 (sparseMask 0x25882627) (by decide +kernel) fun h =>
  let h0 := neg h (eq5127 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed18016 (r : Model) : Yes (asgn r) (seeds 18016) :=
  moveClause r 18016 (sparseMask 0x87925872628) (by decide +kernel) fun h =>
  let h0 := pos h (eq5127 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18017 (r : Model) : Yes (asgn r) (seeds 18017) :=
  moveClause r 18017 (sparseMask 0x258426162618261a261c261e26202622262426262628) (by decide +kernel) fun h =>
  let h0 := pos h (eq5045 r) rfl
  let h1 := pos h (eq5118 r) rfl
  let h2 := pos h (eq5119 r) rfl
  let h3 := pos h (eq5120 r) rfl
  let h4 := pos h (eq5121 r) rfl
  let h5 := pos h (eq5122 r) rfl
  let h6 := pos h (eq5123 r) rfl
  let h7 := pos h (eq5124 r) rfl
  let h8 := pos h (eq5125 r) rfl
  let h9 := pos h (eq5126 r) rfl
  let h10 := pos h (eq5127 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 8 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 8 b.1
    · exact h9 ⟨⟨b.2,(swap r 9 8 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 8 b.1)⟩,t⟩

theorem seed18018 (r : Model) : Yes (asgn r) (seeds 18018) :=
  moveClause r 18018 (sparseMask 0x4d25732583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq40 r) rfl
  (r.wit 4 (by decide)).1 8 0 h0 h1 (swap r 0 8 h2)

theorem seed18019 (r : Model) : Yes (asgn r) (seeds 18019) :=
  moveClause r 18019 (sparseMask 0x1b25752583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq15 r) rfl
  (r.wit 4 (by decide)).1 8 1 h0 h1 (swap r 1 8 h2)

theorem seed18020 (r : Model) : Yes (asgn r) (seeds 18020) :=
  moveClause r 18020 (sparseMask 0x7d25772583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq64 r) rfl
  (r.wit 4 (by decide)).1 8 2 h0 h1 (swap r 2 8 h2)

theorem seed18021 (r : Model) : Yes (asgn r) (seeds 18021) :=
  moveClause r 18021 (sparseMask 0xb725792583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq93 r) rfl
  (r.wit 4 (by decide)).1 8 3 h0 h1 (swap r 3 8 h2)

theorem seed18022 (r : Model) : Yes (asgn r) (seeds 18022) :=
  moveClause r 18022 (sparseMask 0x123257d2583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5042 r) rfl
  let h2 := neg h (eq147 r) rfl
  (r.wit 4 (by decide)).1 8 5 h0 h1 (swap r 5 8 h2)

theorem seed18023 (r : Model) : Yes (asgn r) (seeds 18023) :=
  moveClause r 18023 (sparseMask 0x14f257f2583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5043 r) rfl
  let h2 := neg h (eq169 r) rfl
  (r.wit 4 (by decide)).1 8 6 h0 h1 (swap r 6 8 h2)

theorem seed18024 (r : Model) : Yes (asgn r) (seeds 18024) :=
  moveClause r 18024 (sparseMask 0x17525812583) (by decide +kernel) fun h =>
  let h0 := neg h (eq5045 r) rfl
  let h1 := neg h (eq5044 r) rfl
  let h2 := neg h (eq188 r) rfl
  (r.wit 4 (by decide)).1 8 7 h0 h1 (swap r 7 8 h2)

theorem seed18025 (r : Model) : Yes (asgn r) (seeds 18025) :=
  moveClause r 18025 (sparseMask 0x5212585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq658 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 9 h0 ⟨(swap r 4 9 h1.2),h1.1⟩

theorem seed18026 (r : Model) : Yes (asgn r) (seeds 18026) :=
  moveClause r 18026 (sparseMask 0x10f2586) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 9 h0)

theorem seed18027 (r : Model) : Yes (asgn r) (seeds 18027) :=
  moveClause r 18027 (sparseMask 0xc8e2629) (by decide +kernel) fun h =>
  let h0 := neg h (eq5128 r) rfl
  let h1 := pos h (eq1608 r) rfl
  h1 h0.1

theorem seed18028 (r : Model) : Yes (asgn r) (seeds 18028) :=
  moveClause r 18028 (sparseMask 0x25742629) (by decide +kernel) fun h =>
  let h0 := neg h (eq5128 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed18029 (r : Model) : Yes (asgn r) (seeds 18029) :=
  moveClause r 18029 (sparseMask 0xc8d2573262a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5128 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18030 (r : Model) : Yes (asgn r) (seeds 18030) :=
  moveClause r 18030 (sparseMask 0xa4a262b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5129 r) rfl
  let h1 := pos h (eq1318 r) rfl
  h1 h0.1

theorem seed18031 (r : Model) : Yes (asgn r) (seeds 18031) :=
  moveClause r 18031 (sparseMask 0x2576262b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5129 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed18032 (r : Model) : Yes (asgn r) (seeds 18032) :=
  moveClause r 18032 (sparseMask 0xa492575262c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5129 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18033 (r : Model) : Yes (asgn r) (seeds 18033) :=
  moveClause r 18033 (sparseMask 0xab0262d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5130 r) rfl
  let h1 := pos h (eq1369 r) rfl
  h1 h0.1

theorem seed18034 (r : Model) : Yes (asgn r) (seeds 18034) :=
  moveClause r 18034 (sparseMask 0x2578262d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5130 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed18035 (r : Model) : Yes (asgn r) (seeds 18035) :=
  moveClause r 18035 (sparseMask 0xaaf2577262e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5130 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18036 (r : Model) : Yes (asgn r) (seeds 18036) :=
  moveClause r 18036 (sparseMask 0xb12262f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5131 r) rfl
  let h1 := pos h (eq1418 r) rfl
  h1 h0.1

theorem seed18037 (r : Model) : Yes (asgn r) (seeds 18037) :=
  moveClause r 18037 (sparseMask 0x257a262f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5131 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed18038 (r : Model) : Yes (asgn r) (seeds 18038) :=
  moveClause r 18038 (sparseMask 0xb1125792630) (by decide +kernel) fun h =>
  let h0 := pos h (eq5131 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18039 (r : Model) : Yes (asgn r) (seeds 18039) :=
  moveClause r 18039 (sparseMask 0x257c2631) (by decide +kernel) fun h =>
  let h0 := neg h (eq5132 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed18040 (r : Model) : Yes (asgn r) (seeds 18040) :=
  moveClause r 18040 (sparseMask 0x8fe2633) (by decide +kernel) fun h =>
  let h0 := neg h (eq5133 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.1

theorem seed18041 (r : Model) : Yes (asgn r) (seeds 18041) :=
  moveClause r 18041 (sparseMask 0x257e2633) (by decide +kernel) fun h =>
  let h0 := neg h (eq5133 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed18042 (r : Model) : Yes (asgn r) (seeds 18042) :=
  moveClause r 18042 (sparseMask 0x8fd257d2634) (by decide +kernel) fun h =>
  let h0 := pos h (eq5133 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18043 (r : Model) : Yes (asgn r) (seeds 18043) :=
  moveClause r 18043 (sparseMask 0x9022635) (by decide +kernel) fun h =>
  let h0 := neg h (eq5134 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.1

theorem seed18044 (r : Model) : Yes (asgn r) (seeds 18044) :=
  moveClause r 18044 (sparseMask 0x25802635) (by decide +kernel) fun h =>
  let h0 := neg h (eq5134 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed18045 (r : Model) : Yes (asgn r) (seeds 18045) :=
  moveClause r 18045 (sparseMask 0x901257f2636) (by decide +kernel) fun h =>
  let h0 := pos h (eq5134 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18046 (r : Model) : Yes (asgn r) (seeds 18046) :=
  moveClause r 18046 (sparseMask 0x9062637) (by decide +kernel) fun h =>
  let h0 := neg h (eq5135 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.1

theorem seed18047 (r : Model) : Yes (asgn r) (seeds 18047) :=
  moveClause r 18047 (sparseMask 0x25822637) (by decide +kernel) fun h =>
  let h0 := neg h (eq5135 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed18048 (r : Model) : Yes (asgn r) (seeds 18048) :=
  moveClause r 18048 (sparseMask 0x90525812638) (by decide +kernel) fun h =>
  let h0 := pos h (eq5135 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18049 (r : Model) : Yes (asgn r) (seeds 18049) :=
  moveClause r 18049 (sparseMask 0x90a2639) (by decide +kernel) fun h =>
  let h0 := neg h (eq5136 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.1

theorem seed18050 (r : Model) : Yes (asgn r) (seeds 18050) :=
  moveClause r 18050 (sparseMask 0x25842639) (by decide +kernel) fun h =>
  let h0 := neg h (eq5136 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed18051 (r : Model) : Yes (asgn r) (seeds 18051) :=
  moveClause r 18051 (sparseMask 0x9092583263a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5136 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18052 (r : Model) : Yes (asgn r) (seeds 18052) :=
  moveClause r 18052 (sparseMask 0x910263b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5137 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.1

theorem seed18053 (r : Model) : Yes (asgn r) (seeds 18053) :=
  moveClause r 18053 (sparseMask 0x2588263b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5137 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed18054 (r : Model) : Yes (asgn r) (seeds 18054) :=
  moveClause r 18054 (sparseMask 0x90f2587263c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5137 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18055 (r : Model) : Yes (asgn r) (seeds 18055) :=
  moveClause r 18055 (sparseMask 0x2586262a262c262e26302632263426362638263a263c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5046 r) rfl
  let h1 := pos h (eq5128 r) rfl
  let h2 := pos h (eq5129 r) rfl
  let h3 := pos h (eq5130 r) rfl
  let h4 := pos h (eq5131 r) rfl
  let h5 := pos h (eq5132 r) rfl
  let h6 := pos h (eq5133 r) rfl
  let h7 := pos h (eq5134 r) rfl
  let h8 := pos h (eq5135 r) rfl
  let h9 := pos h (eq5136 r) rfl
  let h10 := pos h (eq5137 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 9 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 9 b.1
    · exact h10 ⟨⟨b.2,(swap r 10 9 b.1)⟩,t⟩

theorem seed18056 (r : Model) : Yes (asgn r) (seeds 18056) :=
  moveClause r 18056 (sparseMask 0x5725732585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq45 r) rfl
  (r.wit 4 (by decide)).1 9 0 h0 h1 (swap r 0 9 h2)

theorem seed18057 (r : Model) : Yes (asgn r) (seeds 18057) :=
  moveClause r 18057 (sparseMask 0x2125752585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq18 r) rfl
  (r.wit 4 (by decide)).1 9 1 h0 h1 (swap r 1 9 h2)

theorem seed18058 (r : Model) : Yes (asgn r) (seeds 18058) :=
  moveClause r 18058 (sparseMask 0x8125772585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq66 r) rfl
  (r.wit 4 (by decide)).1 9 2 h0 h1 (swap r 2 9 h2)

theorem seed18059 (r : Model) : Yes (asgn r) (seeds 18059) :=
  moveClause r 18059 (sparseMask 0xbb25792585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq95 r) rfl
  (r.wit 4 (by decide)).1 9 3 h0 h1 (swap r 3 9 h2)

theorem seed18060 (r : Model) : Yes (asgn r) (seeds 18060) :=
  moveClause r 18060 (sparseMask 0x127257d2585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5042 r) rfl
  let h2 := neg h (eq149 r) rfl
  (r.wit 4 (by decide)).1 9 5 h0 h1 (swap r 5 9 h2)

theorem seed18061 (r : Model) : Yes (asgn r) (seeds 18061) :=
  moveClause r 18061 (sparseMask 0x153257f2585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5043 r) rfl
  let h2 := neg h (eq171 r) rfl
  (r.wit 4 (by decide)).1 9 6 h0 h1 (swap r 6 9 h2)

theorem seed18062 (r : Model) : Yes (asgn r) (seeds 18062) :=
  moveClause r 18062 (sparseMask 0x17925812585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5044 r) rfl
  let h2 := neg h (eq190 r) rfl
  (r.wit 4 (by decide)).1 9 7 h0 h1 (swap r 7 9 h2)

theorem seed18063 (r : Model) : Yes (asgn r) (seeds 18063) :=
  moveClause r 18063 (sparseMask 0x19925832585) (by decide +kernel) fun h =>
  let h0 := neg h (eq5046 r) rfl
  let h1 := neg h (eq5045 r) rfl
  let h2 := neg h (eq206 r) rfl
  (r.wit 4 (by decide)).1 9 8 h0 h1 (swap r 8 9 h2)

theorem seed18064 (r : Model) : Yes (asgn r) (seeds 18064) :=
  moveClause r 18064 (sparseMask 0x5272587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq661 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 10 h0 ⟨(swap r 4 10 h1.2),h1.1⟩

theorem seed18065 (r : Model) : Yes (asgn r) (seeds 18065) :=
  moveClause r 18065 (sparseMask 0x1132588) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 ((r.wit 4 (by decide)).2.2.1 10 h0)

theorem seed18066 (r : Model) : Yes (asgn r) (seeds 18066) :=
  moveClause r 18066 (sparseMask 0xccc263d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5138 r) rfl
  let h1 := pos h (eq1639 r) rfl
  h1 h0.1

theorem seed18067 (r : Model) : Yes (asgn r) (seeds 18067) :=
  moveClause r 18067 (sparseMask 0x2574263d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5138 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed18068 (r : Model) : Yes (asgn r) (seeds 18068) :=
  moveClause r 18068 (sparseMask 0xccb2573263e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5138 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18069 (r : Model) : Yes (asgn r) (seeds 18069) :=
  moveClause r 18069 (sparseMask 0xa4e263f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5139 r) rfl
  let h1 := pos h (eq1320 r) rfl
  h1 h0.1

theorem seed18070 (r : Model) : Yes (asgn r) (seeds 18070) :=
  moveClause r 18070 (sparseMask 0x2576263f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5139 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed18071 (r : Model) : Yes (asgn r) (seeds 18071) :=
  moveClause r 18071 (sparseMask 0xa4d25752640) (by decide +kernel) fun h =>
  let h0 := pos h (eq5139 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18072 (r : Model) : Yes (asgn r) (seeds 18072) :=
  moveClause r 18072 (sparseMask 0xab42641) (by decide +kernel) fun h =>
  let h0 := neg h (eq5140 r) rfl
  let h1 := pos h (eq1371 r) rfl
  h1 h0.1

theorem seed18073 (r : Model) : Yes (asgn r) (seeds 18073) :=
  moveClause r 18073 (sparseMask 0x25782641) (by decide +kernel) fun h =>
  let h0 := neg h (eq5140 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed18074 (r : Model) : Yes (asgn r) (seeds 18074) :=
  moveClause r 18074 (sparseMask 0xab325772642) (by decide +kernel) fun h =>
  let h0 := pos h (eq5140 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18075 (r : Model) : Yes (asgn r) (seeds 18075) :=
  moveClause r 18075 (sparseMask 0xb162643) (by decide +kernel) fun h =>
  let h0 := neg h (eq5141 r) rfl
  let h1 := pos h (eq1420 r) rfl
  h1 h0.1

theorem seed18076 (r : Model) : Yes (asgn r) (seeds 18076) :=
  moveClause r 18076 (sparseMask 0x257a2643) (by decide +kernel) fun h =>
  let h0 := neg h (eq5141 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed18077 (r : Model) : Yes (asgn r) (seeds 18077) :=
  moveClause r 18077 (sparseMask 0xb1525792644) (by decide +kernel) fun h =>
  let h0 := pos h (eq5141 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18078 (r : Model) : Yes (asgn r) (seeds 18078) :=
  moveClause r 18078 (sparseMask 0x257c2645) (by decide +kernel) fun h =>
  let h0 := neg h (eq5142 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed18079 (r : Model) : Yes (asgn r) (seeds 18079) :=
  moveClause r 18079 (sparseMask 0x9722647) (by decide +kernel) fun h =>
  let h0 := neg h (eq5143 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.1

theorem seed18080 (r : Model) : Yes (asgn r) (seeds 18080) :=
  moveClause r 18080 (sparseMask 0x257e2647) (by decide +kernel) fun h =>
  let h0 := neg h (eq5143 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed18081 (r : Model) : Yes (asgn r) (seeds 18081) :=
  moveClause r 18081 (sparseMask 0x971257d2648) (by decide +kernel) fun h =>
  let h0 := pos h (eq5143 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18082 (r : Model) : Yes (asgn r) (seeds 18082) :=
  moveClause r 18082 (sparseMask 0x9762649) (by decide +kernel) fun h =>
  let h0 := neg h (eq5144 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.1

theorem seed18083 (r : Model) : Yes (asgn r) (seeds 18083) :=
  moveClause r 18083 (sparseMask 0x25802649) (by decide +kernel) fun h =>
  let h0 := neg h (eq5144 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed18084 (r : Model) : Yes (asgn r) (seeds 18084) :=
  moveClause r 18084 (sparseMask 0x975257f264a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5144 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18085 (r : Model) : Yes (asgn r) (seeds 18085) :=
  moveClause r 18085 (sparseMask 0x97a264b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5145 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.1

theorem seed18086 (r : Model) : Yes (asgn r) (seeds 18086) :=
  moveClause r 18086 (sparseMask 0x2582264b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5145 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed18087 (r : Model) : Yes (asgn r) (seeds 18087) :=
  moveClause r 18087 (sparseMask 0x9792581264c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5145 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18088 (r : Model) : Yes (asgn r) (seeds 18088) :=
  moveClause r 18088 (sparseMask 0x97e264d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5146 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.1

theorem seed18089 (r : Model) : Yes (asgn r) (seeds 18089) :=
  moveClause r 18089 (sparseMask 0x2584264d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5146 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed18090 (r : Model) : Yes (asgn r) (seeds 18090) :=
  moveClause r 18090 (sparseMask 0x97d2583264e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5146 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18091 (r : Model) : Yes (asgn r) (seeds 18091) :=
  moveClause r 18091 (sparseMask 0x982264f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5147 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.1

theorem seed18092 (r : Model) : Yes (asgn r) (seeds 18092) :=
  moveClause r 18092 (sparseMask 0x2586264f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5147 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed18093 (r : Model) : Yes (asgn r) (seeds 18093) :=
  moveClause r 18093 (sparseMask 0x98125852650) (by decide +kernel) fun h =>
  let h0 := pos h (eq5147 r) rfl
  let h1 := neg h (eq1218 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18094 (r : Model) : Yes (asgn r) (seeds 18094) :=
  moveClause r 18094 (sparseMask 0x2588263e26402642264426462648264a264c264e2650) (by decide +kernel) fun h =>
  let h0 := pos h (eq5047 r) rfl
  let h1 := pos h (eq5138 r) rfl
  let h2 := pos h (eq5139 r) rfl
  let h3 := pos h (eq5140 r) rfl
  let h4 := pos h (eq5141 r) rfl
  let h5 := pos h (eq5142 r) rfl
  let h6 := pos h (eq5143 r) rfl
  let h7 := pos h (eq5144 r) rfl
  let h8 := pos h (eq5145 r) rfl
  let h9 := pos h (eq5146 r) rfl
  let h10 := pos h (eq5147 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 10 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact h10 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 10 b.1

theorem seed18095 (r : Model) : Yes (asgn r) (seeds 18095) :=
  moveClause r 18095 (sparseMask 0x6125732587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq50 r) rfl
  (r.wit 4 (by decide)).1 10 0 h0 h1 (swap r 0 10 h2)

theorem seed18096 (r : Model) : Yes (asgn r) (seeds 18096) :=
  moveClause r 18096 (sparseMask 0x2725752587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5038 r) rfl
  let h2 := neg h (eq21 r) rfl
  (r.wit 4 (by decide)).1 10 1 h0 h1 (swap r 1 10 h2)

theorem seed18097 (r : Model) : Yes (asgn r) (seeds 18097) :=
  moveClause r 18097 (sparseMask 0x8525772587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5039 r) rfl
  let h2 := neg h (eq68 r) rfl
  (r.wit 4 (by decide)).1 10 2 h0 h1 (swap r 2 10 h2)

theorem seed18098 (r : Model) : Yes (asgn r) (seeds 18098) :=
  moveClause r 18098 (sparseMask 0xbf25792587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5040 r) rfl
  let h2 := neg h (eq97 r) rfl
  (r.wit 4 (by decide)).1 10 3 h0 h1 (swap r 3 10 h2)

theorem seed18099 (r : Model) : Yes (asgn r) (seeds 18099) :=
  moveClause r 18099 (sparseMask 0x12b257d2587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5042 r) rfl
  let h2 := neg h (eq151 r) rfl
  (r.wit 4 (by decide)).1 10 5 h0 h1 (swap r 5 10 h2)

theorem seed18100 (r : Model) : Yes (asgn r) (seeds 18100) :=
  moveClause r 18100 (sparseMask 0x157257f2587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5043 r) rfl
  let h2 := neg h (eq173 r) rfl
  (r.wit 4 (by decide)).1 10 6 h0 h1 (swap r 6 10 h2)

theorem seed18101 (r : Model) : Yes (asgn r) (seeds 18101) :=
  moveClause r 18101 (sparseMask 0x17d25812587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5044 r) rfl
  let h2 := neg h (eq192 r) rfl
  (r.wit 4 (by decide)).1 10 7 h0 h1 (swap r 7 10 h2)

theorem seed18102 (r : Model) : Yes (asgn r) (seeds 18102) :=
  moveClause r 18102 (sparseMask 0x19d25832587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5045 r) rfl
  let h2 := neg h (eq208 r) rfl
  (r.wit 4 (by decide)).1 10 8 h0 h1 (swap r 8 10 h2)

theorem seed18103 (r : Model) : Yes (asgn r) (seeds 18103) :=
  moveClause r 18103 (sparseMask 0x1b725852587) (by decide +kernel) fun h =>
  let h0 := neg h (eq5047 r) rfl
  let h1 := neg h (eq5046 r) rfl
  let h2 := neg h (eq221 r) rfl
  (r.wit 4 (by decide)).1 10 9 h0 h1 (swap r 9 10 h2)

theorem seed18104 (r : Model) : Yes (asgn r) (seeds 18104) :=
  moveClause r 18104 (sparseMask 0x3201de02f2040005080688069e06b206c406d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq26 r) rfl
  let h1 := pos h (eq240 r) rfl
  let h2 := pos h (eq378 r) rfl
  let h3 := pos h (eq513 r) rfl
  let h4 := pos h (eq645 r) rfl
  let h5 := pos h (eq837 r) rfl
  let h6 := pos h (eq848 r) rfl
  let h7 := pos h (eq858 r) rfl
  let h8 := pos h (eq867 r) rfl
  let h9 := pos h (eq874 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 5
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact r.q.gir 5 (r.q.sub 5 5 h)
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed18105 (r : Model) : Yes (asgn r) (seeds 18105) :=
  moveClause r 18105 (sparseMask 0x8002e008c00c60100) (by decide +kernel) fun h =>
  let h0 := pos h (eq5 r) rfl
  let h1 := pos h (eq24 r) rfl
  let h2 := pos h (eq71 r) rfl
  let h3 := pos h (eq100 r) rfl
  let h4 := pos h (eq129 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 5 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18106 (r : Model) : Yes (asgn r) (seeds 18106) :=
  moveClause r 18106 (sparseMask 0x3c01e402f80406050e060807720784079407a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq31 r) rfl
  let h1 := pos h (eq243 r) rfl
  let h2 := pos h (eq381 r) rfl
  let h3 := pos h (eq516 r) rfl
  let h4 := pos h (eq648 r) rfl
  let h5 := pos h (eq773 r) rfl
  let h6 := pos h (eq954 r) rfl
  let h7 := pos h (eq963 r) rfl
  let h8 := pos h (eq971 r) rfl
  let h9 := pos h (eq977 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 6
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact r.q.gir 6 (r.q.sub 6 6 h)
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed18107 (r : Model) : Yes (asgn r) (seeds 18107) :=
  moveClause r 18107 (sparseMask 0xe0038009000ca0104) (by decide +kernel) fun h =>
  let h0 := pos h (eq8 r) rfl
  let h1 := pos h (eq29 r) rfl
  let h2 := pos h (eq73 r) rfl
  let h3 := pos h (eq102 r) rfl
  let h4 := pos h (eq131 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 6 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18108 (r : Model) : Yes (asgn r) (seeds 18108) :=
  moveClause r 18108 (sparseMask 0x4601ea02fe040c0514060e06ec0840084e0858) (by decide +kernel) fun h =>
  let h0 := pos h (eq36 r) rfl
  let h1 := pos h (eq246 r) rfl
  let h2 := pos h (eq384 r) rfl
  let h3 := pos h (eq519 r) rfl
  let h4 := pos h (eq651 r) rfl
  let h5 := pos h (eq776 r) rfl
  let h6 := pos h (eq887 r) rfl
  let h7 := pos h (eq1057 r) rfl
  let h8 := pos h (eq1064 r) rfl
  let h9 := pos h (eq1069 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 7
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact r.q.gir 7 (r.q.sub 7 7 h)
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed18109 (r : Model) : Yes (asgn r) (seeds 18109) :=
  moveClause r 18109 (sparseMask 0x140042009400ce0108) (by decide +kernel) fun h =>
  let h0 := pos h (eq11 r) rfl
  let h1 := pos h (eq34 r) rfl
  let h2 := pos h (eq75 r) rfl
  let h3 := pos h (eq104 r) rfl
  let h4 := pos h (eq133 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 7 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18110 (r : Model) : Yes (asgn r) (seeds 18110) :=
  moveClause r 18110 (sparseMask 0x5001f003040412051a061406f207ba08f208f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq41 r) rfl
  let h1 := pos h (eq249 r) rfl
  let h2 := pos h (eq387 r) rfl
  let h3 := pos h (eq522 r) rfl
  let h4 := pos h (eq654 r) rfl
  let h5 := pos h (eq779 r) rfl
  let h6 := pos h (eq890 r) rfl
  let h7 := pos h (eq990 r) rfl
  let h8 := pos h (eq1146 r) rfl
  let h9 := pos h (eq1149 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 8
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact r.q.gir 8 (r.q.sub 8 8 h)
    · exact h8 h
    · exact h9 h

theorem seed18111 (r : Model) : Yes (asgn r) (seeds 18111) :=
  moveClause r 18111 (sparseMask 0x1a004c009800d2010c) (by decide +kernel) fun h =>
  let h0 := pos h (eq14 r) rfl
  let h1 := pos h (eq39 r) rfl
  let h2 := pos h (eq77 r) rfl
  let h3 := pos h (eq106 r) rfl
  let h4 := pos h (eq135 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 8 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18112 (r : Model) : Yes (asgn r) (seeds 18112) :=
  moveClause r 18112 (sparseMask 0x5a01f6030a04180520061a06f807c008720970) (by decide +kernel) fun h =>
  let h0 := pos h (eq46 r) rfl
  let h1 := pos h (eq252 r) rfl
  let h2 := pos h (eq390 r) rfl
  let h3 := pos h (eq525 r) rfl
  let h4 := pos h (eq657 r) rfl
  let h5 := pos h (eq782 r) rfl
  let h6 := pos h (eq893 r) rfl
  let h7 := pos h (eq993 r) rfl
  let h8 := pos h (eq1082 r) rfl
  let h9 := pos h (eq1209 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 9
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact r.q.gir 9 (r.q.sub 9 9 h)
    · exact h9 h

theorem seed18113 (r : Model) : Yes (asgn r) (seeds 18113) :=
  moveClause r 18113 (sparseMask 0x200056009c00d60110) (by decide +kernel) fun h =>
  let h0 := pos h (eq17 r) rfl
  let h1 := pos h (eq44 r) rfl
  let h2 := pos h (eq79 r) rfl
  let h3 := pos h (eq108 r) rfl
  let h4 := pos h (eq137 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 9 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18114 (r : Model) : Yes (asgn r) (seeds 18114) :=
  moveClause r 18114 (sparseMask 0x6401fc0310041e0526062006fe07c60878090e) (by decide +kernel) fun h =>
  let h0 := pos h (eq51 r) rfl
  let h1 := pos h (eq255 r) rfl
  let h2 := pos h (eq393 r) rfl
  let h3 := pos h (eq528 r) rfl
  let h4 := pos h (eq660 r) rfl
  let h5 := pos h (eq785 r) rfl
  let h6 := pos h (eq896 r) rfl
  let h7 := pos h (eq996 r) rfl
  let h8 := pos h (eq1085 r) rfl
  let h9 := pos h (eq1160 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 10
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h
    · exact r.q.gir 10 (r.q.sub 10 10 h)

theorem seed18115 (r : Model) : Yes (asgn r) (seeds 18115) :=
  moveClause r 18115 (sparseMask 0x26006000a000da0114) (by decide +kernel) fun h =>
  let h0 := pos h (eq20 r) rfl
  let h1 := pos h (eq49 r) rfl
  let h2 := pos h (eq81 r) rfl
  let h3 := pos h (eq110 r) rfl
  let h4 := pos h (eq139 r) rfl
  by
    obtain ⟨x,hx,h⟩ := r.q.above 10 (by decide)
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem seed18116 (r : Model) : Yes (asgn r) (seeds 18116) :=
  moveClause r 18116 (sparseMask 0x9e12651) (by decide +kernel) fun h =>
  let h0 := neg h (eq5148 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.1 h1

theorem seed18117 (r : Model) : Yes (asgn r) (seeds 18117) :=
  moveClause r 18117 (sparseMask 0xa5d2653) (by decide +kernel) fun h =>
  let h0 := neg h (eq5149 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.1 h1

theorem seed18118 (r : Model) : Yes (asgn r) (seeds 18118) :=
  moveClause r 18118 (sparseMask 0xac12655) (by decide +kernel) fun h =>
  let h0 := neg h (eq5150 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.1 h1

theorem seed18119 (r : Model) : Yes (asgn r) (seeds 18119) :=
  moveClause r 18119 (sparseMask 0xa82655) (by decide +kernel) fun h =>
  let h0 := neg h (eq5150 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed18120 (r : Model) : Yes (asgn r) (seeds 18120) :=
  moveClause r 18120 (sparseMask 0xe22657) (by decide +kernel) fun h =>
  let h0 := neg h (eq5151 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 h0.2

theorem seed18121 (r : Model) : Yes (asgn r) (seeds 18121) :=
  moveClause r 18121 (sparseMask 0x302659) (by decide +kernel) fun h =>
  let h0 := neg h (eq5152 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed18122 (r : Model) : Yes (asgn r) (seeds 18122) :=
  moveClause r 18122 (sparseMask 0x3a265b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5153 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed18123 (r : Model) : Yes (asgn r) (seeds 18123) :=
  moveClause r 18123 (sparseMask 0xc0b265d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5154 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.1 h1

theorem seed18124 (r : Model) : Yes (asgn r) (seeds 18124) :=
  moveClause r 18124 (sparseMask 0x44265d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5154 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed18125 (r : Model) : Yes (asgn r) (seeds 18125) :=
  moveClause r 18125 (sparseMask 0xc4d265f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5155 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.1 h1

theorem seed18126 (r : Model) : Yes (asgn r) (seeds 18126) :=
  moveClause r 18126 (sparseMask 0x4e265f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5155 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed18127 (r : Model) : Yes (asgn r) (seeds 18127) :=
  moveClause r 18127 (sparseMask 0xc8d2661) (by decide +kernel) fun h =>
  let h0 := neg h (eq5156 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.1 h1

theorem seed18128 (r : Model) : Yes (asgn r) (seeds 18128) :=
  moveClause r 18128 (sparseMask 0x582661) (by decide +kernel) fun h =>
  let h0 := neg h (eq5156 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed18129 (r : Model) : Yes (asgn r) (seeds 18129) :=
  moveClause r 18129 (sparseMask 0x622663) (by decide +kernel) fun h =>
  let h0 := neg h (eq5157 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2

theorem seed18131 (r : Model) : Yes (asgn r) (seeds 18131) :=
  moveClause r 18131 (sparseMask 0xa4f2665) (by decide +kernel) fun h =>
  let h0 := neg h (eq5158 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.1 h1

theorem seed18132 (r : Model) : Yes (asgn r) (seeds 18132) :=
  moveClause r 18132 (sparseMask 0x9e32667) (by decide +kernel) fun h =>
  let h0 := neg h (eq5159 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.1 h1

theorem seed18133 (r : Model) : Yes (asgn r) (seeds 18133) :=
  moveClause r 18133 (sparseMask 0x2062667) (by decide +kernel) fun h =>
  let h0 := neg h (eq5159 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 h0.2

theorem seed18134 (r : Model) : Yes (asgn r) (seeds 18134) :=
  moveClause r 18134 (sparseMask 0x9f92669) (by decide +kernel) fun h =>
  let h0 := neg h (eq5160 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.1 h1

theorem seed18135 (r : Model) : Yes (asgn r) (seeds 18135) :=
  moveClause r 18135 (sparseMask 0x2282669) (by decide +kernel) fun h =>
  let h0 := neg h (eq5160 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed18136 (r : Model) : Yes (asgn r) (seeds 18136) :=
  moveClause r 18136 (sparseMask 0xa0d266b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5161 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.1 h1

theorem seed18137 (r : Model) : Yes (asgn r) (seeds 18137) :=
  moveClause r 18137 (sparseMask 0x24a266b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5161 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 h0.2

theorem seed18138 (r : Model) : Yes (asgn r) (seeds 18138) :=
  moveClause r 18138 (sparseMask 0xa1d266d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5162 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.1 h1

theorem seed18139 (r : Model) : Yes (asgn r) (seeds 18139) :=
  moveClause r 18139 (sparseMask 0xa266d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5162 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed18140 (r : Model) : Yes (asgn r) (seeds 18140) :=
  moveClause r 18140 (sparseMask 0x10266f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5163 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed18141 (r : Model) : Yes (asgn r) (seeds 18141) :=
  moveClause r 18141 (sparseMask 0xa372671) (by decide +kernel) fun h =>
  let h0 := neg h (eq5164 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.1 h1

theorem seed18142 (r : Model) : Yes (asgn r) (seeds 18142) :=
  moveClause r 18142 (sparseMask 0x162671) (by decide +kernel) fun h =>
  let h0 := neg h (eq5164 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed18143 (r : Model) : Yes (asgn r) (seeds 18143) :=
  moveClause r 18143 (sparseMask 0x1c2673) (by decide +kernel) fun h =>
  let h0 := neg h (eq5165 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed18144 (r : Model) : Yes (asgn r) (seeds 18144) :=
  moveClause r 18144 (sparseMask 0xa492675) (by decide +kernel) fun h =>
  let h0 := neg h (eq5166 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.1 h1

theorem seed18145 (r : Model) : Yes (asgn r) (seeds 18145) :=
  moveClause r 18145 (sparseMask 0x222675) (by decide +kernel) fun h =>
  let h0 := neg h (eq5166 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed18146 (r : Model) : Yes (asgn r) (seeds 18146) :=
  moveClause r 18146 (sparseMask 0xa4d2677) (by decide +kernel) fun h =>
  let h0 := neg h (eq5167 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.1 h1

theorem seed18147 (r : Model) : Yes (asgn r) (seeds 18147) :=
  moveClause r 18147 (sparseMask 0x282677) (by decide +kernel) fun h =>
  let h0 := neg h (eq5167 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2

theorem seed18149 (r : Model) : Yes (asgn r) (seeds 18149) :=
  moveClause r 18149 (sparseMask 0x9d12679) (by decide +kernel) fun h =>
  let h0 := neg h (eq5168 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.1 h1

theorem seed18150 (r : Model) : Yes (asgn r) (seeds 18150) :=
  moveClause r 18150 (sparseMask 0xa5f267b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5169 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.1 h1

theorem seed18151 (r : Model) : Yes (asgn r) (seeds 18151) :=
  moveClause r 18151 (sparseMask 0x206267b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5169 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 h0.2

theorem seed18152 (r : Model) : Yes (asgn r) (seeds 18152) :=
  moveClause r 18152 (sparseMask 0xa6d267d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5170 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.1 h1

theorem seed18153 (r : Model) : Yes (asgn r) (seeds 18153) :=
  moveClause r 18153 (sparseMask 0x336267d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5170 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 h0.2

theorem seed18154 (r : Model) : Yes (asgn r) (seeds 18154) :=
  moveClause r 18154 (sparseMask 0xa7d267f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5171 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.1 h1

theorem seed18155 (r : Model) : Yes (asgn r) (seeds 18155) :=
  moveClause r 18155 (sparseMask 0x358267f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5171 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 h0.2

theorem seed18156 (r : Model) : Yes (asgn r) (seeds 18156) :=
  moveClause r 18156 (sparseMask 0xa8b2681) (by decide +kernel) fun h =>
  let h0 := neg h (eq5172 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.1 h1

theorem seed18157 (r : Model) : Yes (asgn r) (seeds 18157) :=
  moveClause r 18157 (sparseMask 0x722681) (by decide +kernel) fun h =>
  let h0 := neg h (eq5172 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed18158 (r : Model) : Yes (asgn r) (seeds 18158) :=
  moveClause r 18158 (sparseMask 0x762683) (by decide +kernel) fun h =>
  let h0 := neg h (eq5173 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed18159 (r : Model) : Yes (asgn r) (seeds 18159) :=
  moveClause r 18159 (sparseMask 0x7a2685) (by decide +kernel) fun h =>
  let h0 := neg h (eq5174 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed18160 (r : Model) : Yes (asgn r) (seeds 18160) :=
  moveClause r 18160 (sparseMask 0xaa92687) (by decide +kernel) fun h =>
  let h0 := neg h (eq5175 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.1 h1

theorem seed18161 (r : Model) : Yes (asgn r) (seeds 18161) :=
  moveClause r 18161 (sparseMask 0x7e2687) (by decide +kernel) fun h =>
  let h0 := neg h (eq5175 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed18162 (r : Model) : Yes (asgn r) (seeds 18162) :=
  moveClause r 18162 (sparseMask 0xaaf2689) (by decide +kernel) fun h =>
  let h0 := neg h (eq5176 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.1 h1

theorem seed18163 (r : Model) : Yes (asgn r) (seeds 18163) :=
  moveClause r 18163 (sparseMask 0x822689) (by decide +kernel) fun h =>
  let h0 := neg h (eq5176 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed18164 (r : Model) : Yes (asgn r) (seeds 18164) :=
  moveClause r 18164 (sparseMask 0xab3268b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5177 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.1 h1

theorem seed18165 (r : Model) : Yes (asgn r) (seeds 18165) :=
  moveClause r 18165 (sparseMask 0x86268b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5177 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed18167 (r : Model) : Yes (asgn r) (seeds 18167) :=
  moveClause r 18167 (sparseMask 0x9e9268d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5178 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.1 h1

theorem seed18168 (r : Model) : Yes (asgn r) (seeds 18168) :=
  moveClause r 18168 (sparseMask 0xa8268d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5178 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed18169 (r : Model) : Yes (asgn r) (seeds 18169) :=
  moveClause r 18169 (sparseMask 0xac3268f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5179 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.1 h1

theorem seed18170 (r : Model) : Yes (asgn r) (seeds 18170) :=
  moveClause r 18170 (sparseMask 0x228268f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5179 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed18171 (r : Model) : Yes (asgn r) (seeds 18171) :=
  moveClause r 18171 (sparseMask 0xad12691) (by decide +kernel) fun h =>
  let h0 := neg h (eq5180 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.1 h1

theorem seed18172 (r : Model) : Yes (asgn r) (seeds 18172) :=
  moveClause r 18172 (sparseMask 0x3362691) (by decide +kernel) fun h =>
  let h0 := neg h (eq5180 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 h0.2

theorem seed18173 (r : Model) : Yes (asgn r) (seeds 18173) :=
  moveClause r 18173 (sparseMask 0xadf2693) (by decide +kernel) fun h =>
  let h0 := neg h (eq5181 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.1 h1

theorem seed18174 (r : Model) : Yes (asgn r) (seeds 18174) :=
  moveClause r 18174 (sparseMask 0x4602693) (by decide +kernel) fun h =>
  let h0 := neg h (eq5181 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 h0.2

theorem seed18175 (r : Model) : Yes (asgn r) (seeds 18175) :=
  moveClause r 18175 (sparseMask 0xaed2695) (by decide +kernel) fun h =>
  let h0 := neg h (eq5182 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.1 h1

theorem seed18176 (r : Model) : Yes (asgn r) (seeds 18176) :=
  moveClause r 18176 (sparseMask 0xac2695) (by decide +kernel) fun h =>
  let h0 := neg h (eq5182 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed18177 (r : Model) : Yes (asgn r) (seeds 18177) :=
  moveClause r 18177 (sparseMask 0xaf92697) (by decide +kernel) fun h =>
  let h0 := neg h (eq5183 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.1 h1

theorem seed18178 (r : Model) : Yes (asgn r) (seeds 18178) :=
  moveClause r 18178 (sparseMask 0xb02697) (by decide +kernel) fun h =>
  let h0 := neg h (eq5183 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed18179 (r : Model) : Yes (asgn r) (seeds 18179) :=
  moveClause r 18179 (sparseMask 0xb032699) (by decide +kernel) fun h =>
  let h0 := neg h (eq5184 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.1 h1

end ElevenFiveSAT
