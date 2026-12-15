import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed17100 (r : Model) : Yes (asgn r) (seeds 17100) :=
  moveClause r 17100 (sparseMask 0x1f123c723f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4843 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17101 (r : Model) : Yes (asgn r) (seeds 17101) :=
  moveClause r 17101 (sparseMask 0x1f823f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4844 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.1

theorem seed17102 (r : Model) : Yes (asgn r) (seeds 17102) :=
  moveClause r 17102 (sparseMask 0x23ca23f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4844 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17103 (r : Model) : Yes (asgn r) (seeds 17103) :=
  moveClause r 17103 (sparseMask 0x1f723c923f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4844 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17104 (r : Model) : Yes (asgn r) (seeds 17104) :=
  moveClause r 17104 (sparseMask 0x1fe23f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4845 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.1

theorem seed17105 (r : Model) : Yes (asgn r) (seeds 17105) :=
  moveClause r 17105 (sparseMask 0x23cc23f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4845 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17106 (r : Model) : Yes (asgn r) (seeds 17106) :=
  moveClause r 17106 (sparseMask 0x1fd23cb23f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4845 r) rfl
  let h1 := neg h (eq256 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17107 (r : Model) : Yes (asgn r) (seeds 17107) :=
  moveClause r 17107 (sparseMask 0x23ba23e223e423e623e823ea23ec23ee23f023f223f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4816 r) rfl
  let h1 := pos h (eq4836 r) rfl
  let h2 := pos h (eq4837 r) rfl
  let h3 := pos h (eq4838 r) rfl
  let h4 := pos h (eq4839 r) rfl
  let h5 := pos h (eq4840 r) rfl
  let h6 := pos h (eq4841 r) rfl
  let h7 := pos h (eq4842 r) rfl
  let h8 := pos h (eq4843 r) rfl
  let h9 := pos h (eq4844 r) rfl
  let h10 := pos h (eq4845 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 1 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 1 b.1
    · exact h2 ⟨⟨b.2,(swap r 2 1 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 1 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 1 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 1 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 1 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 1 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 1 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 1 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 1 b.1)⟩,t⟩

theorem seed17108 (r : Model) : Yes (asgn r) (seeds 17108) :=
  moveClause r 17108 (sparseMask 0x323b723b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4816 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq3 r) rfl
  (r.wit 2 (by decide)).1 1 0 h0 h1 (swap r 0 1 h2)

theorem seed17109 (r : Model) : Yes (asgn r) (seeds 17109) :=
  moveClause r 17109 (sparseMask 0xad123bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4818 r) rfl
  let h1 := neg h (eq1386 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 3 h0 ⟨(swap r 2 3 h1.2),h1.1⟩

theorem seed17110 (r : Model) : Yes (asgn r) (seeds 17110) :=
  moveClause r 17110 (sparseMask 0xac223f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4846 r) rfl
  let h1 := pos h (eq1378 r) rfl
  h1 h0.1

theorem seed17111 (r : Model) : Yes (asgn r) (seeds 17111) :=
  moveClause r 17111 (sparseMask 0x23b823f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4846 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17112 (r : Model) : Yes (asgn r) (seeds 17112) :=
  moveClause r 17112 (sparseMask 0xac123b723f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4846 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17113 (r : Model) : Yes (asgn r) (seeds 17113) :=
  moveClause r 17113 (sparseMask 0x9fa23f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4847 r) rfl
  let h1 := pos h (eq1278 r) rfl
  h1 h0.1

theorem seed17114 (r : Model) : Yes (asgn r) (seeds 17114) :=
  moveClause r 17114 (sparseMask 0x23ba23f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4847 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17115 (r : Model) : Yes (asgn r) (seeds 17115) :=
  moveClause r 17115 (sparseMask 0x9f923b923f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4847 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17116 (r : Model) : Yes (asgn r) (seeds 17116) :=
  moveClause r 17116 (sparseMask 0x23bc23f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4848 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17117 (r : Model) : Yes (asgn r) (seeds 17117) :=
  moveClause r 17117 (sparseMask 0xb4223fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4849 r) rfl
  let h1 := pos h (eq1442 r) rfl
  h1 h0.1

theorem seed17118 (r : Model) : Yes (asgn r) (seeds 17118) :=
  moveClause r 17118 (sparseMask 0x23c023fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4849 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17119 (r : Model) : Yes (asgn r) (seeds 17119) :=
  moveClause r 17119 (sparseMask 0xb4123bf23fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4849 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17120 (r : Model) : Yes (asgn r) (seeds 17120) :=
  moveClause r 17120 (sparseMask 0x40223fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4850 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.1

theorem seed17121 (r : Model) : Yes (asgn r) (seeds 17121) :=
  moveClause r 17121 (sparseMask 0x23c223fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4850 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17122 (r : Model) : Yes (asgn r) (seeds 17122) :=
  moveClause r 17122 (sparseMask 0x40123c123fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq4850 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17123 (r : Model) : Yes (asgn r) (seeds 17123) :=
  moveClause r 17123 (sparseMask 0x40823ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4851 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.1

theorem seed17124 (r : Model) : Yes (asgn r) (seeds 17124) :=
  moveClause r 17124 (sparseMask 0x23c423ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4851 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17125 (r : Model) : Yes (asgn r) (seeds 17125) :=
  moveClause r 17125 (sparseMask 0x40723c32400) (by decide +kernel) fun h =>
  let h0 := pos h (eq4851 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17126 (r : Model) : Yes (asgn r) (seeds 17126) :=
  moveClause r 17126 (sparseMask 0x40e2401) (by decide +kernel) fun h =>
  let h0 := neg h (eq4852 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.1

theorem seed17127 (r : Model) : Yes (asgn r) (seeds 17127) :=
  moveClause r 17127 (sparseMask 0x23c62401) (by decide +kernel) fun h =>
  let h0 := neg h (eq4852 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17128 (r : Model) : Yes (asgn r) (seeds 17128) :=
  moveClause r 17128 (sparseMask 0x40d23c52402) (by decide +kernel) fun h =>
  let h0 := pos h (eq4852 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17129 (r : Model) : Yes (asgn r) (seeds 17129) :=
  moveClause r 17129 (sparseMask 0x4142403) (by decide +kernel) fun h =>
  let h0 := neg h (eq4853 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.1

theorem seed17130 (r : Model) : Yes (asgn r) (seeds 17130) :=
  moveClause r 17130 (sparseMask 0x23c82403) (by decide +kernel) fun h =>
  let h0 := neg h (eq4853 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17131 (r : Model) : Yes (asgn r) (seeds 17131) :=
  moveClause r 17131 (sparseMask 0x41323c72404) (by decide +kernel) fun h =>
  let h0 := pos h (eq4853 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17132 (r : Model) : Yes (asgn r) (seeds 17132) :=
  moveClause r 17132 (sparseMask 0x41a2405) (by decide +kernel) fun h =>
  let h0 := neg h (eq4854 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.1

theorem seed17133 (r : Model) : Yes (asgn r) (seeds 17133) :=
  moveClause r 17133 (sparseMask 0x23ca2405) (by decide +kernel) fun h =>
  let h0 := neg h (eq4854 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17134 (r : Model) : Yes (asgn r) (seeds 17134) :=
  moveClause r 17134 (sparseMask 0x41923c92406) (by decide +kernel) fun h =>
  let h0 := pos h (eq4854 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17135 (r : Model) : Yes (asgn r) (seeds 17135) :=
  moveClause r 17135 (sparseMask 0x4202407) (by decide +kernel) fun h =>
  let h0 := neg h (eq4855 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.1

theorem seed17136 (r : Model) : Yes (asgn r) (seeds 17136) :=
  moveClause r 17136 (sparseMask 0x23cc2407) (by decide +kernel) fun h =>
  let h0 := neg h (eq4855 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17137 (r : Model) : Yes (asgn r) (seeds 17137) :=
  moveClause r 17137 (sparseMask 0x41f23cb2408) (by decide +kernel) fun h =>
  let h0 := pos h (eq4855 r) rfl
  let h1 := neg h (eq529 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17138 (r : Model) : Yes (asgn r) (seeds 17138) :=
  moveClause r 17138 (sparseMask 0x23be23f623f823fa23fc23fe24002402240424062408) (by decide +kernel) fun h =>
  let h0 := pos h (eq4818 r) rfl
  let h1 := pos h (eq4846 r) rfl
  let h2 := pos h (eq4847 r) rfl
  let h3 := pos h (eq4848 r) rfl
  let h4 := pos h (eq4849 r) rfl
  let h5 := pos h (eq4850 r) rfl
  let h6 := pos h (eq4851 r) rfl
  let h7 := pos h (eq4852 r) rfl
  let h8 := pos h (eq4853 r) rfl
  let h9 := pos h (eq4854 r) rfl
  let h10 := pos h (eq4855 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 3 (by decide) h0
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

theorem seed17139 (r : Model) : Yes (asgn r) (seeds 17139) :=
  moveClause r 17139 (sparseMask 0xa723b723bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4818 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq85 r) rfl
  (r.wit 2 (by decide)).1 3 0 h0 h1 (swap r 0 3 h2)

theorem seed17140 (r : Model) : Yes (asgn r) (seeds 17140) :=
  moveClause r 17140 (sparseMask 0x22723b923bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4818 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq277 r) rfl
  (r.wit 2 (by decide)).1 3 1 h0 h1 (swap r 1 3 h2)

theorem seed17141 (r : Model) : Yes (asgn r) (seeds 17141) :=
  moveClause r 17141 (sparseMask 0xb3323bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4819 r) rfl
  let h1 := neg h (eq1435 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 4 h0 ⟨(swap r 2 4 h1.2),h1.1⟩

theorem seed17142 (r : Model) : Yes (asgn r) (seeds 17142) :=
  moveClause r 17142 (sparseMask 0xb242409) (by decide +kernel) fun h =>
  let h0 := neg h (eq4856 r) rfl
  let h1 := pos h (eq1427 r) rfl
  h1 h0.1

theorem seed17143 (r : Model) : Yes (asgn r) (seeds 17143) :=
  moveClause r 17143 (sparseMask 0x23b82409) (by decide +kernel) fun h =>
  let h0 := neg h (eq4856 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17144 (r : Model) : Yes (asgn r) (seeds 17144) :=
  moveClause r 17144 (sparseMask 0xb2323b7240a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4856 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17145 (r : Model) : Yes (asgn r) (seeds 17145) :=
  moveClause r 17145 (sparseMask 0xa0e240b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4857 r) rfl
  let h1 := pos h (eq1288 r) rfl
  h1 h0.1

theorem seed17146 (r : Model) : Yes (asgn r) (seeds 17146) :=
  moveClause r 17146 (sparseMask 0x23ba240b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4857 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17147 (r : Model) : Yes (asgn r) (seeds 17147) :=
  moveClause r 17147 (sparseMask 0xa0d23b9240c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4857 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17148 (r : Model) : Yes (asgn r) (seeds 17148) :=
  moveClause r 17148 (sparseMask 0x23bc240d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4858 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17149 (r : Model) : Yes (asgn r) (seeds 17149) :=
  moveClause r 17149 (sparseMask 0xae0240f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4859 r) rfl
  let h1 := pos h (eq1393 r) rfl
  h1 h0.1

theorem seed17150 (r : Model) : Yes (asgn r) (seeds 17150) :=
  moveClause r 17150 (sparseMask 0x23be240f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4859 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17151 (r : Model) : Yes (asgn r) (seeds 17151) :=
  moveClause r 17151 (sparseMask 0xadf23bd2410) (by decide +kernel) fun h =>
  let h0 := pos h (eq4859 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17152 (r : Model) : Yes (asgn r) (seeds 17152) :=
  moveClause r 17152 (sparseMask 0x50a2411) (by decide +kernel) fun h =>
  let h0 := neg h (eq4860 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.1

theorem seed17153 (r : Model) : Yes (asgn r) (seeds 17153) :=
  moveClause r 17153 (sparseMask 0x23c22411) (by decide +kernel) fun h =>
  let h0 := neg h (eq4860 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17154 (r : Model) : Yes (asgn r) (seeds 17154) :=
  moveClause r 17154 (sparseMask 0x50923c12412) (by decide +kernel) fun h =>
  let h0 := pos h (eq4860 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17155 (r : Model) : Yes (asgn r) (seeds 17155) :=
  moveClause r 17155 (sparseMask 0x5102413) (by decide +kernel) fun h =>
  let h0 := neg h (eq4861 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.1

theorem seed17156 (r : Model) : Yes (asgn r) (seeds 17156) :=
  moveClause r 17156 (sparseMask 0x23c42413) (by decide +kernel) fun h =>
  let h0 := neg h (eq4861 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17157 (r : Model) : Yes (asgn r) (seeds 17157) :=
  moveClause r 17157 (sparseMask 0x50f23c32414) (by decide +kernel) fun h =>
  let h0 := pos h (eq4861 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17158 (r : Model) : Yes (asgn r) (seeds 17158) :=
  moveClause r 17158 (sparseMask 0x5162415) (by decide +kernel) fun h =>
  let h0 := neg h (eq4862 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.1

theorem seed17159 (r : Model) : Yes (asgn r) (seeds 17159) :=
  moveClause r 17159 (sparseMask 0x23c62415) (by decide +kernel) fun h =>
  let h0 := neg h (eq4862 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17160 (r : Model) : Yes (asgn r) (seeds 17160) :=
  moveClause r 17160 (sparseMask 0x51523c52416) (by decide +kernel) fun h =>
  let h0 := pos h (eq4862 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17161 (r : Model) : Yes (asgn r) (seeds 17161) :=
  moveClause r 17161 (sparseMask 0x51c2417) (by decide +kernel) fun h =>
  let h0 := neg h (eq4863 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.1

theorem seed17162 (r : Model) : Yes (asgn r) (seeds 17162) :=
  moveClause r 17162 (sparseMask 0x23c82417) (by decide +kernel) fun h =>
  let h0 := neg h (eq4863 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17163 (r : Model) : Yes (asgn r) (seeds 17163) :=
  moveClause r 17163 (sparseMask 0x51b23c72418) (by decide +kernel) fun h =>
  let h0 := pos h (eq4863 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17164 (r : Model) : Yes (asgn r) (seeds 17164) :=
  moveClause r 17164 (sparseMask 0x5222419) (by decide +kernel) fun h =>
  let h0 := neg h (eq4864 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.1

theorem seed17165 (r : Model) : Yes (asgn r) (seeds 17165) :=
  moveClause r 17165 (sparseMask 0x23ca2419) (by decide +kernel) fun h =>
  let h0 := neg h (eq4864 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17166 (r : Model) : Yes (asgn r) (seeds 17166) :=
  moveClause r 17166 (sparseMask 0x52123c9241a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4864 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17167 (r : Model) : Yes (asgn r) (seeds 17167) :=
  moveClause r 17167 (sparseMask 0x528241b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4865 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.1

theorem seed17168 (r : Model) : Yes (asgn r) (seeds 17168) :=
  moveClause r 17168 (sparseMask 0x23cc241b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4865 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17169 (r : Model) : Yes (asgn r) (seeds 17169) :=
  moveClause r 17169 (sparseMask 0x52723cb241c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4865 r) rfl
  let h1 := neg h (eq661 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17170 (r : Model) : Yes (asgn r) (seeds 17170) :=
  moveClause r 17170 (sparseMask 0x23c0240a240c240e24102412241424162418241a241c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4819 r) rfl
  let h1 := pos h (eq4856 r) rfl
  let h2 := pos h (eq4857 r) rfl
  let h3 := pos h (eq4858 r) rfl
  let h4 := pos h (eq4859 r) rfl
  let h5 := pos h (eq4860 r) rfl
  let h6 := pos h (eq4861 r) rfl
  let h7 := pos h (eq4862 r) rfl
  let h8 := pos h (eq4863 r) rfl
  let h9 := pos h (eq4864 r) rfl
  let h10 := pos h (eq4865 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 4 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 4 b.1
    · exact h5 ⟨⟨b.2,(swap r 5 4 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 4 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 4 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 4 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 4 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 4 b.1)⟩,t⟩

theorem seed17171 (r : Model) : Yes (asgn r) (seeds 17171) :=
  moveClause r 17171 (sparseMask 0xe123b723bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4819 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq114 r) rfl
  (r.wit 2 (by decide)).1 4 0 h0 h1 (swap r 0 4 h2)

theorem seed17172 (r : Model) : Yes (asgn r) (seeds 17172) :=
  moveClause r 17172 (sparseMask 0x24923b923bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4819 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq294 r) rfl
  (r.wit 2 (by decide)).1 4 1 h0 h1 (swap r 1 4 h2)

theorem seed17173 (r : Model) : Yes (asgn r) (seeds 17173) :=
  moveClause r 17173 (sparseMask 0x45f23bd23bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4819 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq561 r) rfl
  (r.wit 2 (by decide)).1 4 3 h0 h1 (swap r 3 4 h2)

theorem seed17174 (r : Model) : Yes (asgn r) (seeds 17174) :=
  moveClause r 17174 (sparseMask 0x2f323c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4820 r) rfl
  let h1 := neg h (eq379 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 5 h0 ⟨(swap r 2 5 h1.2),h1.1⟩

theorem seed17175 (r : Model) : Yes (asgn r) (seeds 17175) :=
  moveClause r 17175 (sparseMask 0x8b23c2) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 5 h0)

theorem seed17176 (r : Model) : Yes (asgn r) (seeds 17176) :=
  moveClause r 17176 (sparseMask 0xb82241d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4866 r) rfl
  let h1 := pos h (eq1474 r) rfl
  h1 h0.1

theorem seed17177 (r : Model) : Yes (asgn r) (seeds 17177) :=
  moveClause r 17177 (sparseMask 0x23b8241d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4866 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17178 (r : Model) : Yes (asgn r) (seeds 17178) :=
  moveClause r 17178 (sparseMask 0xb8123b7241e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4866 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17179 (r : Model) : Yes (asgn r) (seeds 17179) :=
  moveClause r 17179 (sparseMask 0xa1e241f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4867 r) rfl
  let h1 := pos h (eq1296 r) rfl
  h1 h0.1

theorem seed17180 (r : Model) : Yes (asgn r) (seeds 17180) :=
  moveClause r 17180 (sparseMask 0x23ba241f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4867 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17181 (r : Model) : Yes (asgn r) (seeds 17181) :=
  moveClause r 17181 (sparseMask 0xa1d23b92420) (by decide +kernel) fun h =>
  let h0 := pos h (eq4867 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17182 (r : Model) : Yes (asgn r) (seeds 17182) :=
  moveClause r 17182 (sparseMask 0x23bc2421) (by decide +kernel) fun h =>
  let h0 := neg h (eq4868 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17183 (r : Model) : Yes (asgn r) (seeds 17183) :=
  moveClause r 17183 (sparseMask 0xaee2423) (by decide +kernel) fun h =>
  let h0 := neg h (eq4869 r) rfl
  let h1 := pos h (eq1400 r) rfl
  h1 h0.1

theorem seed17184 (r : Model) : Yes (asgn r) (seeds 17184) :=
  moveClause r 17184 (sparseMask 0x23be2423) (by decide +kernel) fun h =>
  let h0 := neg h (eq4869 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17185 (r : Model) : Yes (asgn r) (seeds 17185) :=
  moveClause r 17185 (sparseMask 0xaed23bd2424) (by decide +kernel) fun h =>
  let h0 := pos h (eq4869 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17186 (r : Model) : Yes (asgn r) (seeds 17186) :=
  moveClause r 17186 (sparseMask 0xb4e2425) (by decide +kernel) fun h =>
  let h0 := neg h (eq4870 r) rfl
  let h1 := pos h (eq1448 r) rfl
  h1 h0.1

theorem seed17187 (r : Model) : Yes (asgn r) (seeds 17187) :=
  moveClause r 17187 (sparseMask 0x23c02425) (by decide +kernel) fun h =>
  let h0 := neg h (eq4870 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17188 (r : Model) : Yes (asgn r) (seeds 17188) :=
  moveClause r 17188 (sparseMask 0xb4d23bf2426) (by decide +kernel) fun h =>
  let h0 := pos h (eq4870 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17189 (r : Model) : Yes (asgn r) (seeds 17189) :=
  moveClause r 17189 (sparseMask 0x60a2427) (by decide +kernel) fun h =>
  let h0 := neg h (eq4871 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.1

theorem seed17190 (r : Model) : Yes (asgn r) (seeds 17190) :=
  moveClause r 17190 (sparseMask 0x23c42427) (by decide +kernel) fun h =>
  let h0 := neg h (eq4871 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17191 (r : Model) : Yes (asgn r) (seeds 17191) :=
  moveClause r 17191 (sparseMask 0x60923c32428) (by decide +kernel) fun h =>
  let h0 := pos h (eq4871 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17192 (r : Model) : Yes (asgn r) (seeds 17192) :=
  moveClause r 17192 (sparseMask 0x6102429) (by decide +kernel) fun h =>
  let h0 := neg h (eq4872 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.1

theorem seed17193 (r : Model) : Yes (asgn r) (seeds 17193) :=
  moveClause r 17193 (sparseMask 0x23c62429) (by decide +kernel) fun h =>
  let h0 := neg h (eq4872 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17194 (r : Model) : Yes (asgn r) (seeds 17194) :=
  moveClause r 17194 (sparseMask 0x60f23c5242a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4872 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17195 (r : Model) : Yes (asgn r) (seeds 17195) :=
  moveClause r 17195 (sparseMask 0x616242b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4873 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.1

theorem seed17196 (r : Model) : Yes (asgn r) (seeds 17196) :=
  moveClause r 17196 (sparseMask 0x23c8242b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4873 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17197 (r : Model) : Yes (asgn r) (seeds 17197) :=
  moveClause r 17197 (sparseMask 0x61523c7242c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4873 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17198 (r : Model) : Yes (asgn r) (seeds 17198) :=
  moveClause r 17198 (sparseMask 0x61c242d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4874 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.1

theorem seed17199 (r : Model) : Yes (asgn r) (seeds 17199) :=
  moveClause r 17199 (sparseMask 0x23ca242d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4874 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17200 (r : Model) : Yes (asgn r) (seeds 17200) :=
  moveClause r 17200 (sparseMask 0x61b23c9242e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4874 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17201 (r : Model) : Yes (asgn r) (seeds 17201) :=
  moveClause r 17201 (sparseMask 0x622242f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4875 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.1

theorem seed17202 (r : Model) : Yes (asgn r) (seeds 17202) :=
  moveClause r 17202 (sparseMask 0x23cc242f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4875 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17203 (r : Model) : Yes (asgn r) (seeds 17203) :=
  moveClause r 17203 (sparseMask 0x62123cb2430) (by decide +kernel) fun h =>
  let h0 := pos h (eq4875 r) rfl
  let h1 := neg h (eq786 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17204 (r : Model) : Yes (asgn r) (seeds 17204) :=
  moveClause r 17204 (sparseMask 0x23c2241e24202422242424262428242a242c242e2430) (by decide +kernel) fun h =>
  let h0 := pos h (eq4820 r) rfl
  let h1 := pos h (eq4866 r) rfl
  let h2 := pos h (eq4867 r) rfl
  let h3 := pos h (eq4868 r) rfl
  let h4 := pos h (eq4869 r) rfl
  let h5 := pos h (eq4870 r) rfl
  let h6 := pos h (eq4871 r) rfl
  let h7 := pos h (eq4872 r) rfl
  let h8 := pos h (eq4873 r) rfl
  let h9 := pos h (eq4874 r) rfl
  let h10 := pos h (eq4875 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 5 (by decide) h0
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

theorem seed17205 (r : Model) : Yes (asgn r) (seeds 17205) :=
  moveClause r 17205 (sparseMask 0x2f23b723c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4820 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq25 r) rfl
  (r.wit 2 (by decide)).1 5 0 h0 h1 (swap r 0 5 h2)

theorem seed17206 (r : Model) : Yes (asgn r) (seeds 17206) :=
  moveClause r 17206 (sparseMask 0x923b923c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4820 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq6 r) rfl
  (r.wit 2 (by decide)).1 5 1 h0 h1 (swap r 1 5 h2)

theorem seed17207 (r : Model) : Yes (asgn r) (seeds 17207) :=
  moveClause r 17207 (sparseMask 0xab23bd23c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4820 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq87 r) rfl
  (r.wit 2 (by decide)).1 5 3 h0 h1 (swap r 3 5 h2)

theorem seed17208 (r : Model) : Yes (asgn r) (seeds 17208) :=
  moveClause r 17208 (sparseMask 0xe523bf23c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4820 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq116 r) rfl
  (r.wit 2 (by decide)).1 5 4 h0 h1 (swap r 4 5 h2)

theorem seed17209 (r : Model) : Yes (asgn r) (seeds 17209) :=
  moveClause r 17209 (sparseMask 0x2f923c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq382 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 6 h0 ⟨(swap r 2 6 h1.2),h1.1⟩

theorem seed17210 (r : Model) : Yes (asgn r) (seeds 17210) :=
  moveClause r 17210 (sparseMask 0x8f23c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 6 h0)

theorem seed17211 (r : Model) : Yes (asgn r) (seeds 17211) :=
  moveClause r 17211 (sparseMask 0xbc82431) (by decide +kernel) fun h =>
  let h0 := neg h (eq4876 r) rfl
  let h1 := pos h (eq1509 r) rfl
  h1 h0.1

theorem seed17212 (r : Model) : Yes (asgn r) (seeds 17212) :=
  moveClause r 17212 (sparseMask 0x23b82431) (by decide +kernel) fun h =>
  let h0 := neg h (eq4876 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17213 (r : Model) : Yes (asgn r) (seeds 17213) :=
  moveClause r 17213 (sparseMask 0xbc723b72432) (by decide +kernel) fun h =>
  let h0 := pos h (eq4876 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17214 (r : Model) : Yes (asgn r) (seeds 17214) :=
  moveClause r 17214 (sparseMask 0xa2c2433) (by decide +kernel) fun h =>
  let h0 := neg h (eq4877 r) rfl
  let h1 := pos h (eq1303 r) rfl
  h1 h0.1

theorem seed17215 (r : Model) : Yes (asgn r) (seeds 17215) :=
  moveClause r 17215 (sparseMask 0x23ba2433) (by decide +kernel) fun h =>
  let h0 := neg h (eq4877 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17216 (r : Model) : Yes (asgn r) (seeds 17216) :=
  moveClause r 17216 (sparseMask 0xa2b23b92434) (by decide +kernel) fun h =>
  let h0 := pos h (eq4877 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17217 (r : Model) : Yes (asgn r) (seeds 17217) :=
  moveClause r 17217 (sparseMask 0x23bc2435) (by decide +kernel) fun h =>
  let h0 := neg h (eq4878 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17218 (r : Model) : Yes (asgn r) (seeds 17218) :=
  moveClause r 17218 (sparseMask 0xafa2437) (by decide +kernel) fun h =>
  let h0 := neg h (eq4879 r) rfl
  let h1 := pos h (eq1406 r) rfl
  h1 h0.1

theorem seed17219 (r : Model) : Yes (asgn r) (seeds 17219) :=
  moveClause r 17219 (sparseMask 0x23be2437) (by decide +kernel) fun h =>
  let h0 := neg h (eq4879 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17220 (r : Model) : Yes (asgn r) (seeds 17220) :=
  moveClause r 17220 (sparseMask 0xaf923bd2438) (by decide +kernel) fun h =>
  let h0 := pos h (eq4879 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17221 (r : Model) : Yes (asgn r) (seeds 17221) :=
  moveClause r 17221 (sparseMask 0xb5a2439) (by decide +kernel) fun h =>
  let h0 := neg h (eq4880 r) rfl
  let h1 := pos h (eq1454 r) rfl
  h1 h0.1

theorem seed17222 (r : Model) : Yes (asgn r) (seeds 17222) :=
  moveClause r 17222 (sparseMask 0x23c02439) (by decide +kernel) fun h =>
  let h0 := neg h (eq4880 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17223 (r : Model) : Yes (asgn r) (seeds 17223) :=
  moveClause r 17223 (sparseMask 0xb5923bf243a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4880 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17224 (r : Model) : Yes (asgn r) (seeds 17224) :=
  moveClause r 17224 (sparseMask 0x6e8243b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4881 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.1

theorem seed17225 (r : Model) : Yes (asgn r) (seeds 17225) :=
  moveClause r 17225 (sparseMask 0x23c2243b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4881 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17226 (r : Model) : Yes (asgn r) (seeds 17226) :=
  moveClause r 17226 (sparseMask 0x6e723c1243c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4881 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17227 (r : Model) : Yes (asgn r) (seeds 17227) :=
  moveClause r 17227 (sparseMask 0x6ee243d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4882 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.1

theorem seed17228 (r : Model) : Yes (asgn r) (seeds 17228) :=
  moveClause r 17228 (sparseMask 0x23c6243d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4882 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17229 (r : Model) : Yes (asgn r) (seeds 17229) :=
  moveClause r 17229 (sparseMask 0x6ed23c5243e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4882 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17230 (r : Model) : Yes (asgn r) (seeds 17230) :=
  moveClause r 17230 (sparseMask 0x6f4243f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4883 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.1

theorem seed17231 (r : Model) : Yes (asgn r) (seeds 17231) :=
  moveClause r 17231 (sparseMask 0x23c8243f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4883 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17232 (r : Model) : Yes (asgn r) (seeds 17232) :=
  moveClause r 17232 (sparseMask 0x6f323c72440) (by decide +kernel) fun h =>
  let h0 := pos h (eq4883 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17233 (r : Model) : Yes (asgn r) (seeds 17233) :=
  moveClause r 17233 (sparseMask 0x6fa2441) (by decide +kernel) fun h =>
  let h0 := neg h (eq4884 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.1

theorem seed17234 (r : Model) : Yes (asgn r) (seeds 17234) :=
  moveClause r 17234 (sparseMask 0x23ca2441) (by decide +kernel) fun h =>
  let h0 := neg h (eq4884 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17235 (r : Model) : Yes (asgn r) (seeds 17235) :=
  moveClause r 17235 (sparseMask 0x6f923c92442) (by decide +kernel) fun h =>
  let h0 := pos h (eq4884 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17236 (r : Model) : Yes (asgn r) (seeds 17236) :=
  moveClause r 17236 (sparseMask 0x7002443) (by decide +kernel) fun h =>
  let h0 := neg h (eq4885 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.1

theorem seed17237 (r : Model) : Yes (asgn r) (seeds 17237) :=
  moveClause r 17237 (sparseMask 0x23cc2443) (by decide +kernel) fun h =>
  let h0 := neg h (eq4885 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17238 (r : Model) : Yes (asgn r) (seeds 17238) :=
  moveClause r 17238 (sparseMask 0x6ff23cb2444) (by decide +kernel) fun h =>
  let h0 := pos h (eq4885 r) rfl
  let h1 := neg h (eq897 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17239 (r : Model) : Yes (asgn r) (seeds 17239) :=
  moveClause r 17239 (sparseMask 0x23c42432243424362438243a243c243e244024422444) (by decide +kernel) fun h =>
  let h0 := pos h (eq4821 r) rfl
  let h1 := pos h (eq4876 r) rfl
  let h2 := pos h (eq4877 r) rfl
  let h3 := pos h (eq4878 r) rfl
  let h4 := pos h (eq4879 r) rfl
  let h5 := pos h (eq4880 r) rfl
  let h6 := pos h (eq4881 r) rfl
  let h7 := pos h (eq4882 r) rfl
  let h8 := pos h (eq4883 r) rfl
  let h9 := pos h (eq4884 r) rfl
  let h10 := pos h (eq4885 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 6 (by decide) h0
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

theorem seed17240 (r : Model) : Yes (asgn r) (seeds 17240) :=
  moveClause r 17240 (sparseMask 0x3923b723c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq30 r) rfl
  (r.wit 2 (by decide)).1 6 0 h0 h1 (swap r 0 6 h2)

theorem seed17241 (r : Model) : Yes (asgn r) (seeds 17241) :=
  moveClause r 17241 (sparseMask 0xf23b923c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq9 r) rfl
  (r.wit 2 (by decide)).1 6 1 h0 h1 (swap r 1 6 h2)

theorem seed17242 (r : Model) : Yes (asgn r) (seeds 17242) :=
  moveClause r 17242 (sparseMask 0xaf23bd23c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq89 r) rfl
  (r.wit 2 (by decide)).1 6 3 h0 h1 (swap r 3 6 h2)

theorem seed17243 (r : Model) : Yes (asgn r) (seeds 17243) :=
  moveClause r 17243 (sparseMask 0xe923bf23c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq118 r) rfl
  (r.wit 2 (by decide)).1 6 4 h0 h1 (swap r 4 6 h2)

theorem seed17244 (r : Model) : Yes (asgn r) (seeds 17244) :=
  moveClause r 17244 (sparseMask 0x11b23c123c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4821 r) rfl
  let h1 := neg h (eq4820 r) rfl
  let h2 := neg h (eq143 r) rfl
  (r.wit 2 (by decide)).1 6 5 h0 h1 (swap r 5 6 h2)

theorem seed17245 (r : Model) : Yes (asgn r) (seeds 17245) :=
  moveClause r 17245 (sparseMask 0x2ff23c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq385 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 7 h0 ⟨(swap r 2 7 h1.2),h1.1⟩

theorem seed17246 (r : Model) : Yes (asgn r) (seeds 17246) :=
  moveClause r 17246 (sparseMask 0x9323c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 7 h0)

theorem seed17247 (r : Model) : Yes (asgn r) (seeds 17247) :=
  moveClause r 17247 (sparseMask 0xc0c2445) (by decide +kernel) fun h =>
  let h0 := neg h (eq4886 r) rfl
  let h1 := pos h (eq1543 r) rfl
  h1 h0.1

theorem seed17248 (r : Model) : Yes (asgn r) (seeds 17248) :=
  moveClause r 17248 (sparseMask 0x23b82445) (by decide +kernel) fun h =>
  let h0 := neg h (eq4886 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17249 (r : Model) : Yes (asgn r) (seeds 17249) :=
  moveClause r 17249 (sparseMask 0xc0b23b72446) (by decide +kernel) fun h =>
  let h0 := pos h (eq4886 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17250 (r : Model) : Yes (asgn r) (seeds 17250) :=
  moveClause r 17250 (sparseMask 0xa382447) (by decide +kernel) fun h =>
  let h0 := neg h (eq4887 r) rfl
  let h1 := pos h (eq1309 r) rfl
  h1 h0.1

theorem seed17251 (r : Model) : Yes (asgn r) (seeds 17251) :=
  moveClause r 17251 (sparseMask 0x23ba2447) (by decide +kernel) fun h =>
  let h0 := neg h (eq4887 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17252 (r : Model) : Yes (asgn r) (seeds 17252) :=
  moveClause r 17252 (sparseMask 0xa3723b92448) (by decide +kernel) fun h =>
  let h0 := pos h (eq4887 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17253 (r : Model) : Yes (asgn r) (seeds 17253) :=
  moveClause r 17253 (sparseMask 0x23bc2449) (by decide +kernel) fun h =>
  let h0 := neg h (eq4888 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17254 (r : Model) : Yes (asgn r) (seeds 17254) :=
  moveClause r 17254 (sparseMask 0xb04244b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4889 r) rfl
  let h1 := pos h (eq1411 r) rfl
  h1 h0.1

theorem seed17255 (r : Model) : Yes (asgn r) (seeds 17255) :=
  moveClause r 17255 (sparseMask 0x23be244b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4889 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17256 (r : Model) : Yes (asgn r) (seeds 17256) :=
  moveClause r 17256 (sparseMask 0xb0323bd244c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4889 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17257 (r : Model) : Yes (asgn r) (seeds 17257) :=
  moveClause r 17257 (sparseMask 0xb64244d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4890 r) rfl
  let h1 := pos h (eq1459 r) rfl
  h1 h0.1

theorem seed17258 (r : Model) : Yes (asgn r) (seeds 17258) :=
  moveClause r 17258 (sparseMask 0x23c0244d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4890 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17259 (r : Model) : Yes (asgn r) (seeds 17259) :=
  moveClause r 17259 (sparseMask 0xb6323bf244e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4890 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17260 (r : Model) : Yes (asgn r) (seeds 17260) :=
  moveClause r 17260 (sparseMask 0x7b2244f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4891 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.1

theorem seed17261 (r : Model) : Yes (asgn r) (seeds 17261) :=
  moveClause r 17261 (sparseMask 0x23c2244f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4891 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17262 (r : Model) : Yes (asgn r) (seeds 17262) :=
  moveClause r 17262 (sparseMask 0x7b123c12450) (by decide +kernel) fun h =>
  let h0 := pos h (eq4891 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17263 (r : Model) : Yes (asgn r) (seeds 17263) :=
  moveClause r 17263 (sparseMask 0x7b62451) (by decide +kernel) fun h =>
  let h0 := neg h (eq4892 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.1

theorem seed17264 (r : Model) : Yes (asgn r) (seeds 17264) :=
  moveClause r 17264 (sparseMask 0x23c42451) (by decide +kernel) fun h =>
  let h0 := neg h (eq4892 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17265 (r : Model) : Yes (asgn r) (seeds 17265) :=
  moveClause r 17265 (sparseMask 0x7b523c32452) (by decide +kernel) fun h =>
  let h0 := pos h (eq4892 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17266 (r : Model) : Yes (asgn r) (seeds 17266) :=
  moveClause r 17266 (sparseMask 0x7bc2453) (by decide +kernel) fun h =>
  let h0 := neg h (eq4893 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.1

theorem seed17267 (r : Model) : Yes (asgn r) (seeds 17267) :=
  moveClause r 17267 (sparseMask 0x23c82453) (by decide +kernel) fun h =>
  let h0 := neg h (eq4893 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17268 (r : Model) : Yes (asgn r) (seeds 17268) :=
  moveClause r 17268 (sparseMask 0x7bb23c72454) (by decide +kernel) fun h =>
  let h0 := pos h (eq4893 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17269 (r : Model) : Yes (asgn r) (seeds 17269) :=
  moveClause r 17269 (sparseMask 0x7c22455) (by decide +kernel) fun h =>
  let h0 := neg h (eq4894 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.1

theorem seed17270 (r : Model) : Yes (asgn r) (seeds 17270) :=
  moveClause r 17270 (sparseMask 0x23ca2455) (by decide +kernel) fun h =>
  let h0 := neg h (eq4894 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17271 (r : Model) : Yes (asgn r) (seeds 17271) :=
  moveClause r 17271 (sparseMask 0x7c123c92456) (by decide +kernel) fun h =>
  let h0 := pos h (eq4894 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17272 (r : Model) : Yes (asgn r) (seeds 17272) :=
  moveClause r 17272 (sparseMask 0x7c82457) (by decide +kernel) fun h =>
  let h0 := neg h (eq4895 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.1

theorem seed17273 (r : Model) : Yes (asgn r) (seeds 17273) :=
  moveClause r 17273 (sparseMask 0x23cc2457) (by decide +kernel) fun h =>
  let h0 := neg h (eq4895 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17274 (r : Model) : Yes (asgn r) (seeds 17274) :=
  moveClause r 17274 (sparseMask 0x7c723cb2458) (by decide +kernel) fun h =>
  let h0 := pos h (eq4895 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17275 (r : Model) : Yes (asgn r) (seeds 17275) :=
  moveClause r 17275 (sparseMask 0x23c624462448244a244c244e24502452245424562458) (by decide +kernel) fun h =>
  let h0 := pos h (eq4822 r) rfl
  let h1 := pos h (eq4886 r) rfl
  let h2 := pos h (eq4887 r) rfl
  let h3 := pos h (eq4888 r) rfl
  let h4 := pos h (eq4889 r) rfl
  let h5 := pos h (eq4890 r) rfl
  let h6 := pos h (eq4891 r) rfl
  let h7 := pos h (eq4892 r) rfl
  let h8 := pos h (eq4893 r) rfl
  let h9 := pos h (eq4894 r) rfl
  let h10 := pos h (eq4895 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 7 (by decide) h0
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

theorem seed17276 (r : Model) : Yes (asgn r) (seeds 17276) :=
  moveClause r 17276 (sparseMask 0x4323b723c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq35 r) rfl
  (r.wit 2 (by decide)).1 7 0 h0 h1 (swap r 0 7 h2)

theorem seed17277 (r : Model) : Yes (asgn r) (seeds 17277) :=
  moveClause r 17277 (sparseMask 0x1523b923c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq12 r) rfl
  (r.wit 2 (by decide)).1 7 1 h0 h1 (swap r 1 7 h2)

theorem seed17278 (r : Model) : Yes (asgn r) (seeds 17278) :=
  moveClause r 17278 (sparseMask 0xb323bd23c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq91 r) rfl
  (r.wit 2 (by decide)).1 7 3 h0 h1 (swap r 3 7 h2)

theorem seed17279 (r : Model) : Yes (asgn r) (seeds 17279) :=
  moveClause r 17279 (sparseMask 0xed23bf23c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq120 r) rfl
  (r.wit 2 (by decide)).1 7 4 h0 h1 (swap r 4 7 h2)

end ElevenFiveSAT
