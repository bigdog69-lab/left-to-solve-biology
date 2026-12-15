import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23723 (r : Model) : Yes (asgn r) (seeds 23723) :=
  moveClause r 23723 (sparseMask 0x32a032c032e033034e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7067 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq406 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23724 (r : Model) : Yes (asgn r) (seeds 23724) :=
  moveClause r 23724 (sparseMask 0x21c021e0220022234e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7068 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq271 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23725 (r : Model) : Yes (asgn r) (seeds 23725) :=
  moveClause r 23725 (sparseMask 0x438043a043c043e34e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7069 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq541 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23726 (r : Model) : Yes (asgn r) (seeds 23726) :=
  moveClause r 23726 (sparseMask 0x23e02400242024434e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7070 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq288 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23727 (r : Model) : Yes (asgn r) (seeds 23727) :=
  moveClause r 23727 (sparseMask 0x54005420544054634e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7071 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq673 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23728 (r : Model) : Yes (asgn r) (seeds 23728) :=
  moveClause r 23728 (sparseMask 0x26002620264026634ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq7072 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq305 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23730 (r : Model) : Yes (asgn r) (seeds 23730) :=
  moveClause r 23730 (sparseMask 0x7da07dc07de34ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq7073 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1006 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23732 (r : Model) : Yes (asgn r) (seeds 23732) :=
  moveClause r 23732 (sparseMask 0x88a088c088e34ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq7074 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1094 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23733 (r : Model) : Yes (asgn r) (seeds 23733) :=
  moveClause r 23733 (sparseMask 0x91c091e092034f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7075 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1167 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23734 (r : Model) : Yes (asgn r) (seeds 23734) :=
  moveClause r 23734 (sparseMask 0x98c098e099034f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7076 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1223 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23735 (r : Model) : Yes (asgn r) (seeds 23735) :=
  moveClause r 23735 (sparseMask 0x328032c032e033034f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7077 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq405 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23736 (r : Model) : Yes (asgn r) (seeds 23736) :=
  moveClause r 23736 (sparseMask 0x21a021e0220022234f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7078 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq270 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23737 (r : Model) : Yes (asgn r) (seeds 23737) :=
  moveClause r 23737 (sparseMask 0x436043a043c043e34f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7079 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq540 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23738 (r : Model) : Yes (asgn r) (seeds 23738) :=
  moveClause r 23738 (sparseMask 0x23c02400242024434fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7080 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq287 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23739 (r : Model) : Yes (asgn r) (seeds 23739) :=
  moveClause r 23739 (sparseMask 0x53e05420544054634fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7081 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq672 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23740 (r : Model) : Yes (asgn r) (seeds 23740) :=
  moveClause r 23740 (sparseMask 0x25e02620264026634fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq7082 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq304 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23741 (r : Model) : Yes (asgn r) (seeds 23741) :=
  moveClause r 23741 (sparseMask 0x714071607183500) (by decide +kernel) fun h =>
  let h0 := pos h (eq7083 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq907 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23743 (r : Model) : Yes (asgn r) (seeds 23743) :=
  moveClause r 23743 (sparseMask 0x888088c088e3502) (by decide +kernel) fun h =>
  let h0 := pos h (eq7084 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1093 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23744 (r : Model) : Yes (asgn r) (seeds 23744) :=
  moveClause r 23744 (sparseMask 0x91a091e09203504) (by decide +kernel) fun h =>
  let h0 := pos h (eq7085 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1166 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23745 (r : Model) : Yes (asgn r) (seeds 23745) :=
  moveClause r 23745 (sparseMask 0x98a098e09903506) (by decide +kernel) fun h =>
  let h0 := pos h (eq7086 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1222 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23746 (r : Model) : Yes (asgn r) (seeds 23746) :=
  moveClause r 23746 (sparseMask 0x328032a032e03303508) (by decide +kernel) fun h =>
  let h0 := pos h (eq7087 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23747 (r : Model) : Yes (asgn r) (seeds 23747) :=
  moveClause r 23747 (sparseMask 0x21a021c02200222350a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7088 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23748 (r : Model) : Yes (asgn r) (seeds 23748) :=
  moveClause r 23748 (sparseMask 0x4360438043c043e350c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7089 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23749 (r : Model) : Yes (asgn r) (seeds 23749) :=
  moveClause r 23749 (sparseMask 0x23c023e02420244350e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7090 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23750 (r : Model) : Yes (asgn r) (seeds 23750) :=
  moveClause r 23750 (sparseMask 0x53e0540054405463510) (by decide +kernel) fun h =>
  let h0 := pos h (eq7091 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23751 (r : Model) : Yes (asgn r) (seeds 23751) :=
  moveClause r 23751 (sparseMask 0x25e0260026402663512) (by decide +kernel) fun h =>
  let h0 := pos h (eq7092 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23753 (r : Model) : Yes (asgn r) (seeds 23753) :=
  moveClause r 23753 (sparseMask 0x712071607183514) (by decide +kernel) fun h =>
  let h0 := pos h (eq7093 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq906 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23755 (r : Model) : Yes (asgn r) (seeds 23755) :=
  moveClause r 23755 (sparseMask 0x7d807dc07de3516) (by decide +kernel) fun h =>
  let h0 := pos h (eq7094 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1005 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23756 (r : Model) : Yes (asgn r) (seeds 23756) :=
  moveClause r 23756 (sparseMask 0x91a091c09203518) (by decide +kernel) fun h =>
  let h0 := pos h (eq7095 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1166 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23758 (r : Model) : Yes (asgn r) (seeds 23758) :=
  moveClause r 23758 (sparseMask 0x98a098c0990351a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7096 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1222 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23759 (r : Model) : Yes (asgn r) (seeds 23759) :=
  moveClause r 23759 (sparseMask 0x328032a032c0330351c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7097 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

end ElevenFiveSAT
