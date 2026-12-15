import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24070 (r : Model) : Yes (asgn r) (seeds 24070) :=
  moveClause r 24070 (sparseMask 0x326032c032e033035f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7207 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24071 (r : Model) : Yes (asgn r) (seeds 24071) :=
  moveClause r 24071 (sparseMask 0x218021e0220022235fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7208 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24072 (r : Model) : Yes (asgn r) (seeds 24072) :=
  moveClause r 24072 (sparseMask 0x434043a043c043e35fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7209 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24073 (r : Model) : Yes (asgn r) (seeds 24073) :=
  moveClause r 24073 (sparseMask 0x23a02400242024435fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq7210 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24074 (r : Model) : Yes (asgn r) (seeds 24074) :=
  moveClause r 24074 (sparseMask 0x53c0542054405463600) (by decide +kernel) fun h =>
  let h0 := pos h (eq7211 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24075 (r : Model) : Yes (asgn r) (seeds 24075) :=
  moveClause r 24075 (sparseMask 0x25c0262026402663602) (by decide +kernel) fun h =>
  let h0 := pos h (eq7212 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24076 (r : Model) : Yes (asgn r) (seeds 24076) :=
  moveClause r 24076 (sparseMask 0x638063a063c3604) (by decide +kernel) fun h =>
  let h0 := pos h (eq7213 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq797 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24077 (r : Model) : Yes (asgn r) (seeds 24077) :=
  moveClause r 24077 (sparseMask 0x27c027e02803606) (by decide +kernel) fun h =>
  let h0 := pos h (eq7214 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq319 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24079 (r : Model) : Yes (asgn r) (seeds 24079) :=
  moveClause r 24079 (sparseMask 0x886088c088e3608) (by decide +kernel) fun h =>
  let h0 := pos h (eq7215 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24080 (r : Model) : Yes (asgn r) (seeds 24080) :=
  moveClause r 24080 (sparseMask 0x918091e0920360a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7216 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24082 (r : Model) : Yes (asgn r) (seeds 24082) :=
  moveClause r 24082 (sparseMask 0x988098e0990360c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7217 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24084 (r : Model) : Yes (asgn r) (seeds 24084) :=
  moveClause r 24084 (sparseMask 0x326032a032e0330360e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7218 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24085 (r : Model) : Yes (asgn r) (seeds 24085) :=
  moveClause r 24085 (sparseMask 0x218021c022002223610) (by decide +kernel) fun h =>
  let h0 := pos h (eq7219 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24086 (r : Model) : Yes (asgn r) (seeds 24086) :=
  moveClause r 24086 (sparseMask 0x4340438043c043e3612) (by decide +kernel) fun h =>
  let h0 := pos h (eq7220 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24087 (r : Model) : Yes (asgn r) (seeds 24087) :=
  moveClause r 24087 (sparseMask 0x23a023e024202443614) (by decide +kernel) fun h =>
  let h0 := pos h (eq7221 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24088 (r : Model) : Yes (asgn r) (seeds 24088) :=
  moveClause r 24088 (sparseMask 0x53c0540054405463616) (by decide +kernel) fun h =>
  let h0 := pos h (eq7222 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24089 (r : Model) : Yes (asgn r) (seeds 24089) :=
  moveClause r 24089 (sparseMask 0x25c0260026402663618) (by decide +kernel) fun h =>
  let h0 := pos h (eq7223 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24090 (r : Model) : Yes (asgn r) (seeds 24090) :=
  moveClause r 24090 (sparseMask 0x636063a063c361a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7224 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq796 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24091 (r : Model) : Yes (asgn r) (seeds 24091) :=
  moveClause r 24091 (sparseMask 0x27a027e0280361c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7225 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24093 (r : Model) : Yes (asgn r) (seeds 24093) :=
  moveClause r 24093 (sparseMask 0x7d607dc07de361e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7226 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24095 (r : Model) : Yes (asgn r) (seeds 24095) :=
  moveClause r 24095 (sparseMask 0x918091c09203620) (by decide +kernel) fun h =>
  let h0 := pos h (eq7227 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24096 (r : Model) : Yes (asgn r) (seeds 24096) :=
  moveClause r 24096 (sparseMask 0x988098c09903622) (by decide +kernel) fun h =>
  let h0 := pos h (eq7228 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24097 (r : Model) : Yes (asgn r) (seeds 24097) :=
  moveClause r 24097 (sparseMask 0x326032a032c03303624) (by decide +kernel) fun h =>
  let h0 := pos h (eq7229 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24098 (r : Model) : Yes (asgn r) (seeds 24098) :=
  moveClause r 24098 (sparseMask 0x218021c021e02223626) (by decide +kernel) fun h =>
  let h0 := pos h (eq7230 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24099 (r : Model) : Yes (asgn r) (seeds 24099) :=
  moveClause r 24099 (sparseMask 0x4340438043a043e3628) (by decide +kernel) fun h =>
  let h0 := pos h (eq7231 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24100 (r : Model) : Yes (asgn r) (seeds 24100) :=
  moveClause r 24100 (sparseMask 0x23a023e02400244362a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7232 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24101 (r : Model) : Yes (asgn r) (seeds 24101) :=
  moveClause r 24101 (sparseMask 0x53c054005420546362c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7233 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24102 (r : Model) : Yes (asgn r) (seeds 24102) :=
  moveClause r 24102 (sparseMask 0x25c026002620266362e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7234 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24103 (r : Model) : Yes (asgn r) (seeds 24103) :=
  moveClause r 24103 (sparseMask 0x6360638063c3630) (by decide +kernel) fun h =>
  let h0 := pos h (eq7235 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq796 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24104 (r : Model) : Yes (asgn r) (seeds 24104) :=
  moveClause r 24104 (sparseMask 0x27a027c02803632) (by decide +kernel) fun h =>
  let h0 := pos h (eq7236 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24105 (r : Model) : Yes (asgn r) (seeds 24105) :=
  moveClause r 24105 (sparseMask 0x7d607da07de3634) (by decide +kernel) fun h =>
  let h0 := pos h (eq7237 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24106 (r : Model) : Yes (asgn r) (seeds 24106) :=
  moveClause r 24106 (sparseMask 0x886088a088e3636) (by decide +kernel) fun h =>
  let h0 := pos h (eq7238 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24107 (r : Model) : Yes (asgn r) (seeds 24107) :=
  moveClause r 24107 (sparseMask 0x988098c098e3638) (by decide +kernel) fun h =>
  let h0 := pos h (eq7239 r) rfl
  let h1 := pos h (eq1224 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24108 (r : Model) : Yes (asgn r) (seeds 24108) :=
  moveClause r 24108 (sparseMask 0x326032a032c032e363a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7240 r) rfl
  let h1 := pos h (eq408 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24109 (r : Model) : Yes (asgn r) (seeds 24109) :=
  moveClause r 24109 (sparseMask 0x218021c021e0220363c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7241 r) rfl
  let h1 := pos h (eq273 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24110 (r : Model) : Yes (asgn r) (seeds 24110) :=
  moveClause r 24110 (sparseMask 0x4340438043a043c363e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7242 r) rfl
  let h1 := pos h (eq543 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24111 (r : Model) : Yes (asgn r) (seeds 24111) :=
  moveClause r 24111 (sparseMask 0x23a023e024002423640) (by decide +kernel) fun h =>
  let h0 := pos h (eq7243 r) rfl
  let h1 := pos h (eq290 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24112 (r : Model) : Yes (asgn r) (seeds 24112) :=
  moveClause r 24112 (sparseMask 0x53c0540054205443642) (by decide +kernel) fun h =>
  let h0 := pos h (eq7244 r) rfl
  let h1 := pos h (eq675 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24113 (r : Model) : Yes (asgn r) (seeds 24113) :=
  moveClause r 24113 (sparseMask 0x25c0260026202643644) (by decide +kernel) fun h =>
  let h0 := pos h (eq7245 r) rfl
  let h1 := pos h (eq307 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24114 (r : Model) : Yes (asgn r) (seeds 24114) :=
  moveClause r 24114 (sparseMask 0x6360638063a3646) (by decide +kernel) fun h =>
  let h0 := pos h (eq7246 r) rfl
  let h1 := pos h (eq798 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq796 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24115 (r : Model) : Yes (asgn r) (seeds 24115) :=
  moveClause r 24115 (sparseMask 0x27a027c027e3648) (by decide +kernel) fun h =>
  let h0 := pos h (eq7247 r) rfl
  let h1 := pos h (eq320 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24116 (r : Model) : Yes (asgn r) (seeds 24116) :=
  moveClause r 24116 (sparseMask 0x7d607da07dc364a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7248 r) rfl
  let h1 := pos h (eq1007 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24118 (r : Model) : Yes (asgn r) (seeds 24118) :=
  moveClause r 24118 (sparseMask 0x886088a088c364c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7249 r) rfl
  let h1 := pos h (eq1095 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
