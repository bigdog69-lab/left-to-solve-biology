import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18180 (r : Model) : Yes (asgn r) (seeds 18180) :=
  moveClause r 18180 (sparseMask 0xb42699) (by decide +kernel) fun h =>
  let h0 := neg h (eq5184 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed18181 (r : Model) : Yes (asgn r) (seeds 18181) :=
  moveClause r 18181 (sparseMask 0xb0b269b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5185 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.1 h1

theorem seed18182 (r : Model) : Yes (asgn r) (seeds 18182) :=
  moveClause r 18182 (sparseMask 0xb8269b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5185 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed18183 (r : Model) : Yes (asgn r) (seeds 18183) :=
  moveClause r 18183 (sparseMask 0xb11269d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5186 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.1 h1

theorem seed18184 (r : Model) : Yes (asgn r) (seeds 18184) :=
  moveClause r 18184 (sparseMask 0xbc269d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5186 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed18185 (r : Model) : Yes (asgn r) (seeds 18185) :=
  moveClause r 18185 (sparseMask 0xb15269f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5187 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.1 h1

theorem seed18186 (r : Model) : Yes (asgn r) (seeds 18186) :=
  moveClause r 18186 (sparseMask 0xc0269f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5187 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed18188 (r : Model) : Yes (asgn r) (seeds 18188) :=
  moveClause r 18188 (sparseMask 0x9fd26a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5188 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.1 h1

theorem seed18189 (r : Model) : Yes (asgn r) (seeds 18189) :=
  moveClause r 18189 (sparseMask 0xe226a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5188 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 h0.2

theorem seed18190 (r : Model) : Yes (asgn r) (seeds 18190) :=
  moveClause r 18190 (sparseMask 0xb2526a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5189 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.1 h1

theorem seed18191 (r : Model) : Yes (asgn r) (seeds 18191) :=
  moveClause r 18191 (sparseMask 0x24a26a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5189 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 h0.2

theorem seed18192 (r : Model) : Yes (asgn r) (seeds 18192) :=
  moveClause r 18192 (sparseMask 0xb3326a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5190 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.1 h1

theorem seed18193 (r : Model) : Yes (asgn r) (seeds 18193) :=
  moveClause r 18193 (sparseMask 0x35826a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5190 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 h0.2

theorem seed18194 (r : Model) : Yes (asgn r) (seeds 18194) :=
  moveClause r 18194 (sparseMask 0xb4126a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5191 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.1 h1

theorem seed18195 (r : Model) : Yes (asgn r) (seeds 18195) :=
  moveClause r 18195 (sparseMask 0x46026a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5191 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 h0.2

theorem seed18196 (r : Model) : Yes (asgn r) (seeds 18196) :=
  moveClause r 18196 (sparseMask 0xb4d26a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5192 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.1 h1

theorem seed18197 (r : Model) : Yes (asgn r) (seeds 18197) :=
  moveClause r 18197 (sparseMask 0xe626a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5192 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed18198 (r : Model) : Yes (asgn r) (seeds 18198) :=
  moveClause r 18198 (sparseMask 0xb5926ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5193 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.1 h1

theorem seed18199 (r : Model) : Yes (asgn r) (seeds 18199) :=
  moveClause r 18199 (sparseMask 0xea26ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5193 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed18200 (r : Model) : Yes (asgn r) (seeds 18200) :=
  moveClause r 18200 (sparseMask 0xb6326ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5194 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.1 h1

theorem seed18201 (r : Model) : Yes (asgn r) (seeds 18201) :=
  moveClause r 18201 (sparseMask 0xee26ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5194 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed18202 (r : Model) : Yes (asgn r) (seeds 18202) :=
  moveClause r 18202 (sparseMask 0xb6b26af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5195 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.1 h1

theorem seed18203 (r : Model) : Yes (asgn r) (seeds 18203) :=
  moveClause r 18203 (sparseMask 0xf226af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5195 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed18204 (r : Model) : Yes (asgn r) (seeds 18204) :=
  moveClause r 18204 (sparseMask 0xb7126b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5196 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.1 h1

theorem seed18205 (r : Model) : Yes (asgn r) (seeds 18205) :=
  moveClause r 18205 (sparseMask 0xf626b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5196 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed18206 (r : Model) : Yes (asgn r) (seeds 18206) :=
  moveClause r 18206 (sparseMask 0xb7526b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5197 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.1 h1

theorem seed18207 (r : Model) : Yes (asgn r) (seeds 18207) :=
  moveClause r 18207 (sparseMask 0xfa26b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5197 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed18209 (r : Model) : Yes (asgn r) (seeds 18209) :=
  moveClause r 18209 (sparseMask 0x3326b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5198 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.1 h1

theorem seed18210 (r : Model) : Yes (asgn r) (seeds 18210) :=
  moveClause r 18210 (sparseMask 0x3026b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5198 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed18211 (r : Model) : Yes (asgn r) (seeds 18211) :=
  moveClause r 18211 (sparseMask 0x2f003426b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5198 r) rfl
  let h1 := pos h (eq27 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18212 (r : Model) : Yes (asgn r) (seeds 18212) :=
  moveClause r 18212 (sparseMask 0x1df26b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5199 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.1 h1

theorem seed18213 (r : Model) : Yes (asgn r) (seeds 18213) :=
  moveClause r 18213 (sparseMask 0xa26b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5199 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed18214 (r : Model) : Yes (asgn r) (seeds 18214) :=
  moveClause r 18214 (sparseMask 0x901e026b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5199 r) rfl
  let h1 := pos h (eq241 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18215 (r : Model) : Yes (asgn r) (seeds 18215) :=
  moveClause r 18215 (sparseMask 0x2f326b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5200 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.1 h1

theorem seed18216 (r : Model) : Yes (asgn r) (seeds 18216) :=
  moveClause r 18216 (sparseMask 0x7226b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5200 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed18217 (r : Model) : Yes (asgn r) (seeds 18217) :=
  moveClause r 18217 (sparseMask 0x7102f426ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5200 r) rfl
  let h1 := pos h (eq379 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18218 (r : Model) : Yes (asgn r) (seeds 18218) :=
  moveClause r 18218 (sparseMask 0x40126bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5201 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.1 h1

theorem seed18219 (r : Model) : Yes (asgn r) (seeds 18219) :=
  moveClause r 18219 (sparseMask 0xac26bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5201 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed18220 (r : Model) : Yes (asgn r) (seeds 18220) :=
  moveClause r 18220 (sparseMask 0xab040226bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5201 r) rfl
  let h1 := pos h (eq514 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18221 (r : Model) : Yes (asgn r) (seeds 18221) :=
  moveClause r 18221 (sparseMask 0x50926bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5202 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.1 h1

theorem seed18222 (r : Model) : Yes (asgn r) (seeds 18222) :=
  moveClause r 18222 (sparseMask 0xe626bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5202 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed18223 (r : Model) : Yes (asgn r) (seeds 18223) :=
  moveClause r 18223 (sparseMask 0x6e726bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5203 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.1 h1

theorem seed18224 (r : Model) : Yes (asgn r) (seeds 18224) :=
  moveClause r 18224 (sparseMask 0x11c26bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5203 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed18225 (r : Model) : Yes (asgn r) (seeds 18225) :=
  moveClause r 18225 (sparseMask 0x11b06e826c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5203 r) rfl
  let h1 := pos h (eq885 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18226 (r : Model) : Yes (asgn r) (seeds 18226) :=
  moveClause r 18226 (sparseMask 0x7b126c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5204 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.1 h1

theorem seed18227 (r : Model) : Yes (asgn r) (seeds 18227) :=
  moveClause r 18227 (sparseMask 0x12026c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5204 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed18228 (r : Model) : Yes (asgn r) (seeds 18228) :=
  moveClause r 18228 (sparseMask 0x11f07b226c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5204 r) rfl
  let h1 := pos h (eq986 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18229 (r : Model) : Yes (asgn r) (seeds 18229) :=
  moveClause r 18229 (sparseMask 0x86526c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5205 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.1 h1

theorem seed18230 (r : Model) : Yes (asgn r) (seeds 18230) :=
  moveClause r 18230 (sparseMask 0x12426c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5205 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed18231 (r : Model) : Yes (asgn r) (seeds 18231) :=
  moveClause r 18231 (sparseMask 0x123086626c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5205 r) rfl
  let h1 := pos h (eq1076 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18232 (r : Model) : Yes (asgn r) (seeds 18232) :=
  moveClause r 18232 (sparseMask 0x8fd26c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5206 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.1 h1

theorem seed18233 (r : Model) : Yes (asgn r) (seeds 18233) :=
  moveClause r 18233 (sparseMask 0x12826c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5206 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed18234 (r : Model) : Yes (asgn r) (seeds 18234) :=
  moveClause r 18234 (sparseMask 0x12708fe26c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5206 r) rfl
  let h1 := pos h (eq1152 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18235 (r : Model) : Yes (asgn r) (seeds 18235) :=
  moveClause r 18235 (sparseMask 0x97126c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5207 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.1 h1

theorem seed18236 (r : Model) : Yes (asgn r) (seeds 18236) :=
  moveClause r 18236 (sparseMask 0x12c26c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5207 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed18238 (r : Model) : Yes (asgn r) (seeds 18238) :=
  moveClause r 18238 (sparseMask 0x3d26c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5208 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.1 h1

theorem seed18239 (r : Model) : Yes (asgn r) (seeds 18239) :=
  moveClause r 18239 (sparseMask 0x3a26c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5208 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed18240 (r : Model) : Yes (asgn r) (seeds 18240) :=
  moveClause r 18240 (sparseMask 0x1e526cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5209 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.1 h1

theorem seed18241 (r : Model) : Yes (asgn r) (seeds 18241) :=
  moveClause r 18241 (sparseMask 0x1026cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5209 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed18242 (r : Model) : Yes (asgn r) (seeds 18242) :=
  moveClause r 18242 (sparseMask 0xf01e626cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5209 r) rfl
  let h1 := pos h (eq244 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18243 (r : Model) : Yes (asgn r) (seeds 18243) :=
  moveClause r 18243 (sparseMask 0x2f926cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5210 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.1 h1

theorem seed18244 (r : Model) : Yes (asgn r) (seeds 18244) :=
  moveClause r 18244 (sparseMask 0x7626cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5210 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed18245 (r : Model) : Yes (asgn r) (seeds 18245) :=
  moveClause r 18245 (sparseMask 0x7502fa26ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5210 r) rfl
  let h1 := pos h (eq382 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18246 (r : Model) : Yes (asgn r) (seeds 18246) :=
  moveClause r 18246 (sparseMask 0x40726cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5211 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.1 h1

theorem seed18247 (r : Model) : Yes (asgn r) (seeds 18247) :=
  moveClause r 18247 (sparseMask 0xb026cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5211 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed18248 (r : Model) : Yes (asgn r) (seeds 18248) :=
  moveClause r 18248 (sparseMask 0xaf040826d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5211 r) rfl
  let h1 := pos h (eq517 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18249 (r : Model) : Yes (asgn r) (seeds 18249) :=
  moveClause r 18249 (sparseMask 0x50f26d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5212 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.1 h1

theorem seed18250 (r : Model) : Yes (asgn r) (seeds 18250) :=
  moveClause r 18250 (sparseMask 0xea26d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5212 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed18251 (r : Model) : Yes (asgn r) (seeds 18251) :=
  moveClause r 18251 (sparseMask 0xe9051026d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5212 r) rfl
  let h1 := pos h (eq649 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18252 (r : Model) : Yes (asgn r) (seeds 18252) :=
  moveClause r 18252 (sparseMask 0x60926d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5213 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.1 h1

theorem seed18253 (r : Model) : Yes (asgn r) (seeds 18253) :=
  moveClause r 18253 (sparseMask 0x11c26d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5213 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed18254 (r : Model) : Yes (asgn r) (seeds 18254) :=
  moveClause r 18254 (sparseMask 0x11b060a26d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5213 r) rfl
  let h1 := pos h (eq774 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18255 (r : Model) : Yes (asgn r) (seeds 18255) :=
  moveClause r 18255 (sparseMask 0x7b526d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5214 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.1 h1

theorem seed18256 (r : Model) : Yes (asgn r) (seeds 18256) :=
  moveClause r 18256 (sparseMask 0x14c26d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5214 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed18257 (r : Model) : Yes (asgn r) (seeds 18257) :=
  moveClause r 18257 (sparseMask 0x14b07b626d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5214 r) rfl
  let h1 := pos h (eq988 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18258 (r : Model) : Yes (asgn r) (seeds 18258) :=
  moveClause r 18258 (sparseMask 0x86926d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5215 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.1 h1

theorem seed18259 (r : Model) : Yes (asgn r) (seeds 18259) :=
  moveClause r 18259 (sparseMask 0x15026d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5215 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed18260 (r : Model) : Yes (asgn r) (seeds 18260) :=
  moveClause r 18260 (sparseMask 0x14f086a26d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5215 r) rfl
  let h1 := pos h (eq1078 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18261 (r : Model) : Yes (asgn r) (seeds 18261) :=
  moveClause r 18261 (sparseMask 0x90126d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5216 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.1 h1

theorem seed18262 (r : Model) : Yes (asgn r) (seeds 18262) :=
  moveClause r 18262 (sparseMask 0x15426d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5216 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed18263 (r : Model) : Yes (asgn r) (seeds 18263) :=
  moveClause r 18263 (sparseMask 0x153090226da) (by decide +kernel) fun h =>
  let h0 := pos h (eq5216 r) rfl
  let h1 := pos h (eq1154 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18264 (r : Model) : Yes (asgn r) (seeds 18264) :=
  moveClause r 18264 (sparseMask 0x97526db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5217 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.1 h1

theorem seed18265 (r : Model) : Yes (asgn r) (seeds 18265) :=
  moveClause r 18265 (sparseMask 0x15826db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5217 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed18266 (r : Model) : Yes (asgn r) (seeds 18266) :=
  moveClause r 18266 (sparseMask 0x157097626dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5217 r) rfl
  let h1 := pos h (eq1212 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18268 (r : Model) : Yes (asgn r) (seeds 18268) :=
  moveClause r 18268 (sparseMask 0x4726dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5218 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.1 h1

theorem seed18269 (r : Model) : Yes (asgn r) (seeds 18269) :=
  moveClause r 18269 (sparseMask 0x4426dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5218 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed18270 (r : Model) : Yes (asgn r) (seeds 18270) :=
  moveClause r 18270 (sparseMask 0x1eb26df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5219 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.1 h1

theorem seed18271 (r : Model) : Yes (asgn r) (seeds 18271) :=
  moveClause r 18271 (sparseMask 0x1626df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5219 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed18272 (r : Model) : Yes (asgn r) (seeds 18272) :=
  moveClause r 18272 (sparseMask 0x1501ec26e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5219 r) rfl
  let h1 := pos h (eq247 r) rfl
  let h2 := neg h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18273 (r : Model) : Yes (asgn r) (seeds 18273) :=
  moveClause r 18273 (sparseMask 0x2ff26e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5220 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.1 h1

theorem seed18274 (r : Model) : Yes (asgn r) (seeds 18274) :=
  moveClause r 18274 (sparseMask 0x7a26e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5220 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed18275 (r : Model) : Yes (asgn r) (seeds 18275) :=
  moveClause r 18275 (sparseMask 0x40d26e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5221 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.1 h1

theorem seed18276 (r : Model) : Yes (asgn r) (seeds 18276) :=
  moveClause r 18276 (sparseMask 0xb426e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5221 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed18277 (r : Model) : Yes (asgn r) (seeds 18277) :=
  moveClause r 18277 (sparseMask 0x51526e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5222 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.1 h1

theorem seed18278 (r : Model) : Yes (asgn r) (seeds 18278) :=
  moveClause r 18278 (sparseMask 0xee26e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5222 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed18279 (r : Model) : Yes (asgn r) (seeds 18279) :=
  moveClause r 18279 (sparseMask 0xed051626e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5222 r) rfl
  let h1 := pos h (eq652 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18280 (r : Model) : Yes (asgn r) (seeds 18280) :=
  moveClause r 18280 (sparseMask 0x60f26e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5223 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.1 h1

theorem seed18281 (r : Model) : Yes (asgn r) (seeds 18281) :=
  moveClause r 18281 (sparseMask 0x12026e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5223 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed18282 (r : Model) : Yes (asgn r) (seeds 18282) :=
  moveClause r 18282 (sparseMask 0x11f061026e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5223 r) rfl
  let h1 := pos h (eq777 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18283 (r : Model) : Yes (asgn r) (seeds 18283) :=
  moveClause r 18283 (sparseMask 0x6ed26e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5224 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.1 h1

theorem seed18284 (r : Model) : Yes (asgn r) (seeds 18284) :=
  moveClause r 18284 (sparseMask 0x14c26e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5224 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed18285 (r : Model) : Yes (asgn r) (seeds 18285) :=
  moveClause r 18285 (sparseMask 0x14b06ee26ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5224 r) rfl
  let h1 := pos h (eq888 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18286 (r : Model) : Yes (asgn r) (seeds 18286) :=
  moveClause r 18286 (sparseMask 0x86d26eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5225 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.1 h1

theorem seed18287 (r : Model) : Yes (asgn r) (seeds 18287) :=
  moveClause r 18287 (sparseMask 0x17626eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5225 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed18288 (r : Model) : Yes (asgn r) (seeds 18288) :=
  moveClause r 18288 (sparseMask 0x90526ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5226 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.1 h1

theorem seed18289 (r : Model) : Yes (asgn r) (seeds 18289) :=
  moveClause r 18289 (sparseMask 0x17a26ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5226 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed18290 (r : Model) : Yes (asgn r) (seeds 18290) :=
  moveClause r 18290 (sparseMask 0x97926ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5227 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.1 h1

theorem seed18291 (r : Model) : Yes (asgn r) (seeds 18291) :=
  moveClause r 18291 (sparseMask 0x17e26ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5227 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed18292 (r : Model) : Yes (asgn r) (seeds 18292) :=
  moveClause r 18292 (sparseMask 0x17d097a26f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5227 r) rfl
  let h1 := pos h (eq1214 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18294 (r : Model) : Yes (asgn r) (seeds 18294) :=
  moveClause r 18294 (sparseMask 0x5126f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5228 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.1 h1

theorem seed18295 (r : Model) : Yes (asgn r) (seeds 18295) :=
  moveClause r 18295 (sparseMask 0x4e26f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5228 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed18296 (r : Model) : Yes (asgn r) (seeds 18296) :=
  moveClause r 18296 (sparseMask 0x4d005226f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5228 r) rfl
  let h1 := pos h (eq42 r) rfl
  let h2 := neg h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18297 (r : Model) : Yes (asgn r) (seeds 18297) :=
  moveClause r 18297 (sparseMask 0x1f126f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5229 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.1 h1

theorem seed18298 (r : Model) : Yes (asgn r) (seeds 18298) :=
  moveClause r 18298 (sparseMask 0x1c26f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5229 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed18299 (r : Model) : Yes (asgn r) (seeds 18299) :=
  moveClause r 18299 (sparseMask 0x1b01f226f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5229 r) rfl
  let h1 := pos h (eq250 r) rfl
  let h2 := neg h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18300 (r : Model) : Yes (asgn r) (seeds 18300) :=
  moveClause r 18300 (sparseMask 0x30526f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5230 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.1 h1

theorem seed18301 (r : Model) : Yes (asgn r) (seeds 18301) :=
  moveClause r 18301 (sparseMask 0x7e26f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5230 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed18302 (r : Model) : Yes (asgn r) (seeds 18302) :=
  moveClause r 18302 (sparseMask 0x7d030626f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5230 r) rfl
  let h1 := pos h (eq388 r) rfl
  let h2 := neg h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18303 (r : Model) : Yes (asgn r) (seeds 18303) :=
  moveClause r 18303 (sparseMask 0x41326f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5231 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.1 h1

theorem seed18304 (r : Model) : Yes (asgn r) (seeds 18304) :=
  moveClause r 18304 (sparseMask 0xb826f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5231 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed18305 (r : Model) : Yes (asgn r) (seeds 18305) :=
  moveClause r 18305 (sparseMask 0xb7041426f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5231 r) rfl
  let h1 := pos h (eq523 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18306 (r : Model) : Yes (asgn r) (seeds 18306) :=
  moveClause r 18306 (sparseMask 0x51b26f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5232 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.1 h1

theorem seed18307 (r : Model) : Yes (asgn r) (seeds 18307) :=
  moveClause r 18307 (sparseMask 0xf226f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5232 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed18308 (r : Model) : Yes (asgn r) (seeds 18308) :=
  moveClause r 18308 (sparseMask 0xf1051c26fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5232 r) rfl
  let h1 := pos h (eq655 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18309 (r : Model) : Yes (asgn r) (seeds 18309) :=
  moveClause r 18309 (sparseMask 0x61526fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5233 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.1 h1

theorem seed18310 (r : Model) : Yes (asgn r) (seeds 18310) :=
  moveClause r 18310 (sparseMask 0x12426fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5233 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed18311 (r : Model) : Yes (asgn r) (seeds 18311) :=
  moveClause r 18311 (sparseMask 0x123061626fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5233 r) rfl
  let h1 := pos h (eq780 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18312 (r : Model) : Yes (asgn r) (seeds 18312) :=
  moveClause r 18312 (sparseMask 0x6f326fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5234 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.1 h1

theorem seed18313 (r : Model) : Yes (asgn r) (seeds 18313) :=
  moveClause r 18313 (sparseMask 0x15026fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5234 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed18314 (r : Model) : Yes (asgn r) (seeds 18314) :=
  moveClause r 18314 (sparseMask 0x14f06f426fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5234 r) rfl
  let h1 := pos h (eq891 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18315 (r : Model) : Yes (asgn r) (seeds 18315) :=
  moveClause r 18315 (sparseMask 0x7bb26ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5235 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.1 h1

theorem seed18316 (r : Model) : Yes (asgn r) (seeds 18316) :=
  moveClause r 18316 (sparseMask 0x17626ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5235 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed18317 (r : Model) : Yes (asgn r) (seeds 18317) :=
  moveClause r 18317 (sparseMask 0x17507bc2700) (by decide +kernel) fun h =>
  let h0 := pos h (eq5235 r) rfl
  let h1 := pos h (eq991 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18318 (r : Model) : Yes (asgn r) (seeds 18318) :=
  moveClause r 18318 (sparseMask 0x9092701) (by decide +kernel) fun h =>
  let h0 := neg h (eq5236 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.1 h1

theorem seed18319 (r : Model) : Yes (asgn r) (seeds 18319) :=
  moveClause r 18319 (sparseMask 0x19a2701) (by decide +kernel) fun h =>
  let h0 := neg h (eq5236 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed18320 (r : Model) : Yes (asgn r) (seeds 18320) :=
  moveClause r 18320 (sparseMask 0x199090a2702) (by decide +kernel) fun h =>
  let h0 := pos h (eq5236 r) rfl
  let h1 := pos h (eq1158 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18321 (r : Model) : Yes (asgn r) (seeds 18321) :=
  moveClause r 18321 (sparseMask 0x97d2703) (by decide +kernel) fun h =>
  let h0 := neg h (eq5237 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.1 h1

theorem seed18322 (r : Model) : Yes (asgn r) (seeds 18322) :=
  moveClause r 18322 (sparseMask 0x19e2703) (by decide +kernel) fun h =>
  let h0 := neg h (eq5237 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed18323 (r : Model) : Yes (asgn r) (seeds 18323) :=
  moveClause r 18323 (sparseMask 0x19d097e2704) (by decide +kernel) fun h =>
  let h0 := pos h (eq5237 r) rfl
  let h1 := pos h (eq1216 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18325 (r : Model) : Yes (asgn r) (seeds 18325) :=
  moveClause r 18325 (sparseMask 0x5b2705) (by decide +kernel) fun h =>
  let h0 := neg h (eq5238 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.1 h1

theorem seed18326 (r : Model) : Yes (asgn r) (seeds 18326) :=
  moveClause r 18326 (sparseMask 0x582705) (by decide +kernel) fun h =>
  let h0 := neg h (eq5238 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed18327 (r : Model) : Yes (asgn r) (seeds 18327) :=
  moveClause r 18327 (sparseMask 0x1f72707) (by decide +kernel) fun h =>
  let h0 := neg h (eq5239 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.1 h1

theorem seed18328 (r : Model) : Yes (asgn r) (seeds 18328) :=
  moveClause r 18328 (sparseMask 0x222707) (by decide +kernel) fun h =>
  let h0 := neg h (eq5239 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed18329 (r : Model) : Yes (asgn r) (seeds 18329) :=
  moveClause r 18329 (sparseMask 0x30b2709) (by decide +kernel) fun h =>
  let h0 := neg h (eq5240 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.1 h1

theorem seed18330 (r : Model) : Yes (asgn r) (seeds 18330) :=
  moveClause r 18330 (sparseMask 0x822709) (by decide +kernel) fun h =>
  let h0 := neg h (eq5240 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed18331 (r : Model) : Yes (asgn r) (seeds 18331) :=
  moveClause r 18331 (sparseMask 0x81030c270a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5240 r) rfl
  let h1 := pos h (eq391 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18332 (r : Model) : Yes (asgn r) (seeds 18332) :=
  moveClause r 18332 (sparseMask 0x419270b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5241 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.1 h1

theorem seed18333 (r : Model) : Yes (asgn r) (seeds 18333) :=
  moveClause r 18333 (sparseMask 0xbc270b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5241 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed18334 (r : Model) : Yes (asgn r) (seeds 18334) :=
  moveClause r 18334 (sparseMask 0xbb041a270c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5241 r) rfl
  let h1 := pos h (eq526 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18335 (r : Model) : Yes (asgn r) (seeds 18335) :=
  moveClause r 18335 (sparseMask 0x521270d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5242 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.1 h1

theorem seed18336 (r : Model) : Yes (asgn r) (seeds 18336) :=
  moveClause r 18336 (sparseMask 0xf6270d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5242 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed18337 (r : Model) : Yes (asgn r) (seeds 18337) :=
  moveClause r 18337 (sparseMask 0x61b270f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5243 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.1 h1

theorem seed18338 (r : Model) : Yes (asgn r) (seeds 18338) :=
  moveClause r 18338 (sparseMask 0x128270f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5243 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed18339 (r : Model) : Yes (asgn r) (seeds 18339) :=
  moveClause r 18339 (sparseMask 0x127061c2710) (by decide +kernel) fun h =>
  let h0 := pos h (eq5243 r) rfl
  let h1 := pos h (eq783 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18340 (r : Model) : Yes (asgn r) (seeds 18340) :=
  moveClause r 18340 (sparseMask 0x6f92711) (by decide +kernel) fun h =>
  let h0 := neg h (eq5244 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.1 h1

theorem seed18341 (r : Model) : Yes (asgn r) (seeds 18341) :=
  moveClause r 18341 (sparseMask 0x1542711) (by decide +kernel) fun h =>
  let h0 := neg h (eq5244 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed18342 (r : Model) : Yes (asgn r) (seeds 18342) :=
  moveClause r 18342 (sparseMask 0x7c12713) (by decide +kernel) fun h =>
  let h0 := neg h (eq5245 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.1 h1

theorem seed18343 (r : Model) : Yes (asgn r) (seeds 18343) :=
  moveClause r 18343 (sparseMask 0x17a2713) (by decide +kernel) fun h =>
  let h0 := neg h (eq5245 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed18344 (r : Model) : Yes (asgn r) (seeds 18344) :=
  moveClause r 18344 (sparseMask 0x17907c22714) (by decide +kernel) fun h =>
  let h0 := pos h (eq5245 r) rfl
  let h1 := pos h (eq994 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18345 (r : Model) : Yes (asgn r) (seeds 18345) :=
  moveClause r 18345 (sparseMask 0x8732715) (by decide +kernel) fun h =>
  let h0 := neg h (eq5246 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.1 h1

theorem seed18346 (r : Model) : Yes (asgn r) (seeds 18346) :=
  moveClause r 18346 (sparseMask 0x19a2715) (by decide +kernel) fun h =>
  let h0 := neg h (eq5246 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed18347 (r : Model) : Yes (asgn r) (seeds 18347) :=
  moveClause r 18347 (sparseMask 0x9812717) (by decide +kernel) fun h =>
  let h0 := neg h (eq5247 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.1 h1

theorem seed18348 (r : Model) : Yes (asgn r) (seeds 18348) :=
  moveClause r 18348 (sparseMask 0x1b82717) (by decide +kernel) fun h =>
  let h0 := neg h (eq5247 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed18350 (r : Model) : Yes (asgn r) (seeds 18350) :=
  moveClause r 18350 (sparseMask 0x652719) (by decide +kernel) fun h =>
  let h0 := neg h (eq5248 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.1 h1

theorem seed18351 (r : Model) : Yes (asgn r) (seeds 18351) :=
  moveClause r 18351 (sparseMask 0x622719) (by decide +kernel) fun h =>
  let h0 := neg h (eq5248 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2

theorem seed18352 (r : Model) : Yes (asgn r) (seeds 18352) :=
  moveClause r 18352 (sparseMask 0x1fd271b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5249 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.1 h1

theorem seed18353 (r : Model) : Yes (asgn r) (seeds 18353) :=
  moveClause r 18353 (sparseMask 0x28271b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5249 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2

theorem seed18354 (r : Model) : Yes (asgn r) (seeds 18354) :=
  moveClause r 18354 (sparseMask 0x311271d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5250 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.1 h1

theorem seed18355 (r : Model) : Yes (asgn r) (seeds 18355) :=
  moveClause r 18355 (sparseMask 0x86271d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5250 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed18356 (r : Model) : Yes (asgn r) (seeds 18356) :=
  moveClause r 18356 (sparseMask 0x850312271e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5250 r) rfl
  let h1 := pos h (eq394 r) rfl
  let h2 := neg h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18357 (r : Model) : Yes (asgn r) (seeds 18357) :=
  moveClause r 18357 (sparseMask 0x41f271f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5251 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.1 h1

theorem seed18358 (r : Model) : Yes (asgn r) (seeds 18358) :=
  moveClause r 18358 (sparseMask 0xc0271f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5251 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed18359 (r : Model) : Yes (asgn r) (seeds 18359) :=
  moveClause r 18359 (sparseMask 0x5272721) (by decide +kernel) fun h =>
  let h0 := neg h (eq5252 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.1 h1

end ElevenFiveSAT
