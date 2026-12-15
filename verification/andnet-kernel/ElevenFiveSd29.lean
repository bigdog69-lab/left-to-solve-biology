import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5220 (r : Model) : Yes (asgn r) (seeds 5220) :=
  moveClause r 5220 (sparseMask 0x6101c20ccc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1639 r) rfl
  let h1 := pos h (eq226 r) rfl
  let h2 := neg h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5222 (r : Model) : Yes (asgn r) (seeds 5222) :=
  moveClause r 5222 (sparseMask 0x63006f03e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 10 2 h0 h1 h2

theorem seed5224 (r : Model) : Yes (asgn r) (seeds 5224) :=
  moveClause r 5224 (sparseMask 0x8c0ccd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1640 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5225 (r : Model) : Yes (asgn r) (seeds 5225) :=
  moveClause r 5225 (sparseMask 0x900ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1641 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5226 (r : Model) : Yes (asgn r) (seeds 5226) :=
  moveClause r 5226 (sparseMask 0x440cd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1642 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5227 (r : Model) : Yes (asgn r) (seeds 5227) :=
  moveClause r 5227 (sparseMask 0x940cd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1642 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5228 (r : Model) : Yes (asgn r) (seeds 5228) :=
  moveClause r 5228 (sparseMask 0x19d0cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1643 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5229 (r : Model) : Yes (asgn r) (seeds 5229) :=
  moveClause r 5229 (sparseMask 0x4e0cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1643 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5230 (r : Model) : Yes (asgn r) (seeds 5230) :=
  moveClause r 5230 (sparseMask 0x980cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1643 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5231 (r : Model) : Yes (asgn r) (seeds 5231) :=
  moveClause r 5231 (sparseMask 0x1b70cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1644 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5232 (r : Model) : Yes (asgn r) (seeds 5232) :=
  moveClause r 5232 (sparseMask 0x580cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1644 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5233 (r : Model) : Yes (asgn r) (seeds 5233) :=
  moveClause r 5233 (sparseMask 0x9c0cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1644 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5236 (r : Model) : Yes (asgn r) (seeds 5236) :=
  moveClause r 5236 (sparseMask 0x6300a904eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 10 3 h0 h1 h2

theorem seed5238 (r : Model) : Yes (asgn r) (seeds 5238) :=
  moveClause r 5238 (sparseMask 0xc60cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1645 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5239 (r : Model) : Yes (asgn r) (seeds 5239) :=
  moveClause r 5239 (sparseMask 0x1570cd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1646 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed5240 (r : Model) : Yes (asgn r) (seeds 5240) :=
  moveClause r 5240 (sparseMask 0xca0cd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1646 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5241 (r : Model) : Yes (asgn r) (seeds 5241) :=
  moveClause r 5241 (sparseMask 0x17d0cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1647 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed5242 (r : Model) : Yes (asgn r) (seeds 5242) :=
  moveClause r 5242 (sparseMask 0x440cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1647 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5243 (r : Model) : Yes (asgn r) (seeds 5243) :=
  moveClause r 5243 (sparseMask 0xce0cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1647 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5244 (r : Model) : Yes (asgn r) (seeds 5244) :=
  moveClause r 5244 (sparseMask 0x19d0cdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1648 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5245 (r : Model) : Yes (asgn r) (seeds 5245) :=
  moveClause r 5245 (sparseMask 0xd20cdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1648 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5246 (r : Model) : Yes (asgn r) (seeds 5246) :=
  moveClause r 5246 (sparseMask 0x1b70cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1649 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5247 (r : Model) : Yes (asgn r) (seeds 5247) :=
  moveClause r 5247 (sparseMask 0x580cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1649 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5248 (r : Model) : Yes (asgn r) (seeds 5248) :=
  moveClause r 5248 (sparseMask 0xd60cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1649 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5251 (r : Model) : Yes (asgn r) (seeds 5251) :=
  moveClause r 5251 (sparseMask 0x6300e305ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 10 4 h0 h1 h2

theorem seed5253 (r : Model) : Yes (asgn r) (seeds 5253) :=
  moveClause r 5253 (sparseMask 0x12b0ce1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1650 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5254 (r : Model) : Yes (asgn r) (seeds 5254) :=
  moveClause r 5254 (sparseMask 0x300ce1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1650 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed5255 (r : Model) : Yes (asgn r) (seeds 5255) :=
  moveClause r 5255 (sparseMask 0x1000ce1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1650 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5256 (r : Model) : Yes (asgn r) (seeds 5256) :=
  moveClause r 5256 (sparseMask 0x1570ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1651 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed5257 (r : Model) : Yes (asgn r) (seeds 5257) :=
  moveClause r 5257 (sparseMask 0x3a0ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1651 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5258 (r : Model) : Yes (asgn r) (seeds 5258) :=
  moveClause r 5258 (sparseMask 0x1040ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1651 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5259 (r : Model) : Yes (asgn r) (seeds 5259) :=
  moveClause r 5259 (sparseMask 0x17d0ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1652 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed5260 (r : Model) : Yes (asgn r) (seeds 5260) :=
  moveClause r 5260 (sparseMask 0x440ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1652 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5261 (r : Model) : Yes (asgn r) (seeds 5261) :=
  moveClause r 5261 (sparseMask 0x1080ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1652 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5262 (r : Model) : Yes (asgn r) (seeds 5262) :=
  moveClause r 5262 (sparseMask 0x19d0ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1653 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5263 (r : Model) : Yes (asgn r) (seeds 5263) :=
  moveClause r 5263 (sparseMask 0x4e0ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1653 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5264 (r : Model) : Yes (asgn r) (seeds 5264) :=
  moveClause r 5264 (sparseMask 0x10c0ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1653 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5265 (r : Model) : Yes (asgn r) (seeds 5265) :=
  moveClause r 5265 (sparseMask 0x1b70ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1654 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5266 (r : Model) : Yes (asgn r) (seeds 5266) :=
  moveClause r 5266 (sparseMask 0x580ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1654 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5267 (r : Model) : Yes (asgn r) (seeds 5267) :=
  moveClause r 5267 (sparseMask 0x1100ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1654 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5271 (r : Model) : Yes (asgn r) (seeds 5271) :=
  moveClause r 5271 (sparseMask 0x1320ceb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1655 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5272 (r : Model) : Yes (asgn r) (seeds 5272) :=
  moveClause r 5272 (sparseMask 0x440ced) (by decide +kernel) fun h =>
  let h0 := neg h (eq1656 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5273 (r : Model) : Yes (asgn r) (seeds 5273) :=
  moveClause r 5273 (sparseMask 0x1360ced) (by decide +kernel) fun h =>
  let h0 := neg h (eq1656 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5274 (r : Model) : Yes (asgn r) (seeds 5274) :=
  moveClause r 5274 (sparseMask 0x19d0cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1657 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5275 (r : Model) : Yes (asgn r) (seeds 5275) :=
  moveClause r 5275 (sparseMask 0x4e0cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1657 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5276 (r : Model) : Yes (asgn r) (seeds 5276) :=
  moveClause r 5276 (sparseMask 0x580cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1658 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5277 (r : Model) : Yes (asgn r) (seeds 5277) :=
  moveClause r 5277 (sparseMask 0x13e0cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1658 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5280 (r : Model) : Yes (asgn r) (seeds 5280) :=
  moveClause r 5280 (sparseMask 0x630147079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 10 6 h0 h1 h2

theorem seed5282 (r : Model) : Yes (asgn r) (seeds 5282) :=
  moveClause r 5282 (sparseMask 0x17d0cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1659 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed5283 (r : Model) : Yes (asgn r) (seeds 5283) :=
  moveClause r 5283 (sparseMask 0x440cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1659 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5284 (r : Model) : Yes (asgn r) (seeds 5284) :=
  moveClause r 5284 (sparseMask 0x15e0cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1659 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5285 (r : Model) : Yes (asgn r) (seeds 5285) :=
  moveClause r 5285 (sparseMask 0x19d0cf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1660 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5286 (r : Model) : Yes (asgn r) (seeds 5286) :=
  moveClause r 5286 (sparseMask 0x4e0cf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1660 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5287 (r : Model) : Yes (asgn r) (seeds 5287) :=
  moveClause r 5287 (sparseMask 0x1620cf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1660 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5288 (r : Model) : Yes (asgn r) (seeds 5288) :=
  moveClause r 5288 (sparseMask 0x580cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1661 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5289 (r : Model) : Yes (asgn r) (seeds 5289) :=
  moveClause r 5289 (sparseMask 0x1660cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1661 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5292 (r : Model) : Yes (asgn r) (seeds 5292) :=
  moveClause r 5292 (sparseMask 0x63016f0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.triangle 0 10 7 h0 h1 h2

theorem seed5294 (r : Model) : Yes (asgn r) (seeds 5294) :=
  moveClause r 5294 (sparseMask 0x19d0cf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1662 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5295 (r : Model) : Yes (asgn r) (seeds 5295) :=
  moveClause r 5295 (sparseMask 0x1840cf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1662 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5296 (r : Model) : Yes (asgn r) (seeds 5296) :=
  moveClause r 5296 (sparseMask 0x1b70cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1663 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5297 (r : Model) : Yes (asgn r) (seeds 5297) :=
  moveClause r 5297 (sparseMask 0x1880cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1663 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5300 (r : Model) : Yes (asgn r) (seeds 5300) :=
  moveClause r 5300 (sparseMask 0x63019108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 10 8 h0 h1 h2

theorem seed5302 (r : Model) : Yes (asgn r) (seeds 5302) :=
  moveClause r 5302 (sparseMask 0x1b70cfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1664 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5303 (r : Model) : Yes (asgn r) (seeds 5303) :=
  moveClause r 5303 (sparseMask 0x1a40cfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1664 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5306 (r : Model) : Yes (asgn r) (seeds 5306) :=
  moveClause r 5306 (sparseMask 0x6301ad096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 10 9 h0 h1 h2

theorem seed5309 (r : Model) : Yes (asgn r) (seeds 5309) :=
  moveClause r 5309 (sparseMask 0x5006b0207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq55 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.triangle 1 0 2 h0 h1 h2

theorem seed5311 (r : Model) : Yes (asgn r) (seeds 5311) :=
  moveClause r 5311 (sparseMask 0x2f0cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1665 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed5312 (r : Model) : Yes (asgn r) (seeds 5312) :=
  moveClause r 5312 (sparseMask 0xa0cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1665 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5313 (r : Model) : Yes (asgn r) (seeds 5313) :=
  moveClause r 5313 (sparseMask 0x8c0cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1665 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5314 (r : Model) : Yes (asgn r) (seeds 5314) :=
  moveClause r 5314 (sparseMask 0x390d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1666 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed5315 (r : Model) : Yes (asgn r) (seeds 5315) :=
  moveClause r 5315 (sparseMask 0x100d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1666 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5316 (r : Model) : Yes (asgn r) (seeds 5316) :=
  moveClause r 5316 (sparseMask 0x900d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1666 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5317 (r : Model) : Yes (asgn r) (seeds 5317) :=
  moveClause r 5317 (sparseMask 0x430d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1667 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed5318 (r : Model) : Yes (asgn r) (seeds 5318) :=
  moveClause r 5318 (sparseMask 0x160d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1667 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5319 (r : Model) : Yes (asgn r) (seeds 5319) :=
  moveClause r 5319 (sparseMask 0x940d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1667 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5320 (r : Model) : Yes (asgn r) (seeds 5320) :=
  moveClause r 5320 (sparseMask 0x4d0d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1668 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5321 (r : Model) : Yes (asgn r) (seeds 5321) :=
  moveClause r 5321 (sparseMask 0x1c0d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1668 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5322 (r : Model) : Yes (asgn r) (seeds 5322) :=
  moveClause r 5322 (sparseMask 0x980d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1668 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5323 (r : Model) : Yes (asgn r) (seeds 5323) :=
  moveClause r 5323 (sparseMask 0x220d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1669 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5324 (r : Model) : Yes (asgn r) (seeds 5324) :=
  moveClause r 5324 (sparseMask 0x9c0d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1669 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5325 (r : Model) : Yes (asgn r) (seeds 5325) :=
  moveClause r 5325 (sparseMask 0x610d09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1670 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5326 (r : Model) : Yes (asgn r) (seeds 5326) :=
  moveClause r 5326 (sparseMask 0x280d09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1670 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5327 (r : Model) : Yes (asgn r) (seeds 5327) :=
  moveClause r 5327 (sparseMask 0xa00d09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1670 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5329 (r : Model) : Yes (asgn r) (seeds 5329) :=
  moveClause r 5329 (sparseMask 0x500a50229) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq84 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 0 3 h0 h1 h2

theorem seed5331 (r : Model) : Yes (asgn r) (seeds 5331) :=
  moveClause r 5331 (sparseMask 0x2f0d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1671 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed5332 (r : Model) : Yes (asgn r) (seeds 5332) :=
  moveClause r 5332 (sparseMask 0xa0d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1671 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5333 (r : Model) : Yes (asgn r) (seeds 5333) :=
  moveClause r 5333 (sparseMask 0xc60d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1671 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5334 (r : Model) : Yes (asgn r) (seeds 5334) :=
  moveClause r 5334 (sparseMask 0x9003000c50d0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1671 r) rfl
  let h1 := pos h (eq25 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := neg h (eq100 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5335 (r : Model) : Yes (asgn r) (seeds 5335) :=
  moveClause r 5335 (sparseMask 0x390d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1672 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed5336 (r : Model) : Yes (asgn r) (seeds 5336) :=
  moveClause r 5336 (sparseMask 0x100d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1672 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5337 (r : Model) : Yes (asgn r) (seeds 5337) :=
  moveClause r 5337 (sparseMask 0xca0d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1672 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5338 (r : Model) : Yes (asgn r) (seeds 5338) :=
  moveClause r 5338 (sparseMask 0x430d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1673 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed5339 (r : Model) : Yes (asgn r) (seeds 5339) :=
  moveClause r 5339 (sparseMask 0x160d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1673 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5340 (r : Model) : Yes (asgn r) (seeds 5340) :=
  moveClause r 5340 (sparseMask 0xce0d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1673 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5341 (r : Model) : Yes (asgn r) (seeds 5341) :=
  moveClause r 5341 (sparseMask 0x4d0d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1674 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5342 (r : Model) : Yes (asgn r) (seeds 5342) :=
  moveClause r 5342 (sparseMask 0x1c0d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1674 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5343 (r : Model) : Yes (asgn r) (seeds 5343) :=
  moveClause r 5343 (sparseMask 0xd20d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1674 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5344 (r : Model) : Yes (asgn r) (seeds 5344) :=
  moveClause r 5344 (sparseMask 0x570d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1675 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed5345 (r : Model) : Yes (asgn r) (seeds 5345) :=
  moveClause r 5345 (sparseMask 0x220d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1675 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5346 (r : Model) : Yes (asgn r) (seeds 5346) :=
  moveClause r 5346 (sparseMask 0xd60d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1675 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5347 (r : Model) : Yes (asgn r) (seeds 5347) :=
  moveClause r 5347 (sparseMask 0x610d15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1676 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5348 (r : Model) : Yes (asgn r) (seeds 5348) :=
  moveClause r 5348 (sparseMask 0x280d15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1676 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5349 (r : Model) : Yes (asgn r) (seeds 5349) :=
  moveClause r 5349 (sparseMask 0xda0d15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1676 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5351 (r : Model) : Yes (asgn r) (seeds 5351) :=
  moveClause r 5351 (sparseMask 0x500df024b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 0 4 h0 h1 h2

theorem seed5353 (r : Model) : Yes (asgn r) (seeds 5353) :=
  moveClause r 5353 (sparseMask 0x2f0d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1677 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed5354 (r : Model) : Yes (asgn r) (seeds 5354) :=
  moveClause r 5354 (sparseMask 0xa0d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1677 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5355 (r : Model) : Yes (asgn r) (seeds 5355) :=
  moveClause r 5355 (sparseMask 0x1000d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1677 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5356 (r : Model) : Yes (asgn r) (seeds 5356) :=
  moveClause r 5356 (sparseMask 0x9003000ff0d18) (by decide +kernel) fun h =>
  let h0 := pos h (eq1677 r) rfl
  let h1 := pos h (eq25 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := neg h (eq129 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5357 (r : Model) : Yes (asgn r) (seeds 5357) :=
  moveClause r 5357 (sparseMask 0x390d19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1678 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed5358 (r : Model) : Yes (asgn r) (seeds 5358) :=
  moveClause r 5358 (sparseMask 0x100d19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1678 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5359 (r : Model) : Yes (asgn r) (seeds 5359) :=
  moveClause r 5359 (sparseMask 0x1040d19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1678 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5360 (r : Model) : Yes (asgn r) (seeds 5360) :=
  moveClause r 5360 (sparseMask 0xf003a01030d1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1678 r) rfl
  let h1 := pos h (eq30 r) rfl
  let h2 := neg h (eq9 r) rfl
  let h3 := neg h (eq131 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5361 (r : Model) : Yes (asgn r) (seeds 5361) :=
  moveClause r 5361 (sparseMask 0x430d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1679 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed5362 (r : Model) : Yes (asgn r) (seeds 5362) :=
  moveClause r 5362 (sparseMask 0x160d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1679 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5363 (r : Model) : Yes (asgn r) (seeds 5363) :=
  moveClause r 5363 (sparseMask 0x1080d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1679 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5364 (r : Model) : Yes (asgn r) (seeds 5364) :=
  moveClause r 5364 (sparseMask 0x15004401070d1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1679 r) rfl
  let h1 := pos h (eq35 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := neg h (eq133 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5365 (r : Model) : Yes (asgn r) (seeds 5365) :=
  moveClause r 5365 (sparseMask 0x4d0d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1680 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5366 (r : Model) : Yes (asgn r) (seeds 5366) :=
  moveClause r 5366 (sparseMask 0x1c0d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1680 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5367 (r : Model) : Yes (asgn r) (seeds 5367) :=
  moveClause r 5367 (sparseMask 0x10c0d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1680 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5368 (r : Model) : Yes (asgn r) (seeds 5368) :=
  moveClause r 5368 (sparseMask 0x570d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1681 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed5369 (r : Model) : Yes (asgn r) (seeds 5369) :=
  moveClause r 5369 (sparseMask 0x220d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1681 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5370 (r : Model) : Yes (asgn r) (seeds 5370) :=
  moveClause r 5370 (sparseMask 0x1100d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1681 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5371 (r : Model) : Yes (asgn r) (seeds 5371) :=
  moveClause r 5371 (sparseMask 0x610d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1682 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5372 (r : Model) : Yes (asgn r) (seeds 5372) :=
  moveClause r 5372 (sparseMask 0x280d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1682 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5373 (r : Model) : Yes (asgn r) (seeds 5373) :=
  moveClause r 5373 (sparseMask 0x1140d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1682 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5375 (r : Model) : Yes (asgn r) (seeds 5375) :=
  moveClause r 5375 (sparseMask 0x500310269) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 0 5 h0 h1 h2

theorem seed5377 (r : Model) : Yes (asgn r) (seeds 5377) :=
  moveClause r 5377 (sparseMask 0x390d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1683 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed5378 (r : Model) : Yes (asgn r) (seeds 5378) :=
  moveClause r 5378 (sparseMask 0x100d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1683 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5379 (r : Model) : Yes (asgn r) (seeds 5379) :=
  moveClause r 5379 (sparseMask 0x1320d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1683 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5380 (r : Model) : Yes (asgn r) (seeds 5380) :=
  moveClause r 5380 (sparseMask 0x430d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1684 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed5381 (r : Model) : Yes (asgn r) (seeds 5381) :=
  moveClause r 5381 (sparseMask 0x160d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1684 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5382 (r : Model) : Yes (asgn r) (seeds 5382) :=
  moveClause r 5382 (sparseMask 0x1360d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1684 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5383 (r : Model) : Yes (asgn r) (seeds 5383) :=
  moveClause r 5383 (sparseMask 0x4d0d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1685 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5384 (r : Model) : Yes (asgn r) (seeds 5384) :=
  moveClause r 5384 (sparseMask 0x1c0d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1685 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5385 (r : Model) : Yes (asgn r) (seeds 5385) :=
  moveClause r 5385 (sparseMask 0x13a0d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1685 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed5386 (r : Model) : Yes (asgn r) (seeds 5386) :=
  moveClause r 5386 (sparseMask 0x220d29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1686 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5387 (r : Model) : Yes (asgn r) (seeds 5387) :=
  moveClause r 5387 (sparseMask 0x13e0d29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1686 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5388 (r : Model) : Yes (asgn r) (seeds 5388) :=
  moveClause r 5388 (sparseMask 0x280d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1687 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5389 (r : Model) : Yes (asgn r) (seeds 5389) :=
  moveClause r 5389 (sparseMask 0x1420d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1687 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5391 (r : Model) : Yes (asgn r) (seeds 5391) :=
  moveClause r 5391 (sparseMask 0x5003b0283) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq31 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 0 6 h0 h1 h2

theorem seed5393 (r : Model) : Yes (asgn r) (seeds 5393) :=
  moveClause r 5393 (sparseMask 0x430d2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1688 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed5394 (r : Model) : Yes (asgn r) (seeds 5394) :=
  moveClause r 5394 (sparseMask 0x160d2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1688 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5395 (r : Model) : Yes (asgn r) (seeds 5395) :=
  moveClause r 5395 (sparseMask 0x15e0d2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1688 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5396 (r : Model) : Yes (asgn r) (seeds 5396) :=
  moveClause r 5396 (sparseMask 0x4d0d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1689 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5397 (r : Model) : Yes (asgn r) (seeds 5397) :=
  moveClause r 5397 (sparseMask 0x1c0d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1689 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5398 (r : Model) : Yes (asgn r) (seeds 5398) :=
  moveClause r 5398 (sparseMask 0x1620d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1689 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5399 (r : Model) : Yes (asgn r) (seeds 5399) :=
  moveClause r 5399 (sparseMask 0x570d31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1690 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

end ElevenFiveSAT
