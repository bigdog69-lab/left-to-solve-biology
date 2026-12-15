import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19260 (r : Model) : Yes (asgn r) (seeds 19260) :=
  moveClause r 19260 (sparseMask 0x29612963) (by decide +kernel) fun h =>
  let h0 := neg h (eq5579 r) rfl
  let h1 := neg h (eq5578 r) rfl
  h0.1 h1

theorem seed19261 (r : Model) : Yes (asgn r) (seeds 19261) :=
  moveClause r 19261 (sparseMask 0xa412963) (by decide +kernel) fun h =>
  let h0 := neg h (eq5579 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.1 h1

theorem seed19262 (r : Model) : Yes (asgn r) (seeds 19262) :=
  moveClause r 19262 (sparseMask 0x8732963) (by decide +kernel) fun h =>
  let h0 := neg h (eq5579 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed19263 (r : Model) : Yes (asgn r) (seeds 19263) :=
  moveClause r 19263 (sparseMask 0x8740a4229622964) (by decide +kernel) fun h =>
  let h0 := pos h (eq5579 r) rfl
  let h1 := pos h (eq5578 r) rfl
  let h2 := pos h (eq1314 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19264 (r : Model) : Yes (asgn r) (seeds 19264) :=
  moveClause r 19264 (sparseMask 0x272965) (by decide +kernel) fun h =>
  let h0 := neg h (eq5580 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed19265 (r : Model) : Yes (asgn r) (seeds 19265) :=
  moveClause r 19265 (sparseMask 0x2801b82966) (by decide +kernel) fun h =>
  let h0 := pos h (eq5580 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19266 (r : Model) : Yes (asgn r) (seeds 19266) :=
  moveClause r 19266 (sparseMask 0x29652967) (by decide +kernel) fun h =>
  let h0 := neg h (eq5581 r) rfl
  let h1 := neg h (eq5580 r) rfl
  h0.1 h1

theorem seed19267 (r : Model) : Yes (asgn r) (seeds 19267) :=
  moveClause r 19267 (sparseMask 0xa4d2967) (by decide +kernel) fun h =>
  let h0 := neg h (eq5581 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.1 h1

theorem seed19268 (r : Model) : Yes (asgn r) (seeds 19268) :=
  moveClause r 19268 (sparseMask 0x9812967) (by decide +kernel) fun h =>
  let h0 := neg h (eq5581 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.2 h1

theorem seed19269 (r : Model) : Yes (asgn r) (seeds 19269) :=
  moveClause r 19269 (sparseMask 0x9820a4e29662968) (by decide +kernel) fun h =>
  let h0 := pos h (eq5581 r) rfl
  let h1 := pos h (eq5580 r) rfl
  let h2 := pos h (eq1320 r) rfl
  let h3 := pos h (eq1218 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19271 (r : Model) : Yes (asgn r) (seeds 19271) :=
  moveClause r 19271 (sparseMask 0x32969) (by decide +kernel) fun h =>
  let h0 := neg h (eq5582 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed19272 (r : Model) : Yes (asgn r) (seeds 19272) :=
  moveClause r 19272 (sparseMask 0xa4f296b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5583 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed19273 (r : Model) : Yes (asgn r) (seeds 19273) :=
  moveClause r 19273 (sparseMask 0x65296b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5583 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.2 h1

theorem seed19274 (r : Model) : Yes (asgn r) (seeds 19274) :=
  moveClause r 19274 (sparseMask 0x660a50296a296c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5583 r) rfl
  let h1 := pos h (eq5582 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq52 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19275 (r : Model) : Yes (asgn r) (seeds 19275) :=
  moveClause r 19275 (sparseMask 0x205296d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5584 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19276 (r : Model) : Yes (asgn r) (seeds 19276) :=
  moveClause r 19276 (sparseMask 0x860206296e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5584 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19277 (r : Model) : Yes (asgn r) (seeds 19277) :=
  moveClause r 19277 (sparseMask 0x296d296f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5585 r) rfl
  let h1 := neg h (eq5584 r) rfl
  h0.1 h1

theorem seed19278 (r : Model) : Yes (asgn r) (seeds 19278) :=
  moveClause r 19278 (sparseMask 0x9e3296f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5585 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed19279 (r : Model) : Yes (asgn r) (seeds 19279) :=
  moveClause r 19279 (sparseMask 0x311296f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5585 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.2 h1

theorem seed19280 (r : Model) : Yes (asgn r) (seeds 19280) :=
  moveClause r 19280 (sparseMask 0x31209e4296e2970) (by decide +kernel) fun h =>
  let h0 := pos h (eq5585 r) rfl
  let h1 := pos h (eq5584 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq394 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19281 (r : Model) : Yes (asgn r) (seeds 19281) :=
  moveClause r 19281 (sparseMask 0x2272971) (by decide +kernel) fun h =>
  let h0 := neg h (eq5586 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19282 (r : Model) : Yes (asgn r) (seeds 19282) :=
  moveClause r 19282 (sparseMask 0xbf2971) (by decide +kernel) fun h =>
  let h0 := neg h (eq5586 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed19283 (r : Model) : Yes (asgn r) (seeds 19283) :=
  moveClause r 19283 (sparseMask 0xc002282972) (by decide +kernel) fun h =>
  let h0 := pos h (eq5586 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19284 (r : Model) : Yes (asgn r) (seeds 19284) :=
  moveClause r 19284 (sparseMask 0x29712973) (by decide +kernel) fun h =>
  let h0 := neg h (eq5587 r) rfl
  let h1 := neg h (eq5586 r) rfl
  h0.1 h1

theorem seed19285 (r : Model) : Yes (asgn r) (seeds 19285) :=
  moveClause r 19285 (sparseMask 0x9f92973) (by decide +kernel) fun h =>
  let h0 := neg h (eq5587 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed19286 (r : Model) : Yes (asgn r) (seeds 19286) :=
  moveClause r 19286 (sparseMask 0x41f2973) (by decide +kernel) fun h =>
  let h0 := neg h (eq5587 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.2 h1

theorem seed19287 (r : Model) : Yes (asgn r) (seeds 19287) :=
  moveClause r 19287 (sparseMask 0x42009fa29722974) (by decide +kernel) fun h =>
  let h0 := pos h (eq5587 r) rfl
  let h1 := pos h (eq5586 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq529 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19288 (r : Model) : Yes (asgn r) (seeds 19288) :=
  moveClause r 19288 (sparseMask 0x2492975) (by decide +kernel) fun h =>
  let h0 := neg h (eq5588 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19289 (r : Model) : Yes (asgn r) (seeds 19289) :=
  moveClause r 19289 (sparseMask 0xf92975) (by decide +kernel) fun h =>
  let h0 := neg h (eq5588 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed19290 (r : Model) : Yes (asgn r) (seeds 19290) :=
  moveClause r 19290 (sparseMask 0xfa024a2976) (by decide +kernel) fun h =>
  let h0 := pos h (eq5588 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19291 (r : Model) : Yes (asgn r) (seeds 19291) :=
  moveClause r 19291 (sparseMask 0x29752977) (by decide +kernel) fun h =>
  let h0 := neg h (eq5589 r) rfl
  let h1 := neg h (eq5588 r) rfl
  h0.1 h1

theorem seed19292 (r : Model) : Yes (asgn r) (seeds 19292) :=
  moveClause r 19292 (sparseMask 0xa0d2977) (by decide +kernel) fun h =>
  let h0 := neg h (eq5589 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed19293 (r : Model) : Yes (asgn r) (seeds 19293) :=
  moveClause r 19293 (sparseMask 0x5272977) (by decide +kernel) fun h =>
  let h0 := neg h (eq5589 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.2 h1

theorem seed19294 (r : Model) : Yes (asgn r) (seeds 19294) :=
  moveClause r 19294 (sparseMask 0x5280a0e29762978) (by decide +kernel) fun h =>
  let h0 := pos h (eq5589 r) rfl
  let h1 := pos h (eq5588 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq661 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19295 (r : Model) : Yes (asgn r) (seeds 19295) :=
  moveClause r 19295 (sparseMask 0x12b2979) (by decide +kernel) fun h =>
  let h0 := neg h (eq5590 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed19296 (r : Model) : Yes (asgn r) (seeds 19296) :=
  moveClause r 19296 (sparseMask 0x92979) (by decide +kernel) fun h =>
  let h0 := neg h (eq5590 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19297 (r : Model) : Yes (asgn r) (seeds 19297) :=
  moveClause r 19297 (sparseMask 0xa012c297a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5590 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19298 (r : Model) : Yes (asgn r) (seeds 19298) :=
  moveClause r 19298 (sparseMask 0x2979297b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5591 r) rfl
  let h1 := neg h (eq5590 r) rfl
  h0.1 h1

theorem seed19299 (r : Model) : Yes (asgn r) (seeds 19299) :=
  moveClause r 19299 (sparseMask 0xa1d297b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5591 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.1 h1

theorem seed19300 (r : Model) : Yes (asgn r) (seeds 19300) :=
  moveClause r 19300 (sparseMask 0x621297b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5591 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.2 h1

theorem seed19301 (r : Model) : Yes (asgn r) (seeds 19301) :=
  moveClause r 19301 (sparseMask 0x6220a1e297a297c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5591 r) rfl
  let h1 := pos h (eq5590 r) rfl
  let h2 := pos h (eq1296 r) rfl
  let h3 := pos h (eq786 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19302 (r : Model) : Yes (asgn r) (seeds 19302) :=
  moveClause r 19302 (sparseMask 0x157297d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5592 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed19303 (r : Model) : Yes (asgn r) (seeds 19303) :=
  moveClause r 19303 (sparseMask 0xf297d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5592 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19304 (r : Model) : Yes (asgn r) (seeds 19304) :=
  moveClause r 19304 (sparseMask 0x100158297e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5592 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19305 (r : Model) : Yes (asgn r) (seeds 19305) :=
  moveClause r 19305 (sparseMask 0x297d297f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5593 r) rfl
  let h1 := neg h (eq5592 r) rfl
  h0.1 h1

theorem seed19306 (r : Model) : Yes (asgn r) (seeds 19306) :=
  moveClause r 19306 (sparseMask 0xa2b297f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5593 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.1 h1

theorem seed19307 (r : Model) : Yes (asgn r) (seeds 19307) :=
  moveClause r 19307 (sparseMask 0x6ff297f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5593 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.2 h1

theorem seed19308 (r : Model) : Yes (asgn r) (seeds 19308) :=
  moveClause r 19308 (sparseMask 0x7000a2c297e2980) (by decide +kernel) fun h =>
  let h0 := pos h (eq5593 r) rfl
  let h1 := pos h (eq5592 r) rfl
  let h2 := pos h (eq1303 r) rfl
  let h3 := pos h (eq897 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19309 (r : Model) : Yes (asgn r) (seeds 19309) :=
  moveClause r 19309 (sparseMask 0x17d2981) (by decide +kernel) fun h =>
  let h0 := neg h (eq5594 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed19310 (r : Model) : Yes (asgn r) (seeds 19310) :=
  moveClause r 19310 (sparseMask 0x152981) (by decide +kernel) fun h =>
  let h0 := neg h (eq5594 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed19311 (r : Model) : Yes (asgn r) (seeds 19311) :=
  moveClause r 19311 (sparseMask 0x16017e2982) (by decide +kernel) fun h =>
  let h0 := pos h (eq5594 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19312 (r : Model) : Yes (asgn r) (seeds 19312) :=
  moveClause r 19312 (sparseMask 0x29812983) (by decide +kernel) fun h =>
  let h0 := neg h (eq5595 r) rfl
  let h1 := neg h (eq5594 r) rfl
  h0.1 h1

theorem seed19313 (r : Model) : Yes (asgn r) (seeds 19313) :=
  moveClause r 19313 (sparseMask 0xa372983) (by decide +kernel) fun h =>
  let h0 := neg h (eq5595 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.1 h1

theorem seed19314 (r : Model) : Yes (asgn r) (seeds 19314) :=
  moveClause r 19314 (sparseMask 0x7c72983) (by decide +kernel) fun h =>
  let h0 := neg h (eq5595 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.2 h1

theorem seed19315 (r : Model) : Yes (asgn r) (seeds 19315) :=
  moveClause r 19315 (sparseMask 0x7c80a3829822984) (by decide +kernel) fun h =>
  let h0 := pos h (eq5595 r) rfl
  let h1 := pos h (eq5594 r) rfl
  let h2 := pos h (eq1309 r) rfl
  let h3 := pos h (eq997 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19316 (r : Model) : Yes (asgn r) (seeds 19316) :=
  moveClause r 19316 (sparseMask 0x19d2985) (by decide +kernel) fun h =>
  let h0 := neg h (eq5596 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed19317 (r : Model) : Yes (asgn r) (seeds 19317) :=
  moveClause r 19317 (sparseMask 0x1b2985) (by decide +kernel) fun h =>
  let h0 := neg h (eq5596 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed19318 (r : Model) : Yes (asgn r) (seeds 19318) :=
  moveClause r 19318 (sparseMask 0x1c019e2986) (by decide +kernel) fun h =>
  let h0 := pos h (eq5596 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19319 (r : Model) : Yes (asgn r) (seeds 19319) :=
  moveClause r 19319 (sparseMask 0x29852987) (by decide +kernel) fun h =>
  let h0 := neg h (eq5597 r) rfl
  let h1 := neg h (eq5596 r) rfl
  h0.1 h1

theorem seed19320 (r : Model) : Yes (asgn r) (seeds 19320) :=
  moveClause r 19320 (sparseMask 0xa412987) (by decide +kernel) fun h =>
  let h0 := neg h (eq5597 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.1 h1

theorem seed19321 (r : Model) : Yes (asgn r) (seeds 19321) :=
  moveClause r 19321 (sparseMask 0x8792987) (by decide +kernel) fun h =>
  let h0 := neg h (eq5597 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.2 h1

theorem seed19322 (r : Model) : Yes (asgn r) (seeds 19322) :=
  moveClause r 19322 (sparseMask 0x87a0a4229862988) (by decide +kernel) fun h =>
  let h0 := pos h (eq5597 r) rfl
  let h1 := pos h (eq5596 r) rfl
  let h2 := pos h (eq1314 r) rfl
  let h3 := pos h (eq1086 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19323 (r : Model) : Yes (asgn r) (seeds 19323) :=
  moveClause r 19323 (sparseMask 0x1b72989) (by decide +kernel) fun h =>
  let h0 := neg h (eq5598 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed19324 (r : Model) : Yes (asgn r) (seeds 19324) :=
  moveClause r 19324 (sparseMask 0x212989) (by decide +kernel) fun h =>
  let h0 := neg h (eq5598 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed19325 (r : Model) : Yes (asgn r) (seeds 19325) :=
  moveClause r 19325 (sparseMask 0x2201b8298a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5598 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19326 (r : Model) : Yes (asgn r) (seeds 19326) :=
  moveClause r 19326 (sparseMask 0x2989298b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5599 r) rfl
  let h1 := neg h (eq5598 r) rfl
  h0.1 h1

theorem seed19327 (r : Model) : Yes (asgn r) (seeds 19327) :=
  moveClause r 19327 (sparseMask 0xa49298b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5599 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.1 h1

theorem seed19328 (r : Model) : Yes (asgn r) (seeds 19328) :=
  moveClause r 19328 (sparseMask 0x90f298b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5599 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.2 h1

theorem seed19329 (r : Model) : Yes (asgn r) (seeds 19329) :=
  moveClause r 19329 (sparseMask 0x9100a4a298a298c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5599 r) rfl
  let h1 := pos h (eq5598 r) rfl
  let h2 := pos h (eq1318 r) rfl
  let h3 := pos h (eq1161 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19331 (r : Model) : Yes (asgn r) (seeds 19331) :=
  moveClause r 19331 (sparseMask 0x6d298d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5600 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed19332 (r : Model) : Yes (asgn r) (seeds 19332) :=
  moveClause r 19332 (sparseMask 0x9e9298f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5601 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed19333 (r : Model) : Yes (asgn r) (seeds 19333) :=
  moveClause r 19333 (sparseMask 0x9d1298f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5601 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.2 h1

theorem seed19334 (r : Model) : Yes (asgn r) (seeds 19334) :=
  moveClause r 19334 (sparseMask 0x9d209ea298e2990) (by decide +kernel) fun h =>
  let h0 := pos h (eq5601 r) rfl
  let h1 := pos h (eq5600 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq1258 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19335 (r : Model) : Yes (asgn r) (seeds 19335) :=
  moveClause r 19335 (sparseMask 0x2272991) (by decide +kernel) fun h =>
  let h0 := neg h (eq5602 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19336 (r : Model) : Yes (asgn r) (seeds 19336) :=
  moveClause r 19336 (sparseMask 0x2052991) (by decide +kernel) fun h =>
  let h0 := neg h (eq5602 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.2 h1

theorem seed19337 (r : Model) : Yes (asgn r) (seeds 19337) :=
  moveClause r 19337 (sparseMask 0x20602282992) (by decide +kernel) fun h =>
  let h0 := pos h (eq5602 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19338 (r : Model) : Yes (asgn r) (seeds 19338) :=
  moveClause r 19338 (sparseMask 0x29912993) (by decide +kernel) fun h =>
  let h0 := neg h (eq5603 r) rfl
  let h1 := neg h (eq5602 r) rfl
  h0.1 h1

theorem seed19339 (r : Model) : Yes (asgn r) (seeds 19339) :=
  moveClause r 19339 (sparseMask 0xac32993) (by decide +kernel) fun h =>
  let h0 := neg h (eq5603 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed19340 (r : Model) : Yes (asgn r) (seeds 19340) :=
  moveClause r 19340 (sparseMask 0xa5f2993) (by decide +kernel) fun h =>
  let h0 := neg h (eq5603 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.2 h1

theorem seed19341 (r : Model) : Yes (asgn r) (seeds 19341) :=
  moveClause r 19341 (sparseMask 0xa600ac429922994) (by decide +kernel) fun h =>
  let h0 := pos h (eq5603 r) rfl
  let h1 := pos h (eq5602 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq1329 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19342 (r : Model) : Yes (asgn r) (seeds 19342) :=
  moveClause r 19342 (sparseMask 0x45f2995) (by decide +kernel) fun h =>
  let h0 := neg h (eq5604 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed19343 (r : Model) : Yes (asgn r) (seeds 19343) :=
  moveClause r 19343 (sparseMask 0x3572995) (by decide +kernel) fun h =>
  let h0 := neg h (eq5604 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.2 h1

theorem seed19344 (r : Model) : Yes (asgn r) (seeds 19344) :=
  moveClause r 19344 (sparseMask 0x35804602996) (by decide +kernel) fun h =>
  let h0 := pos h (eq5604 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq429 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19345 (r : Model) : Yes (asgn r) (seeds 19345) :=
  moveClause r 19345 (sparseMask 0x29952997) (by decide +kernel) fun h =>
  let h0 := neg h (eq5605 r) rfl
  let h1 := neg h (eq5604 r) rfl
  h0.1 h1

theorem seed19346 (r : Model) : Yes (asgn r) (seeds 19346) :=
  moveClause r 19346 (sparseMask 0xadf2997) (by decide +kernel) fun h =>
  let h0 := neg h (eq5605 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed19347 (r : Model) : Yes (asgn r) (seeds 19347) :=
  moveClause r 19347 (sparseMask 0xa7d2997) (by decide +kernel) fun h =>
  let h0 := neg h (eq5605 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.2 h1

theorem seed19348 (r : Model) : Yes (asgn r) (seeds 19348) :=
  moveClause r 19348 (sparseMask 0xa7e0ae029962998) (by decide +kernel) fun h =>
  let h0 := pos h (eq5605 r) rfl
  let h1 := pos h (eq5604 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq1344 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19349 (r : Model) : Yes (asgn r) (seeds 19349) :=
  moveClause r 19349 (sparseMask 0xab2999) (by decide +kernel) fun h =>
  let h0 := neg h (eq5606 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed19350 (r : Model) : Yes (asgn r) (seeds 19350) :=
  moveClause r 19350 (sparseMask 0x712999) (by decide +kernel) fun h =>
  let h0 := neg h (eq5606 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19351 (r : Model) : Yes (asgn r) (seeds 19351) :=
  moveClause r 19351 (sparseMask 0x7200ac299a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5606 r) rfl
  let h1 := pos h (eq87 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19352 (r : Model) : Yes (asgn r) (seeds 19352) :=
  moveClause r 19352 (sparseMask 0x2999299b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5607 r) rfl
  let h1 := neg h (eq5606 r) rfl
  h0.1 h1

theorem seed19353 (r : Model) : Yes (asgn r) (seeds 19353) :=
  moveClause r 19353 (sparseMask 0xaed299b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5607 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed19354 (r : Model) : Yes (asgn r) (seeds 19354) :=
  moveClause r 19354 (sparseMask 0xa8b299b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5607 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.2 h1

theorem seed19355 (r : Model) : Yes (asgn r) (seeds 19355) :=
  moveClause r 19355 (sparseMask 0xa8c0aee299a299c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5607 r) rfl
  let h1 := pos h (eq5606 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq1351 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19356 (r : Model) : Yes (asgn r) (seeds 19356) :=
  moveClause r 19356 (sparseMask 0xaf299d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5608 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed19357 (r : Model) : Yes (asgn r) (seeds 19357) :=
  moveClause r 19357 (sparseMask 0x75299d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5608 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19358 (r : Model) : Yes (asgn r) (seeds 19358) :=
  moveClause r 19358 (sparseMask 0x7600b0299e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5608 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19359 (r : Model) : Yes (asgn r) (seeds 19359) :=
  moveClause r 19359 (sparseMask 0x299d299f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5609 r) rfl
  let h1 := neg h (eq5608 r) rfl
  h0.1 h1

theorem seed19360 (r : Model) : Yes (asgn r) (seeds 19360) :=
  moveClause r 19360 (sparseMask 0xaf9299f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5609 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed19361 (r : Model) : Yes (asgn r) (seeds 19361) :=
  moveClause r 19361 (sparseMask 0xa97299f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5609 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.2 h1

theorem seed19362 (r : Model) : Yes (asgn r) (seeds 19362) :=
  moveClause r 19362 (sparseMask 0xa980afa299e29a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5609 r) rfl
  let h1 := pos h (eq5608 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq1357 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19363 (r : Model) : Yes (asgn r) (seeds 19363) :=
  moveClause r 19363 (sparseMask 0xb329a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5610 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed19364 (r : Model) : Yes (asgn r) (seeds 19364) :=
  moveClause r 19364 (sparseMask 0x7929a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5610 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19365 (r : Model) : Yes (asgn r) (seeds 19365) :=
  moveClause r 19365 (sparseMask 0x7a00b429a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5610 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19366 (r : Model) : Yes (asgn r) (seeds 19366) :=
  moveClause r 19366 (sparseMask 0x29a129a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5611 r) rfl
  let h1 := neg h (eq5610 r) rfl
  h0.1 h1

theorem seed19367 (r : Model) : Yes (asgn r) (seeds 19367) :=
  moveClause r 19367 (sparseMask 0xb0329a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5611 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed19368 (r : Model) : Yes (asgn r) (seeds 19368) :=
  moveClause r 19368 (sparseMask 0xaa129a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5611 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.2 h1

theorem seed19369 (r : Model) : Yes (asgn r) (seeds 19369) :=
  moveClause r 19369 (sparseMask 0xaa20b0429a229a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5611 r) rfl
  let h1 := pos h (eq5610 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq1362 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19370 (r : Model) : Yes (asgn r) (seeds 19370) :=
  moveClause r 19370 (sparseMask 0xb729a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5612 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed19371 (r : Model) : Yes (asgn r) (seeds 19371) :=
  moveClause r 19371 (sparseMask 0x7d29a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5612 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19372 (r : Model) : Yes (asgn r) (seeds 19372) :=
  moveClause r 19372 (sparseMask 0x7e00b829a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5612 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19373 (r : Model) : Yes (asgn r) (seeds 19373) :=
  moveClause r 19373 (sparseMask 0x29a529a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5613 r) rfl
  let h1 := neg h (eq5612 r) rfl
  h0.1 h1

theorem seed19374 (r : Model) : Yes (asgn r) (seeds 19374) :=
  moveClause r 19374 (sparseMask 0xb0b29a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5613 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed19375 (r : Model) : Yes (asgn r) (seeds 19375) :=
  moveClause r 19375 (sparseMask 0xaa929a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5613 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.2 h1

theorem seed19376 (r : Model) : Yes (asgn r) (seeds 19376) :=
  moveClause r 19376 (sparseMask 0xaaa0b0c29a629a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5613 r) rfl
  let h1 := pos h (eq5612 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1366 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19377 (r : Model) : Yes (asgn r) (seeds 19377) :=
  moveClause r 19377 (sparseMask 0xbb29a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5614 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed19378 (r : Model) : Yes (asgn r) (seeds 19378) :=
  moveClause r 19378 (sparseMask 0x8129a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5614 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19379 (r : Model) : Yes (asgn r) (seeds 19379) :=
  moveClause r 19379 (sparseMask 0x8200bc29aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5614 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19380 (r : Model) : Yes (asgn r) (seeds 19380) :=
  moveClause r 19380 (sparseMask 0x29a929ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5615 r) rfl
  let h1 := neg h (eq5614 r) rfl
  h0.1 h1

theorem seed19381 (r : Model) : Yes (asgn r) (seeds 19381) :=
  moveClause r 19381 (sparseMask 0xb1129ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5615 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed19382 (r : Model) : Yes (asgn r) (seeds 19382) :=
  moveClause r 19382 (sparseMask 0xaaf29ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5615 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.2 h1

theorem seed19383 (r : Model) : Yes (asgn r) (seeds 19383) :=
  moveClause r 19383 (sparseMask 0xab00b1229aa29ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5615 r) rfl
  let h1 := pos h (eq5614 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1369 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19384 (r : Model) : Yes (asgn r) (seeds 19384) :=
  moveClause r 19384 (sparseMask 0xbf29ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5616 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed19385 (r : Model) : Yes (asgn r) (seeds 19385) :=
  moveClause r 19385 (sparseMask 0x8529ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5616 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19386 (r : Model) : Yes (asgn r) (seeds 19386) :=
  moveClause r 19386 (sparseMask 0x8600c029ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5616 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19387 (r : Model) : Yes (asgn r) (seeds 19387) :=
  moveClause r 19387 (sparseMask 0x29ad29af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5617 r) rfl
  let h1 := neg h (eq5616 r) rfl
  h0.1 h1

theorem seed19388 (r : Model) : Yes (asgn r) (seeds 19388) :=
  moveClause r 19388 (sparseMask 0xb1529af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5617 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed19389 (r : Model) : Yes (asgn r) (seeds 19389) :=
  moveClause r 19389 (sparseMask 0xab329af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5617 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.2 h1

theorem seed19390 (r : Model) : Yes (asgn r) (seeds 19390) :=
  moveClause r 19390 (sparseMask 0xab40b1629ae29b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5617 r) rfl
  let h1 := pos h (eq5616 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1371 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19392 (r : Model) : Yes (asgn r) (seeds 19392) :=
  moveClause r 19392 (sparseMask 0x6d29b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5618 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed19393 (r : Model) : Yes (asgn r) (seeds 19393) :=
  moveClause r 19393 (sparseMask 0x9fd29b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5619 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed19394 (r : Model) : Yes (asgn r) (seeds 19394) :=
  moveClause r 19394 (sparseMask 0x9d129b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5619 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.2 h1

theorem seed19395 (r : Model) : Yes (asgn r) (seeds 19395) :=
  moveClause r 19395 (sparseMask 0x9d209fe29b229b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5619 r) rfl
  let h1 := pos h (eq5618 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq1258 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19396 (r : Model) : Yes (asgn r) (seeds 19396) :=
  moveClause r 19396 (sparseMask 0x24929b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5620 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19397 (r : Model) : Yes (asgn r) (seeds 19397) :=
  moveClause r 19397 (sparseMask 0x20529b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5620 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.2 h1

theorem seed19398 (r : Model) : Yes (asgn r) (seeds 19398) :=
  moveClause r 19398 (sparseMask 0x206024a29b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5620 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19399 (r : Model) : Yes (asgn r) (seeds 19399) :=
  moveClause r 19399 (sparseMask 0x29b529b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5621 r) rfl
  let h1 := neg h (eq5620 r) rfl
  h0.1 h1

theorem seed19400 (r : Model) : Yes (asgn r) (seeds 19400) :=
  moveClause r 19400 (sparseMask 0xb2529b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5621 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed19401 (r : Model) : Yes (asgn r) (seeds 19401) :=
  moveClause r 19401 (sparseMask 0xa5f29b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5621 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.2 h1

theorem seed19402 (r : Model) : Yes (asgn r) (seeds 19402) :=
  moveClause r 19402 (sparseMask 0xa600b2629b629b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5621 r) rfl
  let h1 := pos h (eq5620 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq1329 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19403 (r : Model) : Yes (asgn r) (seeds 19403) :=
  moveClause r 19403 (sparseMask 0x33529b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5622 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.2 h1

theorem seed19404 (r : Model) : Yes (asgn r) (seeds 19404) :=
  moveClause r 19404 (sparseMask 0x336046029ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5622 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq412 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19405 (r : Model) : Yes (asgn r) (seeds 19405) :=
  moveClause r 19405 (sparseMask 0x29b929bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5623 r) rfl
  let h1 := neg h (eq5622 r) rfl
  h0.1 h1

theorem seed19406 (r : Model) : Yes (asgn r) (seeds 19406) :=
  moveClause r 19406 (sparseMask 0xb4129bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5623 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed19407 (r : Model) : Yes (asgn r) (seeds 19407) :=
  moveClause r 19407 (sparseMask 0xa6d29bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5623 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.2 h1

theorem seed19408 (r : Model) : Yes (asgn r) (seeds 19408) :=
  moveClause r 19408 (sparseMask 0xa6e0b4229ba29bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5623 r) rfl
  let h1 := pos h (eq5622 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq1336 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19409 (r : Model) : Yes (asgn r) (seeds 19409) :=
  moveClause r 19409 (sparseMask 0x7129bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5624 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19410 (r : Model) : Yes (asgn r) (seeds 19410) :=
  moveClause r 19410 (sparseMask 0x7200e629be) (by decide +kernel) fun h =>
  let h0 := pos h (eq5624 r) rfl
  let h1 := pos h (eq116 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19411 (r : Model) : Yes (asgn r) (seeds 19411) :=
  moveClause r 19411 (sparseMask 0x29bd29bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5625 r) rfl
  let h1 := neg h (eq5624 r) rfl
  h0.1 h1

theorem seed19412 (r : Model) : Yes (asgn r) (seeds 19412) :=
  moveClause r 19412 (sparseMask 0xb4d29bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5625 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed19413 (r : Model) : Yes (asgn r) (seeds 19413) :=
  moveClause r 19413 (sparseMask 0xa8b29bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5625 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.2 h1

theorem seed19414 (r : Model) : Yes (asgn r) (seeds 19414) :=
  moveClause r 19414 (sparseMask 0xa8c0b4e29be29c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5625 r) rfl
  let h1 := pos h (eq5624 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq1351 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19415 (r : Model) : Yes (asgn r) (seeds 19415) :=
  moveClause r 19415 (sparseMask 0x7529c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5626 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19416 (r : Model) : Yes (asgn r) (seeds 19416) :=
  moveClause r 19416 (sparseMask 0x7600ea29c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5626 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19417 (r : Model) : Yes (asgn r) (seeds 19417) :=
  moveClause r 19417 (sparseMask 0x29c129c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5627 r) rfl
  let h1 := neg h (eq5626 r) rfl
  h0.1 h1

theorem seed19418 (r : Model) : Yes (asgn r) (seeds 19418) :=
  moveClause r 19418 (sparseMask 0xb5929c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5627 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed19419 (r : Model) : Yes (asgn r) (seeds 19419) :=
  moveClause r 19419 (sparseMask 0xa9729c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5627 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.2 h1

theorem seed19420 (r : Model) : Yes (asgn r) (seeds 19420) :=
  moveClause r 19420 (sparseMask 0xa980b5a29c229c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5627 r) rfl
  let h1 := pos h (eq5626 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq1357 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19421 (r : Model) : Yes (asgn r) (seeds 19421) :=
  moveClause r 19421 (sparseMask 0xed29c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5628 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed19422 (r : Model) : Yes (asgn r) (seeds 19422) :=
  moveClause r 19422 (sparseMask 0x7929c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5628 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19423 (r : Model) : Yes (asgn r) (seeds 19423) :=
  moveClause r 19423 (sparseMask 0x7a00ee29c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5628 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19424 (r : Model) : Yes (asgn r) (seeds 19424) :=
  moveClause r 19424 (sparseMask 0x29c529c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5629 r) rfl
  let h1 := neg h (eq5628 r) rfl
  h0.1 h1

theorem seed19425 (r : Model) : Yes (asgn r) (seeds 19425) :=
  moveClause r 19425 (sparseMask 0xb6329c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5629 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed19426 (r : Model) : Yes (asgn r) (seeds 19426) :=
  moveClause r 19426 (sparseMask 0xaa129c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5629 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.2 h1

theorem seed19427 (r : Model) : Yes (asgn r) (seeds 19427) :=
  moveClause r 19427 (sparseMask 0xaa20b6429c629c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5629 r) rfl
  let h1 := pos h (eq5628 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq1362 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19428 (r : Model) : Yes (asgn r) (seeds 19428) :=
  moveClause r 19428 (sparseMask 0xf129c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5630 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed19429 (r : Model) : Yes (asgn r) (seeds 19429) :=
  moveClause r 19429 (sparseMask 0x7d29c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5630 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19430 (r : Model) : Yes (asgn r) (seeds 19430) :=
  moveClause r 19430 (sparseMask 0x7e00f229ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5630 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19431 (r : Model) : Yes (asgn r) (seeds 19431) :=
  moveClause r 19431 (sparseMask 0x29c929cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5631 r) rfl
  let h1 := neg h (eq5630 r) rfl
  h0.1 h1

theorem seed19432 (r : Model) : Yes (asgn r) (seeds 19432) :=
  moveClause r 19432 (sparseMask 0xb6b29cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5631 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed19433 (r : Model) : Yes (asgn r) (seeds 19433) :=
  moveClause r 19433 (sparseMask 0xaa929cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5631 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.2 h1

theorem seed19434 (r : Model) : Yes (asgn r) (seeds 19434) :=
  moveClause r 19434 (sparseMask 0xaaa0b6c29ca29cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5631 r) rfl
  let h1 := pos h (eq5630 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1366 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19435 (r : Model) : Yes (asgn r) (seeds 19435) :=
  moveClause r 19435 (sparseMask 0xf529cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5632 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed19436 (r : Model) : Yes (asgn r) (seeds 19436) :=
  moveClause r 19436 (sparseMask 0x8129cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5632 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19437 (r : Model) : Yes (asgn r) (seeds 19437) :=
  moveClause r 19437 (sparseMask 0x8200f629ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5632 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19438 (r : Model) : Yes (asgn r) (seeds 19438) :=
  moveClause r 19438 (sparseMask 0x29cd29cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5633 r) rfl
  let h1 := neg h (eq5632 r) rfl
  h0.1 h1

theorem seed19439 (r : Model) : Yes (asgn r) (seeds 19439) :=
  moveClause r 19439 (sparseMask 0xb7129cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5633 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

end ElevenFiveSAT
