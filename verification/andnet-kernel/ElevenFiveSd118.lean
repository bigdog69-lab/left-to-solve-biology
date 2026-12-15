import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21240 (r : Model) : Yes (asgn r) (seeds 21240) :=
  moveClause r 21240 (sparseMask 0x7bb2e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6209 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed21241 (r : Model) : Yes (asgn r) (seeds 21241) :=
  moveClause r 21241 (sparseMask 0x7bc07c22e4e2e50) (by decide +kernel) fun h =>
  let h0 := pos h (eq6209 r) rfl
  let h1 := pos h (eq6208 r) rfl
  let h2 := pos h (eq994 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21242 (r : Model) : Yes (asgn r) (seeds 21242) :=
  moveClause r 21242 (sparseMask 0x1b72e51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6210 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed21243 (r : Model) : Yes (asgn r) (seeds 21243) :=
  moveClause r 21243 (sparseMask 0x19d2e51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6210 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.2 h1

theorem seed21244 (r : Model) : Yes (asgn r) (seeds 21244) :=
  moveClause r 21244 (sparseMask 0x19e01b82e52) (by decide +kernel) fun h =>
  let h0 := pos h (eq6210 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21245 (r : Model) : Yes (asgn r) (seeds 21245) :=
  moveClause r 21245 (sparseMask 0x2e512e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6211 r) rfl
  let h1 := neg h (eq6210 r) rfl
  h0.1 h1

theorem seed21246 (r : Model) : Yes (asgn r) (seeds 21246) :=
  moveClause r 21246 (sparseMask 0x9812e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6211 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.1 h1

theorem seed21247 (r : Model) : Yes (asgn r) (seeds 21247) :=
  moveClause r 21247 (sparseMask 0x97d2e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed21248 (r : Model) : Yes (asgn r) (seeds 21248) :=
  moveClause r 21248 (sparseMask 0x97e09822e522e54) (by decide +kernel) fun h =>
  let h0 := pos h (eq6211 r) rfl
  let h1 := pos h (eq6210 r) rfl
  let h2 := pos h (eq1218 r) rfl
  let h3 := pos h (eq1216 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21250 (r : Model) : Yes (asgn r) (seeds 21250) :=
  moveClause r 21250 (sparseMask 0x4e00622e56) (by decide +kernel) fun h =>
  let h0 := pos h (eq6212 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21251 (r : Model) : Yes (asgn r) (seeds 21251) :=
  moveClause r 21251 (sparseMask 0x2e552e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6213 r) rfl
  let h1 := neg h (eq6212 r) rfl
  h0.1 h1

theorem seed21252 (r : Model) : Yes (asgn r) (seeds 21252) :=
  moveClause r 21252 (sparseMask 0x652e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6213 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.1 h1

theorem seed21253 (r : Model) : Yes (asgn r) (seeds 21253) :=
  moveClause r 21253 (sparseMask 0x512e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6213 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed21254 (r : Model) : Yes (asgn r) (seeds 21254) :=
  moveClause r 21254 (sparseMask 0x272e59) (by decide +kernel) fun h =>
  let h0 := neg h (eq6214 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed21255 (r : Model) : Yes (asgn r) (seeds 21255) :=
  moveClause r 21255 (sparseMask 0x1c00282e5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6214 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21256 (r : Model) : Yes (asgn r) (seeds 21256) :=
  moveClause r 21256 (sparseMask 0x2e592e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6215 r) rfl
  let h1 := neg h (eq6214 r) rfl
  h0.1 h1

theorem seed21257 (r : Model) : Yes (asgn r) (seeds 21257) :=
  moveClause r 21257 (sparseMask 0x1fd2e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6215 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.1 h1

theorem seed21258 (r : Model) : Yes (asgn r) (seeds 21258) :=
  moveClause r 21258 (sparseMask 0x1f12e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6215 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed21259 (r : Model) : Yes (asgn r) (seeds 21259) :=
  moveClause r 21259 (sparseMask 0x1f201fe2e5a2e5c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6215 r) rfl
  let h1 := pos h (eq6214 r) rfl
  let h2 := pos h (eq256 r) rfl
  let h3 := pos h (eq250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21260 (r : Model) : Yes (asgn r) (seeds 21260) :=
  moveClause r 21260 (sparseMask 0x852e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6216 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed21261 (r : Model) : Yes (asgn r) (seeds 21261) :=
  moveClause r 21261 (sparseMask 0x7e00862e5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6216 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21262 (r : Model) : Yes (asgn r) (seeds 21262) :=
  moveClause r 21262 (sparseMask 0x2e5d2e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6217 r) rfl
  let h1 := neg h (eq6216 r) rfl
  h0.1 h1

theorem seed21263 (r : Model) : Yes (asgn r) (seeds 21263) :=
  moveClause r 21263 (sparseMask 0x3112e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6217 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.1 h1

theorem seed21264 (r : Model) : Yes (asgn r) (seeds 21264) :=
  moveClause r 21264 (sparseMask 0x3052e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6217 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed21265 (r : Model) : Yes (asgn r) (seeds 21265) :=
  moveClause r 21265 (sparseMask 0xbf2e61) (by decide +kernel) fun h =>
  let h0 := neg h (eq6218 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed21266 (r : Model) : Yes (asgn r) (seeds 21266) :=
  moveClause r 21266 (sparseMask 0xb72e61) (by decide +kernel) fun h =>
  let h0 := neg h (eq6218 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed21267 (r : Model) : Yes (asgn r) (seeds 21267) :=
  moveClause r 21267 (sparseMask 0xb800c02e62) (by decide +kernel) fun h =>
  let h0 := pos h (eq6218 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21268 (r : Model) : Yes (asgn r) (seeds 21268) :=
  moveClause r 21268 (sparseMask 0x2e612e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6219 r) rfl
  let h1 := neg h (eq6218 r) rfl
  h0.1 h1

theorem seed21269 (r : Model) : Yes (asgn r) (seeds 21269) :=
  moveClause r 21269 (sparseMask 0x41f2e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6219 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.1 h1

theorem seed21270 (r : Model) : Yes (asgn r) (seeds 21270) :=
  moveClause r 21270 (sparseMask 0x4132e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6219 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed21271 (r : Model) : Yes (asgn r) (seeds 21271) :=
  moveClause r 21271 (sparseMask 0x41404202e622e64) (by decide +kernel) fun h =>
  let h0 := pos h (eq6219 r) rfl
  let h1 := pos h (eq6218 r) rfl
  let h2 := pos h (eq529 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21272 (r : Model) : Yes (asgn r) (seeds 21272) :=
  moveClause r 21272 (sparseMask 0xf12e65) (by decide +kernel) fun h =>
  let h0 := neg h (eq6220 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed21273 (r : Model) : Yes (asgn r) (seeds 21273) :=
  moveClause r 21273 (sparseMask 0xf200fa2e66) (by decide +kernel) fun h =>
  let h0 := pos h (eq6220 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21274 (r : Model) : Yes (asgn r) (seeds 21274) :=
  moveClause r 21274 (sparseMask 0x2e652e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6221 r) rfl
  let h1 := neg h (eq6220 r) rfl
  h0.1 h1

theorem seed21275 (r : Model) : Yes (asgn r) (seeds 21275) :=
  moveClause r 21275 (sparseMask 0x5272e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6221 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.1 h1

theorem seed21276 (r : Model) : Yes (asgn r) (seeds 21276) :=
  moveClause r 21276 (sparseMask 0x51b2e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6221 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed21277 (r : Model) : Yes (asgn r) (seeds 21277) :=
  moveClause r 21277 (sparseMask 0x51c05282e662e68) (by decide +kernel) fun h =>
  let h0 := pos h (eq6221 r) rfl
  let h1 := pos h (eq6220 r) rfl
  let h2 := pos h (eq661 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21278 (r : Model) : Yes (asgn r) (seeds 21278) :=
  moveClause r 21278 (sparseMask 0x124012c2e6a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6222 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21279 (r : Model) : Yes (asgn r) (seeds 21279) :=
  moveClause r 21279 (sparseMask 0x2e692e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6223 r) rfl
  let h1 := neg h (eq6222 r) rfl
  h0.1 h1

theorem seed21280 (r : Model) : Yes (asgn r) (seeds 21280) :=
  moveClause r 21280 (sparseMask 0x6212e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6223 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.1 h1

theorem seed21281 (r : Model) : Yes (asgn r) (seeds 21281) :=
  moveClause r 21281 (sparseMask 0x6152e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6223 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed21282 (r : Model) : Yes (asgn r) (seeds 21282) :=
  moveClause r 21282 (sparseMask 0x15001582e6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6224 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21283 (r : Model) : Yes (asgn r) (seeds 21283) :=
  moveClause r 21283 (sparseMask 0x2e6d2e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6225 r) rfl
  let h1 := neg h (eq6224 r) rfl
  h0.1 h1

theorem seed21284 (r : Model) : Yes (asgn r) (seeds 21284) :=
  moveClause r 21284 (sparseMask 0x6ff2e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6225 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.1 h1

theorem seed21285 (r : Model) : Yes (asgn r) (seeds 21285) :=
  moveClause r 21285 (sparseMask 0x6f32e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6225 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed21286 (r : Model) : Yes (asgn r) (seeds 21286) :=
  moveClause r 21286 (sparseMask 0x1752e71) (by decide +kernel) fun h =>
  let h0 := neg h (eq6226 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.2 h1

theorem seed21287 (r : Model) : Yes (asgn r) (seeds 21287) :=
  moveClause r 21287 (sparseMask 0x176017e2e72) (by decide +kernel) fun h =>
  let h0 := pos h (eq6226 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21288 (r : Model) : Yes (asgn r) (seeds 21288) :=
  moveClause r 21288 (sparseMask 0x2e712e73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6227 r) rfl
  let h1 := neg h (eq6226 r) rfl
  h0.1 h1

theorem seed21289 (r : Model) : Yes (asgn r) (seeds 21289) :=
  moveClause r 21289 (sparseMask 0x7c72e73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6227 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.1 h1

theorem seed21290 (r : Model) : Yes (asgn r) (seeds 21290) :=
  moveClause r 21290 (sparseMask 0x7bb2e73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6227 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed21291 (r : Model) : Yes (asgn r) (seeds 21291) :=
  moveClause r 21291 (sparseMask 0x7bc07c82e722e74) (by decide +kernel) fun h =>
  let h0 := pos h (eq6227 r) rfl
  let h1 := pos h (eq6226 r) rfl
  let h2 := pos h (eq997 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21292 (r : Model) : Yes (asgn r) (seeds 21292) :=
  moveClause r 21292 (sparseMask 0x19a01b82e76) (by decide +kernel) fun h =>
  let h0 := pos h (eq6228 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21293 (r : Model) : Yes (asgn r) (seeds 21293) :=
  moveClause r 21293 (sparseMask 0x2e752e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6229 r) rfl
  let h1 := neg h (eq6228 r) rfl
  h0.1 h1

theorem seed21294 (r : Model) : Yes (asgn r) (seeds 21294) :=
  moveClause r 21294 (sparseMask 0x90f2e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6229 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.1 h1

theorem seed21295 (r : Model) : Yes (asgn r) (seeds 21295) :=
  moveClause r 21295 (sparseMask 0x9092e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6229 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed21297 (r : Model) : Yes (asgn r) (seeds 21297) :=
  moveClause r 21297 (sparseMask 0x612e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq6230 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed21298 (r : Model) : Yes (asgn r) (seeds 21298) :=
  moveClause r 21298 (sparseMask 0x572e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq6230 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.2 h1

theorem seed21299 (r : Model) : Yes (asgn r) (seeds 21299) :=
  moveClause r 21299 (sparseMask 0x5800622e7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6230 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21300 (r : Model) : Yes (asgn r) (seeds 21300) :=
  moveClause r 21300 (sparseMask 0x2e792e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6231 r) rfl
  let h1 := neg h (eq6230 r) rfl
  h0.1 h1

theorem seed21301 (r : Model) : Yes (asgn r) (seeds 21301) :=
  moveClause r 21301 (sparseMask 0x652e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6231 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.1 h1

theorem seed21302 (r : Model) : Yes (asgn r) (seeds 21302) :=
  moveClause r 21302 (sparseMask 0x5b2e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6231 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.2 h1

theorem seed21303 (r : Model) : Yes (asgn r) (seeds 21303) :=
  moveClause r 21303 (sparseMask 0x5c00662e7a2e7c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6231 r) rfl
  let h1 := pos h (eq6230 r) rfl
  let h2 := pos h (eq52 r) rfl
  let h3 := pos h (eq47 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21304 (r : Model) : Yes (asgn r) (seeds 21304) :=
  moveClause r 21304 (sparseMask 0x272e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6232 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed21305 (r : Model) : Yes (asgn r) (seeds 21305) :=
  moveClause r 21305 (sparseMask 0x212e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6232 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed21306 (r : Model) : Yes (asgn r) (seeds 21306) :=
  moveClause r 21306 (sparseMask 0x2200282e7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6232 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21307 (r : Model) : Yes (asgn r) (seeds 21307) :=
  moveClause r 21307 (sparseMask 0x2e7d2e7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6233 r) rfl
  let h1 := neg h (eq6232 r) rfl
  h0.1 h1

theorem seed21308 (r : Model) : Yes (asgn r) (seeds 21308) :=
  moveClause r 21308 (sparseMask 0x1fd2e7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6233 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.1 h1

theorem seed21309 (r : Model) : Yes (asgn r) (seeds 21309) :=
  moveClause r 21309 (sparseMask 0x1f72e7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6233 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.2 h1

theorem seed21310 (r : Model) : Yes (asgn r) (seeds 21310) :=
  moveClause r 21310 (sparseMask 0x1f801fe2e7e2e80) (by decide +kernel) fun h =>
  let h0 := pos h (eq6233 r) rfl
  let h1 := pos h (eq6232 r) rfl
  let h2 := pos h (eq256 r) rfl
  let h3 := pos h (eq253 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21311 (r : Model) : Yes (asgn r) (seeds 21311) :=
  moveClause r 21311 (sparseMask 0x852e81) (by decide +kernel) fun h =>
  let h0 := neg h (eq6234 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed21312 (r : Model) : Yes (asgn r) (seeds 21312) :=
  moveClause r 21312 (sparseMask 0x812e81) (by decide +kernel) fun h =>
  let h0 := neg h (eq6234 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed21313 (r : Model) : Yes (asgn r) (seeds 21313) :=
  moveClause r 21313 (sparseMask 0x8200862e82) (by decide +kernel) fun h =>
  let h0 := pos h (eq6234 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21314 (r : Model) : Yes (asgn r) (seeds 21314) :=
  moveClause r 21314 (sparseMask 0x2e812e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6235 r) rfl
  let h1 := neg h (eq6234 r) rfl
  h0.1 h1

theorem seed21315 (r : Model) : Yes (asgn r) (seeds 21315) :=
  moveClause r 21315 (sparseMask 0x3112e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6235 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.1 h1

theorem seed21316 (r : Model) : Yes (asgn r) (seeds 21316) :=
  moveClause r 21316 (sparseMask 0x30b2e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6235 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.2 h1

theorem seed21317 (r : Model) : Yes (asgn r) (seeds 21317) :=
  moveClause r 21317 (sparseMask 0x30c03122e822e84) (by decide +kernel) fun h =>
  let h0 := pos h (eq6235 r) rfl
  let h1 := pos h (eq6234 r) rfl
  let h2 := pos h (eq394 r) rfl
  let h3 := pos h (eq391 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21318 (r : Model) : Yes (asgn r) (seeds 21318) :=
  moveClause r 21318 (sparseMask 0xbf2e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq6236 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed21319 (r : Model) : Yes (asgn r) (seeds 21319) :=
  moveClause r 21319 (sparseMask 0xbb2e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq6236 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed21320 (r : Model) : Yes (asgn r) (seeds 21320) :=
  moveClause r 21320 (sparseMask 0xbc00c02e86) (by decide +kernel) fun h =>
  let h0 := pos h (eq6236 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21321 (r : Model) : Yes (asgn r) (seeds 21321) :=
  moveClause r 21321 (sparseMask 0x2e852e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6237 r) rfl
  let h1 := neg h (eq6236 r) rfl
  h0.1 h1

theorem seed21322 (r : Model) : Yes (asgn r) (seeds 21322) :=
  moveClause r 21322 (sparseMask 0x41f2e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6237 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.1 h1

theorem seed21323 (r : Model) : Yes (asgn r) (seeds 21323) :=
  moveClause r 21323 (sparseMask 0x4192e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6237 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.2 h1

theorem seed21324 (r : Model) : Yes (asgn r) (seeds 21324) :=
  moveClause r 21324 (sparseMask 0x41a04202e862e88) (by decide +kernel) fun h =>
  let h0 := pos h (eq6237 r) rfl
  let h1 := pos h (eq6236 r) rfl
  let h2 := pos h (eq529 r) rfl
  let h3 := pos h (eq526 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21325 (r : Model) : Yes (asgn r) (seeds 21325) :=
  moveClause r 21325 (sparseMask 0xf92e89) (by decide +kernel) fun h =>
  let h0 := neg h (eq6238 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed21326 (r : Model) : Yes (asgn r) (seeds 21326) :=
  moveClause r 21326 (sparseMask 0xf52e89) (by decide +kernel) fun h =>
  let h0 := neg h (eq6238 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed21327 (r : Model) : Yes (asgn r) (seeds 21327) :=
  moveClause r 21327 (sparseMask 0xf600fa2e8a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6238 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21328 (r : Model) : Yes (asgn r) (seeds 21328) :=
  moveClause r 21328 (sparseMask 0x2e892e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6239 r) rfl
  let h1 := neg h (eq6238 r) rfl
  h0.1 h1

theorem seed21329 (r : Model) : Yes (asgn r) (seeds 21329) :=
  moveClause r 21329 (sparseMask 0x5272e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6239 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.1 h1

theorem seed21330 (r : Model) : Yes (asgn r) (seeds 21330) :=
  moveClause r 21330 (sparseMask 0x5212e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6239 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.2 h1

theorem seed21331 (r : Model) : Yes (asgn r) (seeds 21331) :=
  moveClause r 21331 (sparseMask 0x52205282e8a2e8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6239 r) rfl
  let h1 := pos h (eq6238 r) rfl
  let h2 := pos h (eq661 r) rfl
  let h3 := pos h (eq658 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21332 (r : Model) : Yes (asgn r) (seeds 21332) :=
  moveClause r 21332 (sparseMask 0x12b2e8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6240 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed21333 (r : Model) : Yes (asgn r) (seeds 21333) :=
  moveClause r 21333 (sparseMask 0x1272e8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6240 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.2 h1

theorem seed21334 (r : Model) : Yes (asgn r) (seeds 21334) :=
  moveClause r 21334 (sparseMask 0x128012c2e8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6240 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21335 (r : Model) : Yes (asgn r) (seeds 21335) :=
  moveClause r 21335 (sparseMask 0x2e8d2e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6241 r) rfl
  let h1 := neg h (eq6240 r) rfl
  h0.1 h1

theorem seed21336 (r : Model) : Yes (asgn r) (seeds 21336) :=
  moveClause r 21336 (sparseMask 0x6212e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6241 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.1 h1

theorem seed21337 (r : Model) : Yes (asgn r) (seeds 21337) :=
  moveClause r 21337 (sparseMask 0x61b2e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6241 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed21338 (r : Model) : Yes (asgn r) (seeds 21338) :=
  moveClause r 21338 (sparseMask 0x61c06222e8e2e90) (by decide +kernel) fun h =>
  let h0 := pos h (eq6241 r) rfl
  let h1 := pos h (eq6240 r) rfl
  let h2 := pos h (eq786 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21339 (r : Model) : Yes (asgn r) (seeds 21339) :=
  moveClause r 21339 (sparseMask 0x1572e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq6242 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed21340 (r : Model) : Yes (asgn r) (seeds 21340) :=
  moveClause r 21340 (sparseMask 0x1532e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq6242 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.2 h1

theorem seed21341 (r : Model) : Yes (asgn r) (seeds 21341) :=
  moveClause r 21341 (sparseMask 0x15401582e92) (by decide +kernel) fun h =>
  let h0 := pos h (eq6242 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21342 (r : Model) : Yes (asgn r) (seeds 21342) :=
  moveClause r 21342 (sparseMask 0x2e912e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6243 r) rfl
  let h1 := neg h (eq6242 r) rfl
  h0.1 h1

theorem seed21343 (r : Model) : Yes (asgn r) (seeds 21343) :=
  moveClause r 21343 (sparseMask 0x6ff2e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6243 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.1 h1

theorem seed21344 (r : Model) : Yes (asgn r) (seeds 21344) :=
  moveClause r 21344 (sparseMask 0x6f92e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6243 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed21345 (r : Model) : Yes (asgn r) (seeds 21345) :=
  moveClause r 21345 (sparseMask 0x6fa07002e922e94) (by decide +kernel) fun h =>
  let h0 := pos h (eq6243 r) rfl
  let h1 := pos h (eq6242 r) rfl
  let h2 := pos h (eq897 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21346 (r : Model) : Yes (asgn r) (seeds 21346) :=
  moveClause r 21346 (sparseMask 0x17d2e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6244 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed21347 (r : Model) : Yes (asgn r) (seeds 21347) :=
  moveClause r 21347 (sparseMask 0x1792e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6244 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.2 h1

theorem seed21348 (r : Model) : Yes (asgn r) (seeds 21348) :=
  moveClause r 21348 (sparseMask 0x17a017e2e96) (by decide +kernel) fun h =>
  let h0 := pos h (eq6244 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21349 (r : Model) : Yes (asgn r) (seeds 21349) :=
  moveClause r 21349 (sparseMask 0x2e952e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6245 r) rfl
  let h1 := neg h (eq6244 r) rfl
  h0.1 h1

theorem seed21350 (r : Model) : Yes (asgn r) (seeds 21350) :=
  moveClause r 21350 (sparseMask 0x7c72e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6245 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.1 h1

theorem seed21351 (r : Model) : Yes (asgn r) (seeds 21351) :=
  moveClause r 21351 (sparseMask 0x7c12e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6245 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed21352 (r : Model) : Yes (asgn r) (seeds 21352) :=
  moveClause r 21352 (sparseMask 0x7c207c82e962e98) (by decide +kernel) fun h =>
  let h0 := pos h (eq6245 r) rfl
  let h1 := pos h (eq6244 r) rfl
  let h2 := pos h (eq997 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21353 (r : Model) : Yes (asgn r) (seeds 21353) :=
  moveClause r 21353 (sparseMask 0x19d2e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq6246 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed21354 (r : Model) : Yes (asgn r) (seeds 21354) :=
  moveClause r 21354 (sparseMask 0x1992e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq6246 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.2 h1

theorem seed21355 (r : Model) : Yes (asgn r) (seeds 21355) :=
  moveClause r 21355 (sparseMask 0x19a019e2e9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6246 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21356 (r : Model) : Yes (asgn r) (seeds 21356) :=
  moveClause r 21356 (sparseMask 0x2e992e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6247 r) rfl
  let h1 := neg h (eq6246 r) rfl
  h0.1 h1

theorem seed21357 (r : Model) : Yes (asgn r) (seeds 21357) :=
  moveClause r 21357 (sparseMask 0x8792e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6247 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.1 h1

theorem seed21358 (r : Model) : Yes (asgn r) (seeds 21358) :=
  moveClause r 21358 (sparseMask 0x8732e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6247 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed21359 (r : Model) : Yes (asgn r) (seeds 21359) :=
  moveClause r 21359 (sparseMask 0x874087a2e9a2e9c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6247 r) rfl
  let h1 := pos h (eq6246 r) rfl
  let h2 := pos h (eq1086 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21362 (r : Model) : Yes (asgn r) (seeds 21362) :=
  moveClause r 21362 (sparseMask 0x2052e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6248 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed21363 (r : Model) : Yes (asgn r) (seeds 21363) :=
  moveClause r 21363 (sparseMask 0x6e2e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6248 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 h0.2

theorem seed21364 (r : Model) : Yes (asgn r) (seeds 21364) :=
  moveClause r 21364 (sparseMask 0x6d02062e9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6248 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := neg h (eq56 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21366 (r : Model) : Yes (asgn r) (seeds 21366) :=
  moveClause r 21366 (sparseMask 0x2272e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6249 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed21367 (r : Model) : Yes (asgn r) (seeds 21367) :=
  moveClause r 21367 (sparseMask 0xa82e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6249 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed21368 (r : Model) : Yes (asgn r) (seeds 21368) :=
  moveClause r 21368 (sparseMask 0xa702282ea0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6249 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := neg h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21369 (r : Model) : Yes (asgn r) (seeds 21369) :=
  moveClause r 21369 (sparseMask 0x2e9f2ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6250 r) rfl
  let h1 := neg h (eq6249 r) rfl
  h0.1 h1

theorem seed21370 (r : Model) : Yes (asgn r) (seeds 21370) :=
  moveClause r 21370 (sparseMask 0x2e9d2ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6250 r) rfl
  let h1 := neg h (eq6248 r) rfl
  h0.2 h1

theorem seed21371 (r : Model) : Yes (asgn r) (seeds 21371) :=
  moveClause r 21371 (sparseMask 0x2e9e2ea02ea2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6250 r) rfl
  let h1 := pos h (eq6249 r) rfl
  let h2 := pos h (eq6248 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21373 (r : Model) : Yes (asgn r) (seeds 21373) :=
  moveClause r 21373 (sparseMask 0x2492ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6251 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed21374 (r : Model) : Yes (asgn r) (seeds 21374) :=
  moveClause r 21374 (sparseMask 0xe22ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6251 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 h0.2

theorem seed21375 (r : Model) : Yes (asgn r) (seeds 21375) :=
  moveClause r 21375 (sparseMask 0xe1024a2ea4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6251 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := neg h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21376 (r : Model) : Yes (asgn r) (seeds 21376) :=
  moveClause r 21376 (sparseMask 0x2ea32ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6252 r) rfl
  let h1 := neg h (eq6251 r) rfl
  h0.1 h1

theorem seed21377 (r : Model) : Yes (asgn r) (seeds 21377) :=
  moveClause r 21377 (sparseMask 0x2ea22ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6252 r) rfl
  let h1 := pos h (eq6250 r) rfl
  h1 h0.2

theorem seed21378 (r : Model) : Yes (asgn r) (seeds 21378) :=
  moveClause r 21378 (sparseMask 0x2ea12ea42ea6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6252 r) rfl
  let h1 := pos h (eq6251 r) rfl
  let h2 := neg h (eq6250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21380 (r : Model) : Yes (asgn r) (seeds 21380) :=
  moveClause r 21380 (sparseMask 0x72ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6253 r) rfl
  let h1 := neg h (eq5 r) rfl
  h0.1 h1

theorem seed21381 (r : Model) : Yes (asgn r) (seeds 21381) :=
  moveClause r 21381 (sparseMask 0x2e2ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6253 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2

theorem seed21382 (r : Model) : Yes (asgn r) (seeds 21382) :=
  moveClause r 21382 (sparseMask 0x8002d2ea8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6253 r) rfl
  let h1 := pos h (eq5 r) rfl
  let h2 := neg h (eq24 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21383 (r : Model) : Yes (asgn r) (seeds 21383) :=
  moveClause r 21383 (sparseMask 0x2ea72ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6254 r) rfl
  let h1 := neg h (eq6253 r) rfl
  h0.1 h1

theorem seed21384 (r : Model) : Yes (asgn r) (seeds 21384) :=
  moveClause r 21384 (sparseMask 0x2ea62ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6254 r) rfl
  let h1 := pos h (eq6252 r) rfl
  h1 h0.2

theorem seed21385 (r : Model) : Yes (asgn r) (seeds 21385) :=
  moveClause r 21385 (sparseMask 0x2ea52ea82eaa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6254 r) rfl
  let h1 := pos h (eq6253 r) rfl
  let h2 := neg h (eq6252 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21387 (r : Model) : Yes (asgn r) (seeds 21387) :=
  moveClause r 21387 (sparseMask 0xd2eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6255 r) rfl
  let h1 := neg h (eq8 r) rfl
  h0.1 h1

theorem seed21388 (r : Model) : Yes (asgn r) (seeds 21388) :=
  moveClause r 21388 (sparseMask 0x382eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6255 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2

theorem seed21389 (r : Model) : Yes (asgn r) (seeds 21389) :=
  moveClause r 21389 (sparseMask 0xe00372eac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6255 r) rfl
  let h1 := pos h (eq8 r) rfl
  let h2 := neg h (eq29 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21390 (r : Model) : Yes (asgn r) (seeds 21390) :=
  moveClause r 21390 (sparseMask 0x2eab2ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq6256 r) rfl
  let h1 := neg h (eq6255 r) rfl
  h0.1 h1

theorem seed21391 (r : Model) : Yes (asgn r) (seeds 21391) :=
  moveClause r 21391 (sparseMask 0x2eaa2ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq6256 r) rfl
  let h1 := pos h (eq6254 r) rfl
  h1 h0.2

theorem seed21392 (r : Model) : Yes (asgn r) (seeds 21392) :=
  moveClause r 21392 (sparseMask 0x2ea92eac2eae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6256 r) rfl
  let h1 := pos h (eq6255 r) rfl
  let h2 := neg h (eq6254 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21394 (r : Model) : Yes (asgn r) (seeds 21394) :=
  moveClause r 21394 (sparseMask 0x132eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6257 r) rfl
  let h1 := neg h (eq11 r) rfl
  h0.1 h1

theorem seed21395 (r : Model) : Yes (asgn r) (seeds 21395) :=
  moveClause r 21395 (sparseMask 0x422eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6257 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2

theorem seed21396 (r : Model) : Yes (asgn r) (seeds 21396) :=
  moveClause r 21396 (sparseMask 0x1400412eb0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6257 r) rfl
  let h1 := pos h (eq11 r) rfl
  let h2 := neg h (eq34 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21397 (r : Model) : Yes (asgn r) (seeds 21397) :=
  moveClause r 21397 (sparseMask 0x2eaf2eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6258 r) rfl
  let h1 := neg h (eq6257 r) rfl
  h0.1 h1

theorem seed21398 (r : Model) : Yes (asgn r) (seeds 21398) :=
  moveClause r 21398 (sparseMask 0x2eae2eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6258 r) rfl
  let h1 := pos h (eq6256 r) rfl
  h1 h0.2

theorem seed21399 (r : Model) : Yes (asgn r) (seeds 21399) :=
  moveClause r 21399 (sparseMask 0x2ead2eb02eb2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6258 r) rfl
  let h1 := pos h (eq6257 r) rfl
  let h2 := neg h (eq6256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21401 (r : Model) : Yes (asgn r) (seeds 21401) :=
  moveClause r 21401 (sparseMask 0x192eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6259 r) rfl
  let h1 := neg h (eq14 r) rfl
  h0.1 h1

theorem seed21402 (r : Model) : Yes (asgn r) (seeds 21402) :=
  moveClause r 21402 (sparseMask 0x4c2eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6259 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2

theorem seed21403 (r : Model) : Yes (asgn r) (seeds 21403) :=
  moveClause r 21403 (sparseMask 0x1a004b2eb4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6259 r) rfl
  let h1 := pos h (eq14 r) rfl
  let h2 := neg h (eq39 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21404 (r : Model) : Yes (asgn r) (seeds 21404) :=
  moveClause r 21404 (sparseMask 0x2eb32eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6260 r) rfl
  let h1 := neg h (eq6259 r) rfl
  h0.1 h1

theorem seed21405 (r : Model) : Yes (asgn r) (seeds 21405) :=
  moveClause r 21405 (sparseMask 0x2eb22eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6260 r) rfl
  let h1 := pos h (eq6258 r) rfl
  h1 h0.2

theorem seed21406 (r : Model) : Yes (asgn r) (seeds 21406) :=
  moveClause r 21406 (sparseMask 0x2eb12eb42eb6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6260 r) rfl
  let h1 := pos h (eq6259 r) rfl
  let h2 := neg h (eq6258 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21408 (r : Model) : Yes (asgn r) (seeds 21408) :=
  moveClause r 21408 (sparseMask 0x1f2eb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6261 r) rfl
  let h1 := neg h (eq17 r) rfl
  h0.1 h1

theorem seed21409 (r : Model) : Yes (asgn r) (seeds 21409) :=
  moveClause r 21409 (sparseMask 0x562eb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6261 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2

theorem seed21410 (r : Model) : Yes (asgn r) (seeds 21410) :=
  moveClause r 21410 (sparseMask 0x2000552eb8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6261 r) rfl
  let h1 := pos h (eq17 r) rfl
  let h2 := neg h (eq44 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21411 (r : Model) : Yes (asgn r) (seeds 21411) :=
  moveClause r 21411 (sparseMask 0x2eb72eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6262 r) rfl
  let h1 := neg h (eq6261 r) rfl
  h0.1 h1

theorem seed21412 (r : Model) : Yes (asgn r) (seeds 21412) :=
  moveClause r 21412 (sparseMask 0x2eb62eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6262 r) rfl
  let h1 := pos h (eq6260 r) rfl
  h1 h0.2

theorem seed21413 (r : Model) : Yes (asgn r) (seeds 21413) :=
  moveClause r 21413 (sparseMask 0x2eb52eb82eba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6262 r) rfl
  let h1 := pos h (eq6261 r) rfl
  let h2 := neg h (eq6260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21415 (r : Model) : Yes (asgn r) (seeds 21415) :=
  moveClause r 21415 (sparseMask 0x252ebb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6263 r) rfl
  let h1 := neg h (eq20 r) rfl
  h0.1 h1

theorem seed21416 (r : Model) : Yes (asgn r) (seeds 21416) :=
  moveClause r 21416 (sparseMask 0x602ebb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6263 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2

theorem seed21417 (r : Model) : Yes (asgn r) (seeds 21417) :=
  moveClause r 21417 (sparseMask 0x26005f2ebc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6263 r) rfl
  let h1 := pos h (eq20 r) rfl
  let h2 := neg h (eq49 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21418 (r : Model) : Yes (asgn r) (seeds 21418) :=
  moveClause r 21418 (sparseMask 0x2ebb2ebd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6264 r) rfl
  let h1 := neg h (eq6263 r) rfl
  h0.1 h1

theorem seed21419 (r : Model) : Yes (asgn r) (seeds 21419) :=
  moveClause r 21419 (sparseMask 0x2eba2ebd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6264 r) rfl
  let h1 := pos h (eq6262 r) rfl
  h1 h0.2

end ElevenFiveSAT
