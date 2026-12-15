import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7201 (r : Model) : Yes (asgn r) (seeds 7201) :=
  moveClause r 7201 (sparseMask 0x30f037706d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 10 5 h0 h1 h2

theorem seed7203 (r : Model) : Yes (asgn r) (seeds 7203) :=
  moveClause r 7203 (sparseMask 0x132119d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2279 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7204 (r : Model) : Yes (asgn r) (seeds 7204) :=
  moveClause r 7204 (sparseMask 0x7a119f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2280 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7205 (r : Model) : Yes (asgn r) (seeds 7205) :=
  moveClause r 7205 (sparseMask 0x13a11a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2281 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7206 (r : Model) : Yes (asgn r) (seeds 7206) :=
  moveClause r 7206 (sparseMask 0x13e11a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2282 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7210 (r : Model) : Yes (asgn r) (seeds 7210) :=
  moveClause r 7210 (sparseMask 0x17d11a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2283 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed7211 (r : Model) : Yes (asgn r) (seeds 7211) :=
  moveClause r 7211 (sparseMask 0x7a11a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2283 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7212 (r : Model) : Yes (asgn r) (seeds 7212) :=
  moveClause r 7212 (sparseMask 0x7e11a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2284 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7213 (r : Model) : Yes (asgn r) (seeds 7213) :=
  moveClause r 7213 (sparseMask 0x16211a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2284 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed7214 (r : Model) : Yes (asgn r) (seeds 7214) :=
  moveClause r 7214 (sparseMask 0x8211a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2285 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7217 (r : Model) : Yes (asgn r) (seeds 7217) :=
  moveClause r 7217 (sparseMask 0x30f03a90857) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 10 7 h0 h1 h2

theorem seed7219 (r : Model) : Yes (asgn r) (seeds 7219) :=
  moveClause r 7219 (sparseMask 0x7e11ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2286 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7220 (r : Model) : Yes (asgn r) (seeds 7220) :=
  moveClause r 7220 (sparseMask 0x18411ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2286 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7221 (r : Model) : Yes (asgn r) (seeds 7221) :=
  moveClause r 7221 (sparseMask 0x18811ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2287 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7224 (r : Model) : Yes (asgn r) (seeds 7224) :=
  moveClause r 7224 (sparseMask 0x30f03bf08f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 10 8 h0 h1 h2

theorem seed7226 (r : Model) : Yes (asgn r) (seeds 7226) :=
  moveClause r 7226 (sparseMask 0x1a411af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2288 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7229 (r : Model) : Yes (asgn r) (seeds 7229) :=
  moveClause r 7229 (sparseMask 0x30f03d3096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 10 9 h0 h1 h2

theorem seed7233 (r : Model) : Yes (asgn r) (seeds 7233) :=
  moveClause r 7233 (sparseMask 0x100a90225) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.triangle 3 0 1 h0 h1 h2

theorem seed7235 (r : Model) : Yes (asgn r) (seeds 7235) :=
  moveClause r 7235 (sparseMask 0x2e11b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2289 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7236 (r : Model) : Yes (asgn r) (seeds 7236) :=
  moveClause r 7236 (sparseMask 0xac11b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2289 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7237 (r : Model) : Yes (asgn r) (seeds 7237) :=
  moveClause r 7237 (sparseMask 0x3911b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2290 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed7238 (r : Model) : Yes (asgn r) (seeds 7238) :=
  moveClause r 7238 (sparseMask 0x3811b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2290 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7239 (r : Model) : Yes (asgn r) (seeds 7239) :=
  moveClause r 7239 (sparseMask 0xb011b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2290 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7240 (r : Model) : Yes (asgn r) (seeds 7240) :=
  moveClause r 7240 (sparseMask 0x4311b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2291 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed7241 (r : Model) : Yes (asgn r) (seeds 7241) :=
  moveClause r 7241 (sparseMask 0x4211b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2291 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7242 (r : Model) : Yes (asgn r) (seeds 7242) :=
  moveClause r 7242 (sparseMask 0xb411b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2291 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7243 (r : Model) : Yes (asgn r) (seeds 7243) :=
  moveClause r 7243 (sparseMask 0x4d11b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2292 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7244 (r : Model) : Yes (asgn r) (seeds 7244) :=
  moveClause r 7244 (sparseMask 0x4c11b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2292 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7245 (r : Model) : Yes (asgn r) (seeds 7245) :=
  moveClause r 7245 (sparseMask 0xb811b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2292 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7246 (r : Model) : Yes (asgn r) (seeds 7246) :=
  moveClause r 7246 (sparseMask 0x5711b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2293 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7247 (r : Model) : Yes (asgn r) (seeds 7247) :=
  moveClause r 7247 (sparseMask 0x5611b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2293 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7248 (r : Model) : Yes (asgn r) (seeds 7248) :=
  moveClause r 7248 (sparseMask 0xbc11b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2293 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7249 (r : Model) : Yes (asgn r) (seeds 7249) :=
  moveClause r 7249 (sparseMask 0x6111bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2294 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed7250 (r : Model) : Yes (asgn r) (seeds 7250) :=
  moveClause r 7250 (sparseMask 0x6011bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2294 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7251 (r : Model) : Yes (asgn r) (seeds 7251) :=
  moveClause r 7251 (sparseMask 0xc011bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2294 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7254 (r : Model) : Yes (asgn r) (seeds 7254) :=
  moveClause r 7254 (sparseMask 0x8c11bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2295 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed7255 (r : Model) : Yes (asgn r) (seeds 7255) :=
  moveClause r 7255 (sparseMask 0x3911bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2296 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed7256 (r : Model) : Yes (asgn r) (seeds 7256) :=
  moveClause r 7256 (sparseMask 0x9011bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2296 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7257 (r : Model) : Yes (asgn r) (seeds 7257) :=
  moveClause r 7257 (sparseMask 0xb011bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2296 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7258 (r : Model) : Yes (asgn r) (seeds 7258) :=
  moveClause r 7258 (sparseMask 0x4311c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2297 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed7259 (r : Model) : Yes (asgn r) (seeds 7259) :=
  moveClause r 7259 (sparseMask 0x9411c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2297 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7260 (r : Model) : Yes (asgn r) (seeds 7260) :=
  moveClause r 7260 (sparseMask 0xb411c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2297 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7261 (r : Model) : Yes (asgn r) (seeds 7261) :=
  moveClause r 7261 (sparseMask 0x4d11c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2298 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7262 (r : Model) : Yes (asgn r) (seeds 7262) :=
  moveClause r 7262 (sparseMask 0x9811c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2298 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed7263 (r : Model) : Yes (asgn r) (seeds 7263) :=
  moveClause r 7263 (sparseMask 0xb811c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2298 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7264 (r : Model) : Yes (asgn r) (seeds 7264) :=
  moveClause r 7264 (sparseMask 0x9c11c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2299 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed7265 (r : Model) : Yes (asgn r) (seeds 7265) :=
  moveClause r 7265 (sparseMask 0xbc11c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2299 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7266 (r : Model) : Yes (asgn r) (seeds 7266) :=
  moveClause r 7266 (sparseMask 0x6111c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2300 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed7267 (r : Model) : Yes (asgn r) (seeds 7267) :=
  moveClause r 7267 (sparseMask 0xa011c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2300 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed7268 (r : Model) : Yes (asgn r) (seeds 7268) :=
  moveClause r 7268 (sparseMask 0xc011c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2300 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7270 (r : Model) : Yes (asgn r) (seeds 7270) :=
  moveClause r 7270 (sparseMask 0xa900df0461) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 0 4 h0 h1 h2

theorem seed7272 (r : Model) : Yes (asgn r) (seeds 7272) :=
  moveClause r 7272 (sparseMask 0x2f11c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2301 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed7273 (r : Model) : Yes (asgn r) (seeds 7273) :=
  moveClause r 7273 (sparseMask 0xac11c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2301 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7274 (r : Model) : Yes (asgn r) (seeds 7274) :=
  moveClause r 7274 (sparseMask 0x10011c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2301 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed7275 (r : Model) : Yes (asgn r) (seeds 7275) :=
  moveClause r 7275 (sparseMask 0x3911cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2302 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed7276 (r : Model) : Yes (asgn r) (seeds 7276) :=
  moveClause r 7276 (sparseMask 0xb011cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2302 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7277 (r : Model) : Yes (asgn r) (seeds 7277) :=
  moveClause r 7277 (sparseMask 0x10411cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2302 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7278 (r : Model) : Yes (asgn r) (seeds 7278) :=
  moveClause r 7278 (sparseMask 0x4311cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2303 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed7279 (r : Model) : Yes (asgn r) (seeds 7279) :=
  moveClause r 7279 (sparseMask 0xb411cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2303 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7280 (r : Model) : Yes (asgn r) (seeds 7280) :=
  moveClause r 7280 (sparseMask 0x10811cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2303 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7281 (r : Model) : Yes (asgn r) (seeds 7281) :=
  moveClause r 7281 (sparseMask 0x4d11cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2304 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7282 (r : Model) : Yes (asgn r) (seeds 7282) :=
  moveClause r 7282 (sparseMask 0xb811cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2304 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7283 (r : Model) : Yes (asgn r) (seeds 7283) :=
  moveClause r 7283 (sparseMask 0x10c11cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2304 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7284 (r : Model) : Yes (asgn r) (seeds 7284) :=
  moveClause r 7284 (sparseMask 0x5711d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2305 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7285 (r : Model) : Yes (asgn r) (seeds 7285) :=
  moveClause r 7285 (sparseMask 0xbc11d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2305 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7286 (r : Model) : Yes (asgn r) (seeds 7286) :=
  moveClause r 7286 (sparseMask 0x11011d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2305 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7287 (r : Model) : Yes (asgn r) (seeds 7287) :=
  moveClause r 7287 (sparseMask 0x11411d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2306 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7289 (r : Model) : Yes (asgn r) (seeds 7289) :=
  moveClause r 7289 (sparseMask 0x3100a9047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.triangle 3 0 5 h0 h1 h2

theorem seed7291 (r : Model) : Yes (asgn r) (seeds 7291) :=
  moveClause r 7291 (sparseMask 0x3911d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2307 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed7292 (r : Model) : Yes (asgn r) (seeds 7292) :=
  moveClause r 7292 (sparseMask 0xb011d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2307 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7293 (r : Model) : Yes (asgn r) (seeds 7293) :=
  moveClause r 7293 (sparseMask 0x13211d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2307 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7294 (r : Model) : Yes (asgn r) (seeds 7294) :=
  moveClause r 7294 (sparseMask 0x4311d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2308 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed7295 (r : Model) : Yes (asgn r) (seeds 7295) :=
  moveClause r 7295 (sparseMask 0xb411d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2308 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7296 (r : Model) : Yes (asgn r) (seeds 7296) :=
  moveClause r 7296 (sparseMask 0x13611d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2308 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7297 (r : Model) : Yes (asgn r) (seeds 7297) :=
  moveClause r 7297 (sparseMask 0x4d11d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2309 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7298 (r : Model) : Yes (asgn r) (seeds 7298) :=
  moveClause r 7298 (sparseMask 0xb811d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2309 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7299 (r : Model) : Yes (asgn r) (seeds 7299) :=
  moveClause r 7299 (sparseMask 0x13a11d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2309 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7300 (r : Model) : Yes (asgn r) (seeds 7300) :=
  moveClause r 7300 (sparseMask 0x5711db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2310 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7301 (r : Model) : Yes (asgn r) (seeds 7301) :=
  moveClause r 7301 (sparseMask 0xbc11db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2310 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7302 (r : Model) : Yes (asgn r) (seeds 7302) :=
  moveClause r 7302 (sparseMask 0x13e11db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2310 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7303 (r : Model) : Yes (asgn r) (seeds 7303) :=
  moveClause r 7303 (sparseMask 0x6111dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2311 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed7304 (r : Model) : Yes (asgn r) (seeds 7304) :=
  moveClause r 7304 (sparseMask 0xc011dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2311 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7305 (r : Model) : Yes (asgn r) (seeds 7305) :=
  moveClause r 7305 (sparseMask 0x14211dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2311 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7308 (r : Model) : Yes (asgn r) (seeds 7308) :=
  moveClause r 7308 (sparseMask 0x4311df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2312 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed7309 (r : Model) : Yes (asgn r) (seeds 7309) :=
  moveClause r 7309 (sparseMask 0xb411df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2312 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7310 (r : Model) : Yes (asgn r) (seeds 7310) :=
  moveClause r 7310 (sparseMask 0x15e11df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2312 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed7311 (r : Model) : Yes (asgn r) (seeds 7311) :=
  moveClause r 7311 (sparseMask 0x4d11e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2313 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7312 (r : Model) : Yes (asgn r) (seeds 7312) :=
  moveClause r 7312 (sparseMask 0xb811e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2313 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7313 (r : Model) : Yes (asgn r) (seeds 7313) :=
  moveClause r 7313 (sparseMask 0x16211e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2313 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed7314 (r : Model) : Yes (asgn r) (seeds 7314) :=
  moveClause r 7314 (sparseMask 0x5711e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2314 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7315 (r : Model) : Yes (asgn r) (seeds 7315) :=
  moveClause r 7315 (sparseMask 0xbc11e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2314 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7316 (r : Model) : Yes (asgn r) (seeds 7316) :=
  moveClause r 7316 (sparseMask 0x16611e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2314 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed7317 (r : Model) : Yes (asgn r) (seeds 7317) :=
  moveClause r 7317 (sparseMask 0x6111e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2315 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed7318 (r : Model) : Yes (asgn r) (seeds 7318) :=
  moveClause r 7318 (sparseMask 0xc011e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2315 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7319 (r : Model) : Yes (asgn r) (seeds 7319) :=
  moveClause r 7319 (sparseMask 0x16a11e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2315 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7322 (r : Model) : Yes (asgn r) (seeds 7322) :=
  moveClause r 7322 (sparseMask 0x4d11e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2316 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed7323 (r : Model) : Yes (asgn r) (seeds 7323) :=
  moveClause r 7323 (sparseMask 0xb811e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2316 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7324 (r : Model) : Yes (asgn r) (seeds 7324) :=
  moveClause r 7324 (sparseMask 0x18411e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2316 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7325 (r : Model) : Yes (asgn r) (seeds 7325) :=
  moveClause r 7325 (sparseMask 0x4e00b7018311e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq2316 r) rfl
  let h1 := pos h (eq40 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := neg h (eq195 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed7326 (r : Model) : Yes (asgn r) (seeds 7326) :=
  moveClause r 7326 (sparseMask 0x5711e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2317 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7327 (r : Model) : Yes (asgn r) (seeds 7327) :=
  moveClause r 7327 (sparseMask 0xbc11e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2317 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7328 (r : Model) : Yes (asgn r) (seeds 7328) :=
  moveClause r 7328 (sparseMask 0x18811e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2317 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7329 (r : Model) : Yes (asgn r) (seeds 7329) :=
  moveClause r 7329 (sparseMask 0xc011eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2318 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7330 (r : Model) : Yes (asgn r) (seeds 7330) :=
  moveClause r 7330 (sparseMask 0x18c11eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2318 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed7333 (r : Model) : Yes (asgn r) (seeds 7333) :=
  moveClause r 7333 (sparseMask 0x5711ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2319 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed7334 (r : Model) : Yes (asgn r) (seeds 7334) :=
  moveClause r 7334 (sparseMask 0xbc11ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2319 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7335 (r : Model) : Yes (asgn r) (seeds 7335) :=
  moveClause r 7335 (sparseMask 0x1a411ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2319 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7336 (r : Model) : Yes (asgn r) (seeds 7336) :=
  moveClause r 7336 (sparseMask 0xc011ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2320 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7337 (r : Model) : Yes (asgn r) (seeds 7337) :=
  moveClause r 7337 (sparseMask 0x1a811ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2320 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7339 (r : Model) : Yes (asgn r) (seeds 7339) :=
  moveClause r 7339 (sparseMask 0x5900a904db) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.triangle 3 0 9 h0 h1 h2

theorem seed7341 (r : Model) : Yes (asgn r) (seeds 7341) :=
  moveClause r 7341 (sparseMask 0x6111f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2321 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed7342 (r : Model) : Yes (asgn r) (seeds 7342) :=
  moveClause r 7342 (sparseMask 0xc011f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2321 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7343 (r : Model) : Yes (asgn r) (seeds 7343) :=
  moveClause r 7343 (sparseMask 0x1be11f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2321 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7347 (r : Model) : Yes (asgn r) (seeds 7347) :=
  moveClause r 7347 (sparseMask 0x500a50229) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq4 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.triangle 3 1 0 h0 h1 h2

theorem seed7349 (r : Model) : Yes (asgn r) (seeds 7349) :=
  moveClause r 7349 (sparseMask 0x811f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2322 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7350 (r : Model) : Yes (asgn r) (seeds 7350) :=
  moveClause r 7350 (sparseMask 0xac11f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2322 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7351 (r : Model) : Yes (asgn r) (seeds 7351) :=
  moveClause r 7351 (sparseMask 0xe11f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2323 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7352 (r : Model) : Yes (asgn r) (seeds 7352) :=
  moveClause r 7352 (sparseMask 0xb011f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2323 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7353 (r : Model) : Yes (asgn r) (seeds 7353) :=
  moveClause r 7353 (sparseMask 0x1511f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2324 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed7354 (r : Model) : Yes (asgn r) (seeds 7354) :=
  moveClause r 7354 (sparseMask 0x1411f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2324 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7355 (r : Model) : Yes (asgn r) (seeds 7355) :=
  moveClause r 7355 (sparseMask 0xb411f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2324 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7356 (r : Model) : Yes (asgn r) (seeds 7356) :=
  moveClause r 7356 (sparseMask 0x1b11f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2325 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed7357 (r : Model) : Yes (asgn r) (seeds 7357) :=
  moveClause r 7357 (sparseMask 0x1a11f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2325 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7358 (r : Model) : Yes (asgn r) (seeds 7358) :=
  moveClause r 7358 (sparseMask 0xb811f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2325 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7359 (r : Model) : Yes (asgn r) (seeds 7359) :=
  moveClause r 7359 (sparseMask 0x2111fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2326 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7360 (r : Model) : Yes (asgn r) (seeds 7360) :=
  moveClause r 7360 (sparseMask 0x2011fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2326 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7361 (r : Model) : Yes (asgn r) (seeds 7361) :=
  moveClause r 7361 (sparseMask 0xbc11fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2326 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7362 (r : Model) : Yes (asgn r) (seeds 7362) :=
  moveClause r 7362 (sparseMask 0x2711fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2327 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7363 (r : Model) : Yes (asgn r) (seeds 7363) :=
  moveClause r 7363 (sparseMask 0x2611fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2327 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed7364 (r : Model) : Yes (asgn r) (seeds 7364) :=
  moveClause r 7364 (sparseMask 0xc011fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2327 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7367 (r : Model) : Yes (asgn r) (seeds 7367) :=
  moveClause r 7367 (sparseMask 0x911ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2328 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed7368 (r : Model) : Yes (asgn r) (seeds 7368) :=
  moveClause r 7368 (sparseMask 0x8c11ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2328 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed7369 (r : Model) : Yes (asgn r) (seeds 7369) :=
  moveClause r 7369 (sparseMask 0xac11ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2328 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7370 (r : Model) : Yes (asgn r) (seeds 7370) :=
  moveClause r 7370 (sparseMask 0xf1201) (by decide +kernel) fun h =>
  let h0 := neg h (eq2329 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed7371 (r : Model) : Yes (asgn r) (seeds 7371) :=
  moveClause r 7371 (sparseMask 0x901201) (by decide +kernel) fun h =>
  let h0 := neg h (eq2329 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7372 (r : Model) : Yes (asgn r) (seeds 7372) :=
  moveClause r 7372 (sparseMask 0xb01201) (by decide +kernel) fun h =>
  let h0 := neg h (eq2329 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7373 (r : Model) : Yes (asgn r) (seeds 7373) :=
  moveClause r 7373 (sparseMask 0x151203) (by decide +kernel) fun h =>
  let h0 := neg h (eq2330 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed7374 (r : Model) : Yes (asgn r) (seeds 7374) :=
  moveClause r 7374 (sparseMask 0x941203) (by decide +kernel) fun h =>
  let h0 := neg h (eq2330 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7375 (r : Model) : Yes (asgn r) (seeds 7375) :=
  moveClause r 7375 (sparseMask 0xb41203) (by decide +kernel) fun h =>
  let h0 := neg h (eq2330 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7376 (r : Model) : Yes (asgn r) (seeds 7376) :=
  moveClause r 7376 (sparseMask 0x1b1205) (by decide +kernel) fun h =>
  let h0 := neg h (eq2331 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed7377 (r : Model) : Yes (asgn r) (seeds 7377) :=
  moveClause r 7377 (sparseMask 0x981205) (by decide +kernel) fun h =>
  let h0 := neg h (eq2331 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed7378 (r : Model) : Yes (asgn r) (seeds 7378) :=
  moveClause r 7378 (sparseMask 0xb81205) (by decide +kernel) fun h =>
  let h0 := neg h (eq2331 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7379 (r : Model) : Yes (asgn r) (seeds 7379) :=
  moveClause r 7379 (sparseMask 0x211207) (by decide +kernel) fun h =>
  let h0 := neg h (eq2332 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

end ElevenFiveSAT
