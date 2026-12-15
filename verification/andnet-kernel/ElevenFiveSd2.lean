import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed360 (r : Model) : Yes (asgn r) (seeds 360) :=
  moveClause r 360 (sparseMask 0x19f01a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq210 r) rfl
  let h1 := neg h (eq209 r) rfl
  h0.1 h1

theorem seed361 (r : Model) : Yes (asgn r) (seeds 361) :=
  moveClause r 361 (sparseMask 0x19b01a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq210 r) rfl
  let h1 := neg h (eq207 r) rfl
  h0.2.1 h1

theorem seed362 (r : Model) : Yes (asgn r) (seeds 362) :=
  moveClause r 362 (sparseMask 0x19401960198019c01a001a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq210 r) rfl
  let h1 := pos h (eq209 r) rfl
  let h2 := pos h (eq207 r) rfl
  let h3 := pos h (eq205 r) rfl
  let h4 := pos h (eq204 r) rfl
  let h5 := pos h (eq203 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed363 (r : Model) : Yes (asgn r) (seeds 363) :=
  moveClause r 363 (sparseMask 0x4f01a2) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := pos h (eq210 r) rfl
  h1 ⟨(fun x : q209 r => r.q.forward 0 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q207 r => r.q.forward 0 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q205 r => r.q.forward 0 8 7 h0 x.1 x.2),(fun x : q204 r => r.q.forward 0 8 6 h0 x.1 x.2),(fun x : q203 r => r.q.forward 0 8 5 h0 x.1 x.2)⟩

theorem seed364 (r : Model) : Yes (asgn r) (seeds 364) :=
  moveClause r 364 (sparseMask 0x5c01a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq212 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed365 (r : Model) : Yes (asgn r) (seeds 365) :=
  moveClause r 365 (sparseMask 0x1a401a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq212 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed366 (r : Model) : Yes (asgn r) (seeds 366) :=
  moveClause r 366 (sparseMask 0x5b01a301a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq212 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed367 (r : Model) : Yes (asgn r) (seeds 367) :=
  moveClause r 367 (sparseMask 0x6601a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq214 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed368 (r : Model) : Yes (asgn r) (seeds 368) :=
  moveClause r 368 (sparseMask 0x1a801a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq214 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed369 (r : Model) : Yes (asgn r) (seeds 369) :=
  moveClause r 369 (sparseMask 0x6501a701aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq214 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed370 (r : Model) : Yes (asgn r) (seeds 370) :=
  moveClause r 370 (sparseMask 0x1a901ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq215 r) rfl
  let h1 := neg h (eq214 r) rfl
  h0.1 h1

theorem seed371 (r : Model) : Yes (asgn r) (seeds 371) :=
  moveClause r 371 (sparseMask 0x1a501ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq215 r) rfl
  let h1 := neg h (eq212 r) rfl
  h0.2 h1

theorem seed372 (r : Model) : Yes (asgn r) (seeds 372) :=
  moveClause r 372 (sparseMask 0x1a601aa01ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq215 r) rfl
  let h1 := pos h (eq214 r) rfl
  let h2 := pos h (eq212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed373 (r : Model) : Yes (asgn r) (seeds 373) :=
  moveClause r 373 (sparseMask 0x4f01ac) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := pos h (eq215 r) rfl
  h1 ⟨(fun x : q214 r => r.q.back 0 8 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q212 r => r.q.back 0 8 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩)⟩

theorem seed374 (r : Model) : Yes (asgn r) (seeds 374) :=
  moveClause r 374 0x18000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 ((r.q.sub 0 9 h0))

theorem seed375 (r : Model) : Yes (asgn r) (seeds 375) :=
  moveClause r 375 (sparseMask 0x5901ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq216 r) rfl
  r.q.asymm 0 9 h0 h1

theorem seed376 (r : Model) : Yes (asgn r) (seeds 376) :=
  moveClause r 376 (sparseMask 0x801af) (by decide +kernel) fun h =>
  let h0 := neg h (eq217 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed377 (r : Model) : Yes (asgn r) (seeds 377) :=
  moveClause r 377 (sparseMask 0xe01b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq218 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed378 (r : Model) : Yes (asgn r) (seeds 378) :=
  moveClause r 378 (sparseMask 0x1401b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq219 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed379 (r : Model) : Yes (asgn r) (seeds 379) :=
  moveClause r 379 (sparseMask 0x1a01b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq220 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed380 (r : Model) : Yes (asgn r) (seeds 380) :=
  moveClause r 380 (sparseMask 0x2601b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq222 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed381 (r : Model) : Yes (asgn r) (seeds 381) :=
  moveClause r 381 (sparseMask 0x1b801b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq222 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed382 (r : Model) : Yes (asgn r) (seeds 382) :=
  moveClause r 382 (sparseMask 0x2501b701ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq222 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed383 (r : Model) : Yes (asgn r) (seeds 383) :=
  moveClause r 383 (sparseMask 0x1b901bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq223 r) rfl
  let h1 := neg h (eq222 r) rfl
  h0.1 h1

theorem seed384 (r : Model) : Yes (asgn r) (seeds 384) :=
  moveClause r 384 (sparseMask 0x1b001b201b401b601ba01bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq223 r) rfl
  let h1 := pos h (eq222 r) rfl
  let h2 := pos h (eq220 r) rfl
  let h3 := pos h (eq219 r) rfl
  let h4 := pos h (eq218 r) rfl
  let h5 := pos h (eq217 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed385 (r : Model) : Yes (asgn r) (seeds 385) :=
  moveClause r 385 (sparseMask 0x5901bc) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := pos h (eq223 r) rfl
  h1 ⟨(fun x : q222 r => r.q.forward 0 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q220 r => r.q.forward 0 9 8 h0 x.1 x.2),(fun x : q219 r => r.q.forward 0 9 7 h0 x.1 x.2),(fun x : q218 r => r.q.forward 0 9 6 h0 x.1 x.2),(fun x : q217 r => r.q.forward 0 9 5 h0 x.1 x.2)⟩

theorem seed386 (r : Model) : Yes (asgn r) (seeds 386) :=
  moveClause r 386 (sparseMask 0x6601bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq225 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed387 (r : Model) : Yes (asgn r) (seeds 387) :=
  moveClause r 387 (sparseMask 0x1be01bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq225 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed388 (r : Model) : Yes (asgn r) (seeds 388) :=
  moveClause r 388 (sparseMask 0x6501bd01c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq225 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed389 (r : Model) : Yes (asgn r) (seeds 389) :=
  moveClause r 389 (sparseMask 0x5901bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq225 r) rfl
  (fun x : q225 r => r.q.back 0 9 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩) h1

theorem seed390 (r : Model) : Yes (asgn r) (seeds 390) :=
  moveClause r 390 0x6000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 ((r.q.sub 0 10 h0))

theorem seed391 (r : Model) : Yes (asgn r) (seeds 391) :=
  moveClause r 391 (sparseMask 0x6301c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq226 r) rfl
  r.q.asymm 0 10 h0 h1

theorem seed392 (r : Model) : Yes (asgn r) (seeds 392) :=
  moveClause r 392 (sparseMask 0x801c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq227 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed393 (r : Model) : Yes (asgn r) (seeds 393) :=
  moveClause r 393 (sparseMask 0xe01c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq228 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed394 (r : Model) : Yes (asgn r) (seeds 394) :=
  moveClause r 394 (sparseMask 0x1401c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq229 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed395 (r : Model) : Yes (asgn r) (seeds 395) :=
  moveClause r 395 (sparseMask 0x1a01c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq230 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed396 (r : Model) : Yes (asgn r) (seeds 396) :=
  moveClause r 396 (sparseMask 0x2001cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq231 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed397 (r : Model) : Yes (asgn r) (seeds 397) :=
  moveClause r 397 (sparseMask 0x1b801cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq231 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed398 (r : Model) : Yes (asgn r) (seeds 398) :=
  moveClause r 398 (sparseMask 0x1c401c601c801ca01cc01ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq232 r) rfl
  let h1 := pos h (eq231 r) rfl
  let h2 := pos h (eq230 r) rfl
  let h3 := pos h (eq229 r) rfl
  let h4 := pos h (eq228 r) rfl
  let h5 := pos h (eq227 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed399 (r : Model) : Yes (asgn r) (seeds 399) :=
  moveClause r 399 0x18 (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := pos h (eq3 r) rfl
  h1 (swap r 1 0 (r.q.sub 1 0 h0))

theorem seed400 (r : Model) : Yes (asgn r) (seeds 400) :=
  moveClause r 400 0x11 (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq2 r) rfl
  r.q.asymm 1 0 h0 h1

theorem seed401 (r : Model) : Yes (asgn r) (seeds 401) :=
  moveClause r 401 (sparseMask 0x2e01cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq233 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed402 (r : Model) : Yes (asgn r) (seeds 402) :=
  moveClause r 402 (sparseMask 0x3001cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq233 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed403 (r : Model) : Yes (asgn r) (seeds 403) :=
  moveClause r 403 (sparseMask 0x2d002f01d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq233 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed404 (r : Model) : Yes (asgn r) (seeds 404) :=
  moveClause r 404 (sparseMask 0x3801d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq234 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed405 (r : Model) : Yes (asgn r) (seeds 405) :=
  moveClause r 405 (sparseMask 0x3a01d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq234 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed406 (r : Model) : Yes (asgn r) (seeds 406) :=
  moveClause r 406 (sparseMask 0x37003901d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq234 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed407 (r : Model) : Yes (asgn r) (seeds 407) :=
  moveClause r 407 (sparseMask 0x4201d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq235 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed408 (r : Model) : Yes (asgn r) (seeds 408) :=
  moveClause r 408 (sparseMask 0x4401d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq235 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed409 (r : Model) : Yes (asgn r) (seeds 409) :=
  moveClause r 409 (sparseMask 0x41004301d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq235 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed410 (r : Model) : Yes (asgn r) (seeds 410) :=
  moveClause r 410 (sparseMask 0x4c01d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq236 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed411 (r : Model) : Yes (asgn r) (seeds 411) :=
  moveClause r 411 (sparseMask 0x4e01d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq236 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed412 (r : Model) : Yes (asgn r) (seeds 412) :=
  moveClause r 412 (sparseMask 0x4b004d01d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq236 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed413 (r : Model) : Yes (asgn r) (seeds 413) :=
  moveClause r 413 (sparseMask 0x5601d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq237 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed414 (r : Model) : Yes (asgn r) (seeds 414) :=
  moveClause r 414 (sparseMask 0x5801d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq237 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed415 (r : Model) : Yes (asgn r) (seeds 415) :=
  moveClause r 415 (sparseMask 0x55005701d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq237 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed416 (r : Model) : Yes (asgn r) (seeds 416) :=
  moveClause r 416 (sparseMask 0x6001d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq238 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed417 (r : Model) : Yes (asgn r) (seeds 417) :=
  moveClause r 417 (sparseMask 0x6201d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq238 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2

theorem seed418 (r : Model) : Yes (asgn r) (seeds 418) :=
  moveClause r 418 (sparseMask 0x5f006101da) (by decide +kernel) fun h =>
  let h0 := pos h (eq238 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed419 (r : Model) : Yes (asgn r) (seeds 419) :=
  moveClause r 419 (sparseMask 0x1d901db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq238 r) rfl
  h0.1 h1

theorem seed420 (r : Model) : Yes (asgn r) (seeds 420) :=
  moveClause r 420 (sparseMask 0x1d701db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq237 r) rfl
  h0.2.1 h1

theorem seed421 (r : Model) : Yes (asgn r) (seeds 421) :=
  moveClause r 421 (sparseMask 0x1d501db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq236 r) rfl
  h0.2.2.1 h1

theorem seed422 (r : Model) : Yes (asgn r) (seeds 422) :=
  moveClause r 422 (sparseMask 0x1d301db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq235 r) rfl
  h0.2.2.2.1 h1

theorem seed423 (r : Model) : Yes (asgn r) (seeds 423) :=
  moveClause r 423 (sparseMask 0x1d101db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq234 r) rfl
  h0.2.2.2.2.1 h1

theorem seed424 (r : Model) : Yes (asgn r) (seeds 424) :=
  moveClause r 424 (sparseMask 0x1cf01db) (by decide +kernel) fun h =>
  let h0 := neg h (eq239 r) rfl
  let h1 := neg h (eq233 r) rfl
  h0.2.2.2.2.2 h1

theorem seed425 (r : Model) : Yes (asgn r) (seeds 425) :=
  moveClause r 425 (sparseMask 0x1d001d201d401d601d801da01dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq239 r) rfl
  let h1 := pos h (eq238 r) rfl
  let h2 := pos h (eq237 r) rfl
  let h3 := pos h (eq236 r) rfl
  let h4 := pos h (eq235 r) rfl
  let h5 := pos h (eq234 r) rfl
  let h6 := pos h (eq233 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed426 (r : Model) : Yes (asgn r) (seeds 426) :=
  moveClause r 426 (sparseMask 0x501dc) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := pos h (eq239 r) rfl
  h1 ⟨(fun x : q238 r => r.q.forward 1 0 10 h0 x.1 (swap r 0 10 x.2)),(fun x : q237 r => r.q.forward 1 0 9 h0 x.1 (swap r 0 9 x.2)),(fun x : q236 r => r.q.forward 1 0 8 h0 x.1 (swap r 0 8 x.2)),(fun x : q235 r => r.q.forward 1 0 7 h0 x.1 (swap r 0 7 x.2)),(fun x : q234 r => r.q.forward 1 0 6 h0 x.1 (swap r 0 6 x.2)),(fun x : q233 r => r.q.forward 1 0 5 h0 x.1 (swap r 0 5 x.2))⟩

theorem seed427 (r : Model) : Yes (asgn r) (seeds 427) :=
  moveClause r 427 (sparseMask 0x1dd01df) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq240 r) rfl
  h0.1 h1

theorem seed428 (r : Model) : Yes (asgn r) (seeds 428) :=
  moveClause r 428 (sparseMask 0xa01df) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed429 (r : Model) : Yes (asgn r) (seeds 429) :=
  moveClause r 429 (sparseMask 0x901de01e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq241 r) rfl
  let h1 := pos h (eq240 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed430 (r : Model) : Yes (asgn r) (seeds 430) :=
  moveClause r 430 (sparseMask 0x801e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq242 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed431 (r : Model) : Yes (asgn r) (seeds 431) :=
  moveClause r 431 (sparseMask 0x1e001e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq242 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.2

theorem seed432 (r : Model) : Yes (asgn r) (seeds 432) :=
  moveClause r 432 (sparseMask 0x701df01e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq242 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq241 r) rfl
  h0 ⟨h1,h2⟩

theorem seed433 (r : Model) : Yes (asgn r) (seeds 433) :=
  moveClause r 433 (sparseMask 0x1e301e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq243 r) rfl
  h0.1 h1

theorem seed434 (r : Model) : Yes (asgn r) (seeds 434) :=
  moveClause r 434 (sparseMask 0x1001e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed435 (r : Model) : Yes (asgn r) (seeds 435) :=
  moveClause r 435 (sparseMask 0xf01e401e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq244 r) rfl
  let h1 := pos h (eq243 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed436 (r : Model) : Yes (asgn r) (seeds 436) :=
  moveClause r 436 (sparseMask 0xe01e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq245 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed437 (r : Model) : Yes (asgn r) (seeds 437) :=
  moveClause r 437 (sparseMask 0x1e601e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq245 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.2

theorem seed438 (r : Model) : Yes (asgn r) (seeds 438) :=
  moveClause r 438 (sparseMask 0xd01e501e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq245 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq244 r) rfl
  h0 ⟨h1,h2⟩

theorem seed439 (r : Model) : Yes (asgn r) (seeds 439) :=
  moveClause r 439 (sparseMask 0x1e901eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq246 r) rfl
  h0.1 h1

theorem seed440 (r : Model) : Yes (asgn r) (seeds 440) :=
  moveClause r 440 (sparseMask 0x1601eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed441 (r : Model) : Yes (asgn r) (seeds 441) :=
  moveClause r 441 (sparseMask 0x1501ea01ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq247 r) rfl
  let h1 := pos h (eq246 r) rfl
  let h2 := neg h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed442 (r : Model) : Yes (asgn r) (seeds 442) :=
  moveClause r 442 (sparseMask 0x1401ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq248 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed443 (r : Model) : Yes (asgn r) (seeds 443) :=
  moveClause r 443 (sparseMask 0x1ec01ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq248 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed444 (r : Model) : Yes (asgn r) (seeds 444) :=
  moveClause r 444 (sparseMask 0x1301eb01ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq248 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed445 (r : Model) : Yes (asgn r) (seeds 445) :=
  moveClause r 445 (sparseMask 0x1ef01f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq249 r) rfl
  h0.1 h1

theorem seed446 (r : Model) : Yes (asgn r) (seeds 446) :=
  moveClause r 446 (sparseMask 0x1c01f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed447 (r : Model) : Yes (asgn r) (seeds 447) :=
  moveClause r 447 (sparseMask 0x1b01f001f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq250 r) rfl
  let h1 := pos h (eq249 r) rfl
  let h2 := neg h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed448 (r : Model) : Yes (asgn r) (seeds 448) :=
  moveClause r 448 (sparseMask 0x1a01f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq251 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed449 (r : Model) : Yes (asgn r) (seeds 449) :=
  moveClause r 449 (sparseMask 0x1f201f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq251 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed450 (r : Model) : Yes (asgn r) (seeds 450) :=
  moveClause r 450 (sparseMask 0x1901f101f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq251 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed451 (r : Model) : Yes (asgn r) (seeds 451) :=
  moveClause r 451 (sparseMask 0x1f501f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq252 r) rfl
  h0.1 h1

theorem seed452 (r : Model) : Yes (asgn r) (seeds 452) :=
  moveClause r 452 (sparseMask 0x2201f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed453 (r : Model) : Yes (asgn r) (seeds 453) :=
  moveClause r 453 (sparseMask 0x2101f601f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq253 r) rfl
  let h1 := pos h (eq252 r) rfl
  let h2 := neg h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed454 (r : Model) : Yes (asgn r) (seeds 454) :=
  moveClause r 454 (sparseMask 0x2001f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq254 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed455 (r : Model) : Yes (asgn r) (seeds 455) :=
  moveClause r 455 (sparseMask 0x1f801f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq254 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed456 (r : Model) : Yes (asgn r) (seeds 456) :=
  moveClause r 456 (sparseMask 0x1f01f701fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq254 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed457 (r : Model) : Yes (asgn r) (seeds 457) :=
  moveClause r 457 (sparseMask 0x1fb01fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq255 r) rfl
  h0.1 h1

theorem seed458 (r : Model) : Yes (asgn r) (seeds 458) :=
  moveClause r 458 (sparseMask 0x2801fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2

theorem seed459 (r : Model) : Yes (asgn r) (seeds 459) :=
  moveClause r 459 (sparseMask 0x2701fc01fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq256 r) rfl
  let h1 := pos h (eq255 r) rfl
  let h2 := neg h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed460 (r : Model) : Yes (asgn r) (seeds 460) :=
  moveClause r 460 (sparseMask 0x2601ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq257 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed461 (r : Model) : Yes (asgn r) (seeds 461) :=
  moveClause r 461 (sparseMask 0x1fe01ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq257 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed462 (r : Model) : Yes (asgn r) (seeds 462) :=
  moveClause r 462 (sparseMask 0x2501fd0200) (by decide +kernel) fun h =>
  let h0 := pos h (eq257 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed463 (r : Model) : Yes (asgn r) (seeds 463) :=
  moveClause r 463 (sparseMask 0x1ff0201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq257 r) rfl
  h0.1 h1

theorem seed464 (r : Model) : Yes (asgn r) (seeds 464) :=
  moveClause r 464 (sparseMask 0x1f90201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq254 r) rfl
  h0.2.1 h1

theorem seed465 (r : Model) : Yes (asgn r) (seeds 465) :=
  moveClause r 465 (sparseMask 0x1f30201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq251 r) rfl
  h0.2.2.1 h1

theorem seed466 (r : Model) : Yes (asgn r) (seeds 466) :=
  moveClause r 466 (sparseMask 0x1ed0201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq248 r) rfl
  h0.2.2.2.1 h1

theorem seed467 (r : Model) : Yes (asgn r) (seeds 467) :=
  moveClause r 467 (sparseMask 0x1e70201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq245 r) rfl
  h0.2.2.2.2.1 h1

theorem seed468 (r : Model) : Yes (asgn r) (seeds 468) :=
  moveClause r 468 (sparseMask 0x1e10201) (by decide +kernel) fun h =>
  let h0 := neg h (eq258 r) rfl
  let h1 := neg h (eq242 r) rfl
  h0.2.2.2.2.2 h1

theorem seed469 (r : Model) : Yes (asgn r) (seeds 469) :=
  moveClause r 469 (sparseMask 0x1e201e801ee01f401fa02000202) (by decide +kernel) fun h =>
  let h0 := pos h (eq258 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq248 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed470 (r : Model) : Yes (asgn r) (seeds 470) :=
  moveClause r 470 (sparseMask 0x50202) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := pos h (eq258 r) rfl
  h1 ⟨(fun x : q257 r => r.q.back 1 0 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q254 r => r.q.back 1 0 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q251 r => r.q.back 1 0 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q248 r => r.q.back 1 0 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q245 r => r.q.back 1 0 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q242 r => r.q.back 1 0 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩)⟩

theorem seed471 (r : Model) : Yes (asgn r) (seeds 471) :=
  moveClause r 471 (sparseMask 0x2030206) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 ((r.q.sub 1 2 h0))

theorem seed472 (r : Model) : Yes (asgn r) (seeds 472) :=
  moveClause r 472 (sparseMask 0x2030207) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq261 r) rfl
  r.q.asymm 1 2 h0 h1

theorem seed473 (r : Model) : Yes (asgn r) (seeds 473) :=
  moveClause r 473 (sparseMask 0x2e0209) (by decide +kernel) fun h =>
  let h0 := neg h (eq262 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed474 (r : Model) : Yes (asgn r) (seeds 474) :=
  moveClause r 474 (sparseMask 0x720209) (by decide +kernel) fun h =>
  let h0 := neg h (eq262 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed475 (r : Model) : Yes (asgn r) (seeds 475) :=
  moveClause r 475 (sparseMask 0x2d0071020a) (by decide +kernel) fun h =>
  let h0 := pos h (eq262 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed476 (r : Model) : Yes (asgn r) (seeds 476) :=
  moveClause r 476 (sparseMask 0x38020b) (by decide +kernel) fun h =>
  let h0 := neg h (eq263 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed477 (r : Model) : Yes (asgn r) (seeds 477) :=
  moveClause r 477 (sparseMask 0x76020b) (by decide +kernel) fun h =>
  let h0 := neg h (eq263 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed478 (r : Model) : Yes (asgn r) (seeds 478) :=
  moveClause r 478 (sparseMask 0x370075020c) (by decide +kernel) fun h =>
  let h0 := pos h (eq263 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed479 (r : Model) : Yes (asgn r) (seeds 479) :=
  moveClause r 479 (sparseMask 0x42020d) (by decide +kernel) fun h =>
  let h0 := neg h (eq264 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed480 (r : Model) : Yes (asgn r) (seeds 480) :=
  moveClause r 480 (sparseMask 0x7a020d) (by decide +kernel) fun h =>
  let h0 := neg h (eq264 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed481 (r : Model) : Yes (asgn r) (seeds 481) :=
  moveClause r 481 (sparseMask 0x410079020e) (by decide +kernel) fun h =>
  let h0 := pos h (eq264 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed482 (r : Model) : Yes (asgn r) (seeds 482) :=
  moveClause r 482 (sparseMask 0x4c020f) (by decide +kernel) fun h =>
  let h0 := neg h (eq265 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed483 (r : Model) : Yes (asgn r) (seeds 483) :=
  moveClause r 483 (sparseMask 0x7e020f) (by decide +kernel) fun h =>
  let h0 := neg h (eq265 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed484 (r : Model) : Yes (asgn r) (seeds 484) :=
  moveClause r 484 (sparseMask 0x4b007d0210) (by decide +kernel) fun h =>
  let h0 := pos h (eq265 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed485 (r : Model) : Yes (asgn r) (seeds 485) :=
  moveClause r 485 (sparseMask 0x560211) (by decide +kernel) fun h =>
  let h0 := neg h (eq266 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed486 (r : Model) : Yes (asgn r) (seeds 486) :=
  moveClause r 486 (sparseMask 0x820211) (by decide +kernel) fun h =>
  let h0 := neg h (eq266 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed487 (r : Model) : Yes (asgn r) (seeds 487) :=
  moveClause r 487 (sparseMask 0x5500810212) (by decide +kernel) fun h =>
  let h0 := pos h (eq266 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed488 (r : Model) : Yes (asgn r) (seeds 488) :=
  moveClause r 488 (sparseMask 0x600213) (by decide +kernel) fun h =>
  let h0 := neg h (eq267 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed489 (r : Model) : Yes (asgn r) (seeds 489) :=
  moveClause r 489 (sparseMask 0x860213) (by decide +kernel) fun h =>
  let h0 := neg h (eq267 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed490 (r : Model) : Yes (asgn r) (seeds 490) :=
  moveClause r 490 (sparseMask 0x5f00850214) (by decide +kernel) fun h =>
  let h0 := pos h (eq267 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed491 (r : Model) : Yes (asgn r) (seeds 491) :=
  moveClause r 491 (sparseMask 0x2130215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq267 r) rfl
  h0.1 h1

theorem seed492 (r : Model) : Yes (asgn r) (seeds 492) :=
  moveClause r 492 (sparseMask 0x2110215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq266 r) rfl
  h0.2.1 h1

theorem seed493 (r : Model) : Yes (asgn r) (seeds 493) :=
  moveClause r 493 (sparseMask 0x20f0215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq265 r) rfl
  h0.2.2.1 h1

theorem seed494 (r : Model) : Yes (asgn r) (seeds 494) :=
  moveClause r 494 (sparseMask 0x20d0215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq264 r) rfl
  h0.2.2.2.1 h1

theorem seed495 (r : Model) : Yes (asgn r) (seeds 495) :=
  moveClause r 495 (sparseMask 0x20b0215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq263 r) rfl
  h0.2.2.2.2.1 h1

theorem seed496 (r : Model) : Yes (asgn r) (seeds 496) :=
  moveClause r 496 (sparseMask 0x2090215) (by decide +kernel) fun h =>
  let h0 := neg h (eq268 r) rfl
  let h1 := neg h (eq262 r) rfl
  h0.2.2.2.2.2 h1

theorem seed497 (r : Model) : Yes (asgn r) (seeds 497) :=
  moveClause r 497 (sparseMask 0x20a020c020e0210021202140216) (by decide +kernel) fun h =>
  let h0 := pos h (eq268 r) rfl
  let h1 := pos h (eq267 r) rfl
  let h2 := pos h (eq266 r) rfl
  let h3 := pos h (eq265 r) rfl
  let h4 := pos h (eq264 r) rfl
  let h5 := pos h (eq263 r) rfl
  let h6 := pos h (eq262 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed498 (r : Model) : Yes (asgn r) (seeds 498) :=
  moveClause r 498 (sparseMask 0x2030216) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := pos h (eq268 r) rfl
  h1 ⟨(fun x : q267 r => r.q.forward 1 2 10 h0 x.1 (swap r 2 10 x.2)),(fun x : q266 r => r.q.forward 1 2 9 h0 x.1 (swap r 2 9 x.2)),(fun x : q265 r => r.q.forward 1 2 8 h0 x.1 (swap r 2 8 x.2)),(fun x : q264 r => r.q.forward 1 2 7 h0 x.1 (swap r 2 7 x.2)),(fun x : q263 r => r.q.forward 1 2 6 h0 x.1 (swap r 2 6 x.2)),(fun x : q262 r => r.q.forward 1 2 5 h0 x.1 (swap r 2 5 x.2))⟩

theorem seed499 (r : Model) : Yes (asgn r) (seeds 499) :=
  moveClause r 499 (sparseMask 0x8c0217) (by decide +kernel) fun h =>
  let h0 := neg h (eq269 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed500 (r : Model) : Yes (asgn r) (seeds 500) :=
  moveClause r 500 (sparseMask 0x1e00217) (by decide +kernel) fun h =>
  let h0 := neg h (eq269 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.2

theorem seed501 (r : Model) : Yes (asgn r) (seeds 501) :=
  moveClause r 501 (sparseMask 0x8b01df0218) (by decide +kernel) fun h =>
  let h0 := pos h (eq269 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq241 r) rfl
  h0 ⟨h1,h2⟩

theorem seed502 (r : Model) : Yes (asgn r) (seeds 502) :=
  moveClause r 502 (sparseMask 0x900219) (by decide +kernel) fun h =>
  let h0 := neg h (eq270 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed503 (r : Model) : Yes (asgn r) (seeds 503) :=
  moveClause r 503 (sparseMask 0x1e60219) (by decide +kernel) fun h =>
  let h0 := neg h (eq270 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.2

theorem seed504 (r : Model) : Yes (asgn r) (seeds 504) :=
  moveClause r 504 (sparseMask 0x8f01e5021a) (by decide +kernel) fun h =>
  let h0 := pos h (eq270 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq244 r) rfl
  h0 ⟨h1,h2⟩

theorem seed505 (r : Model) : Yes (asgn r) (seeds 505) :=
  moveClause r 505 (sparseMask 0x94021b) (by decide +kernel) fun h =>
  let h0 := neg h (eq271 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed506 (r : Model) : Yes (asgn r) (seeds 506) :=
  moveClause r 506 (sparseMask 0x1ec021b) (by decide +kernel) fun h =>
  let h0 := neg h (eq271 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed507 (r : Model) : Yes (asgn r) (seeds 507) :=
  moveClause r 507 (sparseMask 0x9301eb021c) (by decide +kernel) fun h =>
  let h0 := pos h (eq271 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed508 (r : Model) : Yes (asgn r) (seeds 508) :=
  moveClause r 508 (sparseMask 0x98021d) (by decide +kernel) fun h =>
  let h0 := neg h (eq272 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed509 (r : Model) : Yes (asgn r) (seeds 509) :=
  moveClause r 509 (sparseMask 0x1f2021d) (by decide +kernel) fun h =>
  let h0 := neg h (eq272 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed510 (r : Model) : Yes (asgn r) (seeds 510) :=
  moveClause r 510 (sparseMask 0x9701f1021e) (by decide +kernel) fun h =>
  let h0 := pos h (eq272 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed511 (r : Model) : Yes (asgn r) (seeds 511) :=
  moveClause r 511 (sparseMask 0x9c021f) (by decide +kernel) fun h =>
  let h0 := neg h (eq273 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed512 (r : Model) : Yes (asgn r) (seeds 512) :=
  moveClause r 512 (sparseMask 0x1f8021f) (by decide +kernel) fun h =>
  let h0 := neg h (eq273 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed513 (r : Model) : Yes (asgn r) (seeds 513) :=
  moveClause r 513 (sparseMask 0x9b01f70220) (by decide +kernel) fun h =>
  let h0 := pos h (eq273 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed514 (r : Model) : Yes (asgn r) (seeds 514) :=
  moveClause r 514 (sparseMask 0xa00221) (by decide +kernel) fun h =>
  let h0 := neg h (eq274 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed515 (r : Model) : Yes (asgn r) (seeds 515) :=
  moveClause r 515 (sparseMask 0x1fe0221) (by decide +kernel) fun h =>
  let h0 := neg h (eq274 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed516 (r : Model) : Yes (asgn r) (seeds 516) :=
  moveClause r 516 (sparseMask 0x9f01fd0222) (by decide +kernel) fun h =>
  let h0 := pos h (eq274 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed517 (r : Model) : Yes (asgn r) (seeds 517) :=
  moveClause r 517 (sparseMask 0x2210223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq274 r) rfl
  h0.1 h1

theorem seed518 (r : Model) : Yes (asgn r) (seeds 518) :=
  moveClause r 518 (sparseMask 0x21f0223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq273 r) rfl
  h0.2.1 h1

theorem seed519 (r : Model) : Yes (asgn r) (seeds 519) :=
  moveClause r 519 (sparseMask 0x21d0223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq272 r) rfl
  h0.2.2.1 h1

theorem seed520 (r : Model) : Yes (asgn r) (seeds 520) :=
  moveClause r 520 (sparseMask 0x21b0223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq271 r) rfl
  h0.2.2.2.1 h1

theorem seed521 (r : Model) : Yes (asgn r) (seeds 521) :=
  moveClause r 521 (sparseMask 0x2190223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq270 r) rfl
  h0.2.2.2.2.1 h1

theorem seed522 (r : Model) : Yes (asgn r) (seeds 522) :=
  moveClause r 522 (sparseMask 0x2170223) (by decide +kernel) fun h =>
  let h0 := neg h (eq275 r) rfl
  let h1 := neg h (eq269 r) rfl
  h0.2.2.2.2.2 h1

theorem seed523 (r : Model) : Yes (asgn r) (seeds 523) :=
  moveClause r 523 (sparseMask 0x218021a021c021e022002220224) (by decide +kernel) fun h =>
  let h0 := pos h (eq275 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq271 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed524 (r : Model) : Yes (asgn r) (seeds 524) :=
  moveClause r 524 (sparseMask 0x2030224) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := pos h (eq275 r) rfl
  h1 ⟨(fun x : q274 r => r.q.back 1 2 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q273 r => r.q.back 1 2 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q272 r => r.q.back 1 2 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q271 r => r.q.back 1 2 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q270 r => r.q.back 1 2 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q269 r => r.q.back 1 2 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩)⟩

theorem seed525 (r : Model) : Yes (asgn r) (seeds 525) :=
  moveClause r 525 (sparseMask 0x2250228) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 ((r.q.sub 1 3 h0))

theorem seed526 (r : Model) : Yes (asgn r) (seeds 526) :=
  moveClause r 526 (sparseMask 0x2250229) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq278 r) rfl
  r.q.asymm 1 3 h0 h1

theorem seed527 (r : Model) : Yes (asgn r) (seeds 527) :=
  moveClause r 527 (sparseMask 0x2e022b) (by decide +kernel) fun h =>
  let h0 := neg h (eq279 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed528 (r : Model) : Yes (asgn r) (seeds 528) :=
  moveClause r 528 (sparseMask 0xac022b) (by decide +kernel) fun h =>
  let h0 := neg h (eq279 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed529 (r : Model) : Yes (asgn r) (seeds 529) :=
  moveClause r 529 (sparseMask 0x2d00ab022c) (by decide +kernel) fun h =>
  let h0 := pos h (eq279 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed530 (r : Model) : Yes (asgn r) (seeds 530) :=
  moveClause r 530 (sparseMask 0x38022d) (by decide +kernel) fun h =>
  let h0 := neg h (eq280 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed531 (r : Model) : Yes (asgn r) (seeds 531) :=
  moveClause r 531 (sparseMask 0xb0022d) (by decide +kernel) fun h =>
  let h0 := neg h (eq280 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed532 (r : Model) : Yes (asgn r) (seeds 532) :=
  moveClause r 532 (sparseMask 0x3700af022e) (by decide +kernel) fun h =>
  let h0 := pos h (eq280 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed533 (r : Model) : Yes (asgn r) (seeds 533) :=
  moveClause r 533 (sparseMask 0x42022f) (by decide +kernel) fun h =>
  let h0 := neg h (eq281 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed534 (r : Model) : Yes (asgn r) (seeds 534) :=
  moveClause r 534 (sparseMask 0xb4022f) (by decide +kernel) fun h =>
  let h0 := neg h (eq281 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed535 (r : Model) : Yes (asgn r) (seeds 535) :=
  moveClause r 535 (sparseMask 0x4100b30230) (by decide +kernel) fun h =>
  let h0 := pos h (eq281 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed536 (r : Model) : Yes (asgn r) (seeds 536) :=
  moveClause r 536 (sparseMask 0x4c0231) (by decide +kernel) fun h =>
  let h0 := neg h (eq282 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed537 (r : Model) : Yes (asgn r) (seeds 537) :=
  moveClause r 537 (sparseMask 0xb80231) (by decide +kernel) fun h =>
  let h0 := neg h (eq282 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed538 (r : Model) : Yes (asgn r) (seeds 538) :=
  moveClause r 538 (sparseMask 0x4b00b70232) (by decide +kernel) fun h =>
  let h0 := pos h (eq282 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed539 (r : Model) : Yes (asgn r) (seeds 539) :=
  moveClause r 539 (sparseMask 0x560233) (by decide +kernel) fun h =>
  let h0 := neg h (eq283 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

end ElevenFiveSAT
