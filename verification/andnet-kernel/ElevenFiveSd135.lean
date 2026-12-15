import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24301 (r : Model) : Yes (asgn r) (seeds 24301) :=
  moveClause r 24301 (sparseMask 0x8d008d43706) (by decide +kernel) fun h =>
  let h0 := pos h (eq7342 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24303 (r : Model) : Yes (asgn r) (seeds 24303) :=
  moveClause r 24303 (sparseMask 0x9ba09bc3708) (by decide +kernel) fun h =>
  let h0 := pos h (eq7343 r) rfl
  let h1 := pos h (eq1247 r) rfl
  let h2 := pos h (eq1246 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24306 (r : Model) : Yes (asgn r) (seeds 24306) :=
  moveClause r 24306 (sparseMask 0x828082a370a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7344 r) rfl
  let h1 := pos h (eq1046 r) rfl
  let h2 := pos h (eq1045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24308 (r : Model) : Yes (asgn r) (seeds 24308) :=
  moveClause r 24308 (sparseMask 0x8d008d2370c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7345 r) rfl
  let h1 := pos h (eq1130 r) rfl
  let h2 := pos h (eq1129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24310 (r : Model) : Yes (asgn r) (seeds 24310) :=
  moveClause r 24310 (sparseMask 0x9520954370e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7346 r) rfl
  let h1 := pos h (eq1195 r) rfl
  let h2 := pos h (eq1194 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24427 (r : Model) : Yes (asgn r) (seeds 24427) :=
  moveClause r 24427 (sparseMask 0x3260328032e03303710) (by decide +kernel) fun h =>
  let h0 := pos h (eq7347 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24428 (r : Model) : Yes (asgn r) (seeds 24428) :=
  moveClause r 24428 (sparseMask 0x218021a022002223712) (by decide +kernel) fun h =>
  let h0 := pos h (eq7348 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24429 (r : Model) : Yes (asgn r) (seeds 24429) :=
  moveClause r 24429 (sparseMask 0x4340436043c043e3714) (by decide +kernel) fun h =>
  let h0 := pos h (eq7349 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24430 (r : Model) : Yes (asgn r) (seeds 24430) :=
  moveClause r 24430 (sparseMask 0x23a023c024202443716) (by decide +kernel) fun h =>
  let h0 := pos h (eq7350 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24431 (r : Model) : Yes (asgn r) (seeds 24431) :=
  moveClause r 24431 (sparseMask 0x53c053e054405463718) (by decide +kernel) fun h =>
  let h0 := pos h (eq7351 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24432 (r : Model) : Yes (asgn r) (seeds 24432) :=
  moveClause r 24432 (sparseMask 0x25c025e02640266371a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7352 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24433 (r : Model) : Yes (asgn r) (seeds 24433) :=
  moveClause r 24433 (sparseMask 0x634063a063c371c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7353 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24434 (r : Model) : Yes (asgn r) (seeds 24434) :=
  moveClause r 24434 (sparseMask 0x278027e0280371e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7354 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24436 (r : Model) : Yes (asgn r) (seeds 24436) :=
  moveClause r 24436 (sparseMask 0x710071607183720) (by decide +kernel) fun h =>
  let h0 := pos h (eq7355 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24437 (r : Model) : Yes (asgn r) (seeds 24437) :=
  moveClause r 24437 (sparseMask 0x29602983722) (by decide +kernel) fun h =>
  let h0 := pos h (eq7356 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq332 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24438 (r : Model) : Yes (asgn r) (seeds 24438) :=
  moveClause r 24438 (sparseMask 0x918091a09203724) (by decide +kernel) fun h =>
  let h0 := pos h (eq7357 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1166 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24439 (r : Model) : Yes (asgn r) (seeds 24439) :=
  moveClause r 24439 (sparseMask 0x988098a09903726) (by decide +kernel) fun h =>
  let h0 := pos h (eq7358 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1222 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24441 (r : Model) : Yes (asgn r) (seeds 24441) :=
  moveClause r 24441 (sparseMask 0x3260328032c03303728) (by decide +kernel) fun h =>
  let h0 := pos h (eq7359 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24442 (r : Model) : Yes (asgn r) (seeds 24442) :=
  moveClause r 24442 (sparseMask 0x218021a021e0222372a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7360 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24443 (r : Model) : Yes (asgn r) (seeds 24443) :=
  moveClause r 24443 (sparseMask 0x4340436043a043e372c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7361 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24444 (r : Model) : Yes (asgn r) (seeds 24444) :=
  moveClause r 24444 (sparseMask 0x23a023c02400244372e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7362 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24445 (r : Model) : Yes (asgn r) (seeds 24445) :=
  moveClause r 24445 (sparseMask 0x53c053e054205463730) (by decide +kernel) fun h =>
  let h0 := pos h (eq7363 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24446 (r : Model) : Yes (asgn r) (seeds 24446) :=
  moveClause r 24446 (sparseMask 0x25c025e026202663732) (by decide +kernel) fun h =>
  let h0 := pos h (eq7364 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24447 (r : Model) : Yes (asgn r) (seeds 24447) :=
  moveClause r 24447 (sparseMask 0x6340638063c3734) (by decide +kernel) fun h =>
  let h0 := pos h (eq7365 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24448 (r : Model) : Yes (asgn r) (seeds 24448) :=
  moveClause r 24448 (sparseMask 0x278027c02803736) (by decide +kernel) fun h =>
  let h0 := pos h (eq7366 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24449 (r : Model) : Yes (asgn r) (seeds 24449) :=
  moveClause r 24449 (sparseMask 0x710071407183738) (by decide +kernel) fun h =>
  let h0 := pos h (eq7367 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24450 (r : Model) : Yes (asgn r) (seeds 24450) :=
  moveClause r 24450 (sparseMask 0x2940298373a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7368 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq331 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24451 (r : Model) : Yes (asgn r) (seeds 24451) :=
  moveClause r 24451 (sparseMask 0x8860888088e373c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7369 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1093 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24453 (r : Model) : Yes (asgn r) (seeds 24453) :=
  moveClause r 24453 (sparseMask 0x988098a098e373e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7370 r) rfl
  let h1 := pos h (eq1224 r) rfl
  let h2 := pos h (eq1222 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24454 (r : Model) : Yes (asgn r) (seeds 24454) :=
  moveClause r 24454 (sparseMask 0x3260328032c032e3740) (by decide +kernel) fun h =>
  let h0 := pos h (eq7371 r) rfl
  let h1 := pos h (eq408 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24455 (r : Model) : Yes (asgn r) (seeds 24455) :=
  moveClause r 24455 (sparseMask 0x218021a021e02203742) (by decide +kernel) fun h =>
  let h0 := pos h (eq7372 r) rfl
  let h1 := pos h (eq273 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24456 (r : Model) : Yes (asgn r) (seeds 24456) :=
  moveClause r 24456 (sparseMask 0x4340436043a043c3744) (by decide +kernel) fun h =>
  let h0 := pos h (eq7373 r) rfl
  let h1 := pos h (eq543 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24457 (r : Model) : Yes (asgn r) (seeds 24457) :=
  moveClause r 24457 (sparseMask 0x23a023c024002423746) (by decide +kernel) fun h =>
  let h0 := pos h (eq7374 r) rfl
  let h1 := pos h (eq290 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24459 (r : Model) : Yes (asgn r) (seeds 24459) :=
  moveClause r 24459 (sparseMask 0x53c053e054205443748) (by decide +kernel) fun h =>
  let h0 := pos h (eq7375 r) rfl
  let h1 := pos h (eq675 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24460 (r : Model) : Yes (asgn r) (seeds 24460) :=
  moveClause r 24460 (sparseMask 0x25c025e02620264374a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7376 r) rfl
  let h1 := pos h (eq307 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24461 (r : Model) : Yes (asgn r) (seeds 24461) :=
  moveClause r 24461 (sparseMask 0x6340638063a374c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7377 r) rfl
  let h1 := pos h (eq798 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24462 (r : Model) : Yes (asgn r) (seeds 24462) :=
  moveClause r 24462 (sparseMask 0x278027c027e374e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7378 r) rfl
  let h1 := pos h (eq320 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24463 (r : Model) : Yes (asgn r) (seeds 24463) :=
  moveClause r 24463 (sparseMask 0x710071407163750) (by decide +kernel) fun h =>
  let h0 := pos h (eq7379 r) rfl
  let h1 := pos h (eq908 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24464 (r : Model) : Yes (asgn r) (seeds 24464) :=
  moveClause r 24464 (sparseMask 0x29402963752) (by decide +kernel) fun h =>
  let h0 := pos h (eq7380 r) rfl
  let h1 := pos h (eq332 r) rfl
  let h2 := pos h (eq331 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24465 (r : Model) : Yes (asgn r) (seeds 24465) :=
  moveClause r 24465 (sparseMask 0x8860888088c3754) (by decide +kernel) fun h =>
  let h0 := pos h (eq7381 r) rfl
  let h1 := pos h (eq1095 r) rfl
  let h2 := pos h (eq1093 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24467 (r : Model) : Yes (asgn r) (seeds 24467) :=
  moveClause r 24467 (sparseMask 0x918091a091e3756) (by decide +kernel) fun h =>
  let h0 := pos h (eq7382 r) rfl
  let h1 := pos h (eq1168 r) rfl
  let h2 := pos h (eq1166 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24477 (r : Model) : Yes (asgn r) (seeds 24477) :=
  moveClause r 24477 (sparseMask 0x45004520458045a3758) (by decide +kernel) fun h =>
  let h0 := pos h (eq7383 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24478 (r : Model) : Yes (asgn r) (seeds 24478) :=
  moveClause r 24478 (sparseMask 0x348034a03500352375a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7384 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

end ElevenFiveSAT
