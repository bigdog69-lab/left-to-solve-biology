import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12420 (r : Model) : Yes (asgn r) (seeds 12420) :=
  moveClause r 12420 (sparseMask 0x151e69) (by decide +kernel) fun h =>
  let h0 := neg h (eq4084 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed12421 (r : Model) : Yes (asgn r) (seeds 12421) :=
  moveClause r 12421 (sparseMask 0x1361e69) (by decide +kernel) fun h =>
  let h0 := neg h (eq4084 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12422 (r : Model) : Yes (asgn r) (seeds 12422) :=
  moveClause r 12422 (sparseMask 0x17a1e69) (by decide +kernel) fun h =>
  let h0 := neg h (eq4084 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12423 (r : Model) : Yes (asgn r) (seeds 12423) :=
  moveClause r 12423 (sparseMask 0x13a1e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4085 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed12424 (r : Model) : Yes (asgn r) (seeds 12424) :=
  moveClause r 12424 (sparseMask 0x19a1e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4085 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12425 (r : Model) : Yes (asgn r) (seeds 12425) :=
  moveClause r 12425 (sparseMask 0x1b81e6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4086 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12427 (r : Model) : Yes (asgn r) (seeds 12427) :=
  moveClause r 12427 (sparseMask 0x1000550153) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 ((r.q.mono 9 1 6 h0 (swap r 6 9 h1)))

theorem seed12428 (r : Model) : Yes (asgn r) (seeds 12428) :=
  moveClause r 12428 (sparseMask 0x5502830793) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.route 9 1 6 h0 h1 h2

theorem seed12430 (r : Model) : Yes (asgn r) (seeds 12430) :=
  moveClause r 12430 (sparseMask 0x15e1e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4087 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12431 (r : Model) : Yes (asgn r) (seeds 12431) :=
  moveClause r 12431 (sparseMask 0x17a1e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4087 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12432 (r : Model) : Yes (asgn r) (seeds 12432) :=
  moveClause r 12432 (sparseMask 0x1621e71) (by decide +kernel) fun h =>
  let h0 := neg h (eq4088 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed12433 (r : Model) : Yes (asgn r) (seeds 12433) :=
  moveClause r 12433 (sparseMask 0x19a1e71) (by decide +kernel) fun h =>
  let h0 := neg h (eq4088 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12434 (r : Model) : Yes (asgn r) (seeds 12434) :=
  moveClause r 12434 (sparseMask 0x1b81e73) (by decide +kernel) fun h =>
  let h0 := neg h (eq4089 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12436 (r : Model) : Yes (asgn r) (seeds 12436) :=
  moveClause r 12436 (sparseMask 0x1600550179) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 ((r.q.mono 9 1 7 h0 (swap r 7 9 h1)))

theorem seed12437 (r : Model) : Yes (asgn r) (seeds 12437) :=
  moveClause r 12437 (sparseMask 0x55029b084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.route 9 1 7 h0 h1 h2

theorem seed12439 (r : Model) : Yes (asgn r) (seeds 12439) :=
  moveClause r 12439 (sparseMask 0x1b1e75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4090 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed12440 (r : Model) : Yes (asgn r) (seeds 12440) :=
  moveClause r 12440 (sparseMask 0x1841e75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4090 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed12441 (r : Model) : Yes (asgn r) (seeds 12441) :=
  moveClause r 12441 (sparseMask 0x19a1e75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4090 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12442 (r : Model) : Yes (asgn r) (seeds 12442) :=
  moveClause r 12442 (sparseMask 0x271e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq4091 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed12443 (r : Model) : Yes (asgn r) (seeds 12443) :=
  moveClause r 12443 (sparseMask 0x18c1e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq4091 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed12444 (r : Model) : Yes (asgn r) (seeds 12444) :=
  moveClause r 12444 (sparseMask 0x1b81e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq4091 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12446 (r : Model) : Yes (asgn r) (seeds 12446) :=
  moveClause r 12446 (sparseMask 0x1c00550199) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 ((r.q.mono 9 1 8 h0 (swap r 8 9 h1)))

theorem seed12447 (r : Model) : Yes (asgn r) (seeds 12447) :=
  moveClause r 12447 (sparseMask 0x5502b108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.route 9 1 8 h0 h1 h2

theorem seed12449 (r : Model) : Yes (asgn r) (seeds 12449) :=
  moveClause r 12449 (sparseMask 0x1b81e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq4092 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12451 (r : Model) : Yes (asgn r) (seeds 12451) :=
  moveClause r 12451 (sparseMask 0x28005501b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq21 r) rfl
  h2 ((r.q.mono 9 1 10 h0 h1))

theorem seed12452 (r : Model) : Yes (asgn r) (seeds 12452) :=
  moveClause r 12452 (sparseMask 0x5502d5090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.route 9 1 10 h0 h1 h2

theorem seed12455 (r : Model) : Yes (asgn r) (seeds 12455) :=
  moveClause r 12455 (sparseMask 0x57006e009b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 (swap r 2 0 (r.q.mono 9 2 0 h0 (swap r 0 9 h1)))

theorem seed12456 (r : Model) : Yes (asgn r) (seeds 12456) :=
  moveClause r 12456 (sparseMask 0x6b009b01ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 9 2 0 h0 h1 h2

theorem seed12458 (r : Model) : Yes (asgn r) (seeds 12458) :=
  moveClause r 12458 (sparseMask 0x81e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4093 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12459 (r : Model) : Yes (asgn r) (seeds 12459) :=
  moveClause r 12459 (sparseMask 0xe1e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4094 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12460 (r : Model) : Yes (asgn r) (seeds 12460) :=
  moveClause r 12460 (sparseMask 0x141e7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4095 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12461 (r : Model) : Yes (asgn r) (seeds 12461) :=
  moveClause r 12461 (sparseMask 0x1a1e81) (by decide +kernel) fun h =>
  let h0 := neg h (eq4096 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12462 (r : Model) : Yes (asgn r) (seeds 12462) :=
  moveClause r 12462 (sparseMask 0x851e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq4097 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12463 (r : Model) : Yes (asgn r) (seeds 12463) :=
  moveClause r 12463 (sparseMask 0x1b81e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq4097 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12465 (r : Model) : Yes (asgn r) (seeds 12465) :=
  moveClause r 12465 (sparseMask 0x21009b0206) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 9 2 1 h0 (swap r 1 9 h1)))

theorem seed12466 (r : Model) : Yes (asgn r) (seeds 12466) :=
  moveClause r 12466 (sparseMask 0x9b020302c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 9 2 1 h0 h1 h2

theorem seed12468 (r : Model) : Yes (asgn r) (seeds 12468) :=
  moveClause r 12468 (sparseMask 0x2e1e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq4098 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12469 (r : Model) : Yes (asgn r) (seeds 12469) :=
  moveClause r 12469 (sparseMask 0x1281e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq4098 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12470 (r : Model) : Yes (asgn r) (seeds 12470) :=
  moveClause r 12470 (sparseMask 0x381e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq4099 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12471 (r : Model) : Yes (asgn r) (seeds 12471) :=
  moveClause r 12471 (sparseMask 0x1541e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq4099 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12472 (r : Model) : Yes (asgn r) (seeds 12472) :=
  moveClause r 12472 (sparseMask 0x421e89) (by decide +kernel) fun h =>
  let h0 := neg h (eq4100 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12473 (r : Model) : Yes (asgn r) (seeds 12473) :=
  moveClause r 12473 (sparseMask 0x17a1e89) (by decide +kernel) fun h =>
  let h0 := neg h (eq4100 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12474 (r : Model) : Yes (asgn r) (seeds 12474) :=
  moveClause r 12474 (sparseMask 0x7d1e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4101 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed12475 (r : Model) : Yes (asgn r) (seeds 12475) :=
  moveClause r 12475 (sparseMask 0x4c1e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4101 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed12476 (r : Model) : Yes (asgn r) (seeds 12476) :=
  moveClause r 12476 (sparseMask 0x19a1e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4101 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12477 (r : Model) : Yes (asgn r) (seeds 12477) :=
  moveClause r 12477 (sparseMask 0x1b81e8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4102 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12479 (r : Model) : Yes (asgn r) (seeds 12479) :=
  moveClause r 12479 (sparseMask 0x9b00bb0336) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 9 2 3 h0 (swap r 3 9 h1)))

theorem seed12480 (r : Model) : Yes (asgn r) (seeds 12480) :=
  moveClause r 12480 (sparseMask 0x9b033704db) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 9 2 3 h0 h1 h2

theorem seed12482 (r : Model) : Yes (asgn r) (seeds 12482) :=
  moveClause r 12482 (sparseMask 0x711e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4103 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed12483 (r : Model) : Yes (asgn r) (seeds 12483) :=
  moveClause r 12483 (sparseMask 0xc61e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4103 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12484 (r : Model) : Yes (asgn r) (seeds 12484) :=
  moveClause r 12484 (sparseMask 0x1281e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4103 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12485 (r : Model) : Yes (asgn r) (seeds 12485) :=
  moveClause r 12485 (sparseMask 0x751e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq4104 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed12486 (r : Model) : Yes (asgn r) (seeds 12486) :=
  moveClause r 12486 (sparseMask 0xca1e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq4104 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12487 (r : Model) : Yes (asgn r) (seeds 12487) :=
  moveClause r 12487 (sparseMask 0x1541e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq4104 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12488 (r : Model) : Yes (asgn r) (seeds 12488) :=
  moveClause r 12488 (sparseMask 0x791e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq4105 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed12489 (r : Model) : Yes (asgn r) (seeds 12489) :=
  moveClause r 12489 (sparseMask 0xce1e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq4105 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12490 (r : Model) : Yes (asgn r) (seeds 12490) :=
  moveClause r 12490 (sparseMask 0x17a1e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq4105 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12491 (r : Model) : Yes (asgn r) (seeds 12491) :=
  moveClause r 12491 (sparseMask 0x7d1e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq4106 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed12492 (r : Model) : Yes (asgn r) (seeds 12492) :=
  moveClause r 12492 (sparseMask 0xd21e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq4106 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed12493 (r : Model) : Yes (asgn r) (seeds 12493) :=
  moveClause r 12493 (sparseMask 0x19a1e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq4106 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12494 (r : Model) : Yes (asgn r) (seeds 12494) :=
  moveClause r 12494 (sparseMask 0x851e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq4107 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12495 (r : Model) : Yes (asgn r) (seeds 12495) :=
  moveClause r 12495 (sparseMask 0xda1e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq4107 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12496 (r : Model) : Yes (asgn r) (seeds 12496) :=
  moveClause r 12496 (sparseMask 0x1b81e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq4107 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12498 (r : Model) : Yes (asgn r) (seeds 12498) :=
  moveClause r 12498 (sparseMask 0x9b00f50358) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 9 2 4 h0 (swap r 4 9 h1)))

theorem seed12499 (r : Model) : Yes (asgn r) (seeds 12499) :=
  moveClause r 12499 (sparseMask 0x9b035905dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 9 2 4 h0 h1 h2

theorem seed12501 (r : Model) : Yes (asgn r) (seeds 12501) :=
  moveClause r 12501 (sparseMask 0x711e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq4108 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed12502 (r : Model) : Yes (asgn r) (seeds 12502) :=
  moveClause r 12502 (sparseMask 0x1001e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq4108 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12503 (r : Model) : Yes (asgn r) (seeds 12503) :=
  moveClause r 12503 (sparseMask 0x1281e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq4108 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12504 (r : Model) : Yes (asgn r) (seeds 12504) :=
  moveClause r 12504 (sparseMask 0x1041e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4109 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12505 (r : Model) : Yes (asgn r) (seeds 12505) :=
  moveClause r 12505 (sparseMask 0x1541e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4109 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12506 (r : Model) : Yes (asgn r) (seeds 12506) :=
  moveClause r 12506 (sparseMask 0x791e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4110 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed12507 (r : Model) : Yes (asgn r) (seeds 12507) :=
  moveClause r 12507 (sparseMask 0x1081e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4110 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12508 (r : Model) : Yes (asgn r) (seeds 12508) :=
  moveClause r 12508 (sparseMask 0x17a1e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4110 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12509 (r : Model) : Yes (asgn r) (seeds 12509) :=
  moveClause r 12509 (sparseMask 0x7d1e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4111 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed12510 (r : Model) : Yes (asgn r) (seeds 12510) :=
  moveClause r 12510 (sparseMask 0x10c1e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4111 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed12511 (r : Model) : Yes (asgn r) (seeds 12511) :=
  moveClause r 12511 (sparseMask 0x19a1e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4111 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12512 (r : Model) : Yes (asgn r) (seeds 12512) :=
  moveClause r 12512 (sparseMask 0x851ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4112 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12513 (r : Model) : Yes (asgn r) (seeds 12513) :=
  moveClause r 12513 (sparseMask 0x1141ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4112 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12514 (r : Model) : Yes (asgn r) (seeds 12514) :=
  moveClause r 12514 (sparseMask 0x1b81ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4112 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12516 (r : Model) : Yes (asgn r) (seeds 12516) :=
  moveClause r 12516 (sparseMask 0x72009b0127) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 ((r.q.mono 9 2 5 h0 (swap r 5 9 h1)))

theorem seed12517 (r : Model) : Yes (asgn r) (seeds 12517) :=
  moveClause r 12517 (sparseMask 0x9b037706c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.route 9 2 5 h0 h1 h2

theorem seed12519 (r : Model) : Yes (asgn r) (seeds 12519) :=
  moveClause r 12519 (sparseMask 0x751ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4113 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed12520 (r : Model) : Yes (asgn r) (seeds 12520) :=
  moveClause r 12520 (sparseMask 0x1321ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4113 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed12521 (r : Model) : Yes (asgn r) (seeds 12521) :=
  moveClause r 12521 (sparseMask 0x1541ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4113 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12522 (r : Model) : Yes (asgn r) (seeds 12522) :=
  moveClause r 12522 (sparseMask 0x791ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4114 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed12523 (r : Model) : Yes (asgn r) (seeds 12523) :=
  moveClause r 12523 (sparseMask 0x1361ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4114 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12524 (r : Model) : Yes (asgn r) (seeds 12524) :=
  moveClause r 12524 (sparseMask 0x17a1ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4114 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12525 (r : Model) : Yes (asgn r) (seeds 12525) :=
  moveClause r 12525 (sparseMask 0x7d1ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4115 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed12526 (r : Model) : Yes (asgn r) (seeds 12526) :=
  moveClause r 12526 (sparseMask 0x13a1ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4115 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed12527 (r : Model) : Yes (asgn r) (seeds 12527) :=
  moveClause r 12527 (sparseMask 0x19a1ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4115 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12528 (r : Model) : Yes (asgn r) (seeds 12528) :=
  moveClause r 12528 (sparseMask 0x851ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4116 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12529 (r : Model) : Yes (asgn r) (seeds 12529) :=
  moveClause r 12529 (sparseMask 0x1421ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4116 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed12530 (r : Model) : Yes (asgn r) (seeds 12530) :=
  moveClause r 12530 (sparseMask 0x1b81ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4116 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12532 (r : Model) : Yes (asgn r) (seeds 12532) :=
  moveClause r 12532 (sparseMask 0x76009b0153) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 ((r.q.mono 9 2 6 h0 (swap r 6 9 h1)))

theorem seed12533 (r : Model) : Yes (asgn r) (seeds 12533) :=
  moveClause r 12533 (sparseMask 0x9b03910793) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.route 9 2 6 h0 h1 h2

theorem seed12535 (r : Model) : Yes (asgn r) (seeds 12535) :=
  moveClause r 12535 (sparseMask 0x791eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4117 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed12536 (r : Model) : Yes (asgn r) (seeds 12536) :=
  moveClause r 12536 (sparseMask 0x15e1eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4117 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12537 (r : Model) : Yes (asgn r) (seeds 12537) :=
  moveClause r 12537 (sparseMask 0x17a1eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4117 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12538 (r : Model) : Yes (asgn r) (seeds 12538) :=
  moveClause r 12538 (sparseMask 0x1621ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq4118 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed12539 (r : Model) : Yes (asgn r) (seeds 12539) :=
  moveClause r 12539 (sparseMask 0x19a1ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq4118 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12540 (r : Model) : Yes (asgn r) (seeds 12540) :=
  moveClause r 12540 (sparseMask 0x851eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4119 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12541 (r : Model) : Yes (asgn r) (seeds 12541) :=
  moveClause r 12541 (sparseMask 0x16a1eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4119 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12542 (r : Model) : Yes (asgn r) (seeds 12542) :=
  moveClause r 12542 (sparseMask 0x1b81eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4119 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12544 (r : Model) : Yes (asgn r) (seeds 12544) :=
  moveClause r 12544 (sparseMask 0x7a009b0179) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 ((r.q.mono 9 2 7 h0 (swap r 7 9 h1)))

theorem seed12545 (r : Model) : Yes (asgn r) (seeds 12545) :=
  moveClause r 12545 (sparseMask 0x9b03a9084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.route 9 2 7 h0 h1 h2

theorem seed12547 (r : Model) : Yes (asgn r) (seeds 12547) :=
  moveClause r 12547 (sparseMask 0x7d1eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4120 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed12548 (r : Model) : Yes (asgn r) (seeds 12548) :=
  moveClause r 12548 (sparseMask 0x1841eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4120 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed12549 (r : Model) : Yes (asgn r) (seeds 12549) :=
  moveClause r 12549 (sparseMask 0x19a1eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4120 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12550 (r : Model) : Yes (asgn r) (seeds 12550) :=
  moveClause r 12550 (sparseMask 0x851eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4121 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12551 (r : Model) : Yes (asgn r) (seeds 12551) :=
  moveClause r 12551 (sparseMask 0x18c1eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4121 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed12552 (r : Model) : Yes (asgn r) (seeds 12552) :=
  moveClause r 12552 (sparseMask 0x1b81eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4121 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12554 (r : Model) : Yes (asgn r) (seeds 12554) :=
  moveClause r 12554 (sparseMask 0x7e009b0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 ((r.q.mono 9 2 8 h0 (swap r 8 9 h1)))

theorem seed12555 (r : Model) : Yes (asgn r) (seeds 12555) :=
  moveClause r 12555 (sparseMask 0x9b03bf08f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.route 9 2 8 h0 h1 h2

theorem seed12557 (r : Model) : Yes (asgn r) (seeds 12557) :=
  moveClause r 12557 (sparseMask 0x851eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4122 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed12558 (r : Model) : Yes (asgn r) (seeds 12558) :=
  moveClause r 12558 (sparseMask 0x1b81eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4122 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12560 (r : Model) : Yes (asgn r) (seeds 12560) :=
  moveClause r 12560 (sparseMask 0x86009b01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq68 r) rfl
  h2 ((r.q.mono 9 2 10 h0 h1))

theorem seed12561 (r : Model) : Yes (asgn r) (seeds 12561) :=
  moveClause r 12561 (sparseMask 0x9b03e3090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.route 9 2 10 h0 h1 h2

theorem seed12564 (r : Model) : Yes (asgn r) (seeds 12564) :=
  moveClause r 12564 (sparseMask 0x5700a800d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 9 3 0 h0 (swap r 0 9 h1)))

theorem seed12565 (r : Model) : Yes (asgn r) (seeds 12565) :=
  moveClause r 12565 (sparseMask 0xa500d501ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 9 3 0 h0 h1 h2

theorem seed12567 (r : Model) : Yes (asgn r) (seeds 12567) :=
  moveClause r 12567 (sparseMask 0x81eb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4123 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12568 (r : Model) : Yes (asgn r) (seeds 12568) :=
  moveClause r 12568 (sparseMask 0xe1eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4124 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12569 (r : Model) : Yes (asgn r) (seeds 12569) :=
  moveClause r 12569 (sparseMask 0x141ebb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4125 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12570 (r : Model) : Yes (asgn r) (seeds 12570) :=
  moveClause r 12570 (sparseMask 0x1a1ebd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4126 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12571 (r : Model) : Yes (asgn r) (seeds 12571) :=
  moveClause r 12571 (sparseMask 0xbf1ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4127 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12572 (r : Model) : Yes (asgn r) (seeds 12572) :=
  moveClause r 12572 (sparseMask 0x261ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4127 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed12573 (r : Model) : Yes (asgn r) (seeds 12573) :=
  moveClause r 12573 (sparseMask 0x1b81ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4127 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12575 (r : Model) : Yes (asgn r) (seeds 12575) :=
  moveClause r 12575 (sparseMask 0x2100d50228) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 9 3 1 h0 (swap r 1 9 h1)))

theorem seed12576 (r : Model) : Yes (asgn r) (seeds 12576) :=
  moveClause r 12576 (sparseMask 0xd5022502c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 9 3 1 h0 h1 h2

theorem seed12578 (r : Model) : Yes (asgn r) (seeds 12578) :=
  moveClause r 12578 (sparseMask 0x2e1ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4128 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12579 (r : Model) : Yes (asgn r) (seeds 12579) :=
  moveClause r 12579 (sparseMask 0x1281ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4128 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12580 (r : Model) : Yes (asgn r) (seeds 12580) :=
  moveClause r 12580 (sparseMask 0x381ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4129 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12581 (r : Model) : Yes (asgn r) (seeds 12581) :=
  moveClause r 12581 (sparseMask 0x1541ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4129 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12582 (r : Model) : Yes (asgn r) (seeds 12582) :=
  moveClause r 12582 (sparseMask 0xb31ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4130 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed12583 (r : Model) : Yes (asgn r) (seeds 12583) :=
  moveClause r 12583 (sparseMask 0x421ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4130 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12584 (r : Model) : Yes (asgn r) (seeds 12584) :=
  moveClause r 12584 (sparseMask 0x17a1ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4130 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12585 (r : Model) : Yes (asgn r) (seeds 12585) :=
  moveClause r 12585 (sparseMask 0xb71ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4131 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12586 (r : Model) : Yes (asgn r) (seeds 12586) :=
  moveClause r 12586 (sparseMask 0x4c1ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4131 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed12587 (r : Model) : Yes (asgn r) (seeds 12587) :=
  moveClause r 12587 (sparseMask 0x19a1ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4131 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12588 (r : Model) : Yes (asgn r) (seeds 12588) :=
  moveClause r 12588 (sparseMask 0xbf1ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4132 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12589 (r : Model) : Yes (asgn r) (seeds 12589) :=
  moveClause r 12589 (sparseMask 0x601ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4132 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed12590 (r : Model) : Yes (asgn r) (seeds 12590) :=
  moveClause r 12590 (sparseMask 0x1b81ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4132 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12592 (r : Model) : Yes (asgn r) (seeds 12592) :=
  moveClause r 12592 (sparseMask 0x8100d50336) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 9 3 2 h0 (swap r 2 9 h1)))

theorem seed12593 (r : Model) : Yes (asgn r) (seeds 12593) :=
  moveClause r 12593 (sparseMask 0xd5033303d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 9 3 2 h0 h1 h2

theorem seed12595 (r : Model) : Yes (asgn r) (seeds 12595) :=
  moveClause r 12595 (sparseMask 0xab1ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4133 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed12596 (r : Model) : Yes (asgn r) (seeds 12596) :=
  moveClause r 12596 (sparseMask 0x8c1ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4133 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12597 (r : Model) : Yes (asgn r) (seeds 12597) :=
  moveClause r 12597 (sparseMask 0x1281ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4133 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12598 (r : Model) : Yes (asgn r) (seeds 12598) :=
  moveClause r 12598 (sparseMask 0xaf1ecd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4134 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed12599 (r : Model) : Yes (asgn r) (seeds 12599) :=
  moveClause r 12599 (sparseMask 0x901ecd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4134 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
