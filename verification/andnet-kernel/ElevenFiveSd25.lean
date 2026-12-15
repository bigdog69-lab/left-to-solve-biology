import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4500 (r : Model) : Yes (asgn r) (seeds 4500) :=
  moveClause r 4500 (sparseMask 0xa501ad0417) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 3 9 h0 h1 h2

theorem seed4502 (r : Model) : Yes (asgn r) (seeds 4502) :=
  moveClause r 4502 (sparseMask 0xbf0b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1417 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4503 (r : Model) : Yes (asgn r) (seeds 4503) :=
  moveClause r 4503 (sparseMask 0x620b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1417 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4504 (r : Model) : Yes (asgn r) (seeds 4504) :=
  moveClause r 4504 (sparseMask 0x1be0b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1417 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed4506 (r : Model) : Yes (asgn r) (seeds 4506) :=
  moveClause r 4506 (sparseMask 0x4db0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1418 r) rfl
  let h1 := neg h (eq623 r) rfl
  h0.1 h1

theorem seed4507 (r : Model) : Yes (asgn r) (seeds 4507) :=
  moveClause r 4507 (sparseMask 0xbc0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1418 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed4508 (r : Model) : Yes (asgn r) (seeds 4508) :=
  moveClause r 4508 (sparseMask 0xbb04dc0b12) (by decide +kernel) fun h =>
  let h0 := pos h (eq1418 r) rfl
  let h1 := pos h (eq623 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4509 (r : Model) : Yes (asgn r) (seeds 4509) :=
  moveClause r 4509 (sparseMask 0x4e90b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1419 r) rfl
  let h1 := neg h (eq630 r) rfl
  h0.1 h1

theorem seed4510 (r : Model) : Yes (asgn r) (seeds 4510) :=
  moveClause r 4510 (sparseMask 0x93e0b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1419 r) rfl
  let h1 := pos h (eq1184 r) rfl
  h1 h0.2

theorem seed4511 (r : Model) : Yes (asgn r) (seeds 4511) :=
  moveClause r 4511 (sparseMask 0x4ea093d0b14) (by decide +kernel) fun h =>
  let h0 := pos h (eq1419 r) rfl
  let h1 := pos h (eq630 r) rfl
  let h2 := neg h (eq1184 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4513 (r : Model) : Yes (asgn r) (seeds 4513) :=
  moveClause r 4513 (sparseMask 0xa501c1041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq226 r) rfl
  r.q.triangle 0 3 10 h0 h1 h2

theorem seed4516 (r : Model) : Yes (asgn r) (seeds 4516) :=
  moveClause r 4516 (sparseMask 0x4eb0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1420 r) rfl
  let h1 := neg h (eq631 r) rfl
  h0.1 h1

theorem seed4517 (r : Model) : Yes (asgn r) (seeds 4517) :=
  moveClause r 4517 (sparseMask 0xc00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1420 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed4518 (r : Model) : Yes (asgn r) (seeds 4518) :=
  moveClause r 4518 (sparseMask 0xbf04ec0b16) (by decide +kernel) fun h =>
  let h0 := pos h (eq1420 r) rfl
  let h1 := pos h (eq631 r) rfl
  let h2 := neg h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4520 (r : Model) : Yes (asgn r) (seeds 4520) :=
  moveClause r 4520 (sparseMask 0x500df024b) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.triangle 0 4 1 h0 h1 h2

theorem seed4522 (r : Model) : Yes (asgn r) (seeds 4522) :=
  moveClause r 4522 (sparseMask 0xe50b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1421 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed4523 (r : Model) : Yes (asgn r) (seeds 4523) :=
  moveClause r 4523 (sparseMask 0x2e0b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1421 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed4524 (r : Model) : Yes (asgn r) (seeds 4524) :=
  moveClause r 4524 (sparseMask 0x300b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1421 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.2

theorem seed4525 (r : Model) : Yes (asgn r) (seeds 4525) :=
  moveClause r 4525 (sparseMask 0x380b19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1422 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed4526 (r : Model) : Yes (asgn r) (seeds 4526) :=
  moveClause r 4526 (sparseMask 0x3a0b19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1422 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.2

theorem seed4527 (r : Model) : Yes (asgn r) (seeds 4527) :=
  moveClause r 4527 (sparseMask 0x420b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1423 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed4528 (r : Model) : Yes (asgn r) (seeds 4528) :=
  moveClause r 4528 (sparseMask 0x440b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1423 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.2

theorem seed4529 (r : Model) : Yes (asgn r) (seeds 4529) :=
  moveClause r 4529 (sparseMask 0xf10b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1424 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4530 (r : Model) : Yes (asgn r) (seeds 4530) :=
  moveClause r 4530 (sparseMask 0x4c0b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1424 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4531 (r : Model) : Yes (asgn r) (seeds 4531) :=
  moveClause r 4531 (sparseMask 0x4e0b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1424 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.2

theorem seed4532 (r : Model) : Yes (asgn r) (seeds 4532) :=
  moveClause r 4532 (sparseMask 0xf50b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1425 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4533 (r : Model) : Yes (asgn r) (seeds 4533) :=
  moveClause r 4533 (sparseMask 0x560b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1425 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4534 (r : Model) : Yes (asgn r) (seeds 4534) :=
  moveClause r 4534 (sparseMask 0x580b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1425 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4535 (r : Model) : Yes (asgn r) (seeds 4535) :=
  moveClause r 4535 (sparseMask 0xf90b21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1426 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4536 (r : Model) : Yes (asgn r) (seeds 4536) :=
  moveClause r 4536 (sparseMask 0x600b21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1426 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed4537 (r : Model) : Yes (asgn r) (seeds 4537) :=
  moveClause r 4537 (sparseMask 0x620b21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1426 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4539 (r : Model) : Yes (asgn r) (seeds 4539) :=
  moveClause r 4539 (sparseMask 0xe30b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq115 r) rfl
  h0.1 h1

theorem seed4540 (r : Model) : Yes (asgn r) (seeds 4540) :=
  moveClause r 4540 (sparseMask 0xe20b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 h0.2

theorem seed4541 (r : Model) : Yes (asgn r) (seeds 4541) :=
  moveClause r 4541 (sparseMask 0xe100e40b24) (by decide +kernel) fun h =>
  let h0 := pos h (eq1427 r) rfl
  let h1 := pos h (eq115 r) rfl
  let h2 := neg h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4542 (r : Model) : Yes (asgn r) (seeds 4542) :=
  moveClause r 4542 (sparseMask 0x2470b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq293 r) rfl
  h0.1 h1

theorem seed4543 (r : Model) : Yes (asgn r) (seeds 4543) :=
  moveClause r 4543 (sparseMask 0x24a0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 h0.2

theorem seed4544 (r : Model) : Yes (asgn r) (seeds 4544) :=
  moveClause r 4544 (sparseMask 0x24802490b26) (by decide +kernel) fun h =>
  let h0 := pos h (eq1428 r) rfl
  let h1 := pos h (eq293 r) rfl
  let h2 := neg h (eq294 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4546 (r : Model) : Yes (asgn r) (seeds 4546) :=
  moveClause r 4546 (sparseMask 0x6f00df0359) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 4 2 h0 h1 h2

theorem seed4548 (r : Model) : Yes (asgn r) (seeds 4548) :=
  moveClause r 4548 (sparseMask 0xe50b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1429 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed4549 (r : Model) : Yes (asgn r) (seeds 4549) :=
  moveClause r 4549 (sparseMask 0x8c0b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1429 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed4550 (r : Model) : Yes (asgn r) (seeds 4550) :=
  moveClause r 4550 (sparseMask 0x3a0b29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1430 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4551 (r : Model) : Yes (asgn r) (seeds 4551) :=
  moveClause r 4551 (sparseMask 0x900b29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1430 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed4552 (r : Model) : Yes (asgn r) (seeds 4552) :=
  moveClause r 4552 (sparseMask 0xed0b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1431 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed4553 (r : Model) : Yes (asgn r) (seeds 4553) :=
  moveClause r 4553 (sparseMask 0x440b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1431 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4554 (r : Model) : Yes (asgn r) (seeds 4554) :=
  moveClause r 4554 (sparseMask 0x940b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1431 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed4555 (r : Model) : Yes (asgn r) (seeds 4555) :=
  moveClause r 4555 (sparseMask 0xf10b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1432 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4556 (r : Model) : Yes (asgn r) (seeds 4556) :=
  moveClause r 4556 (sparseMask 0x4e0b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1432 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4557 (r : Model) : Yes (asgn r) (seeds 4557) :=
  moveClause r 4557 (sparseMask 0x980b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1432 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed4558 (r : Model) : Yes (asgn r) (seeds 4558) :=
  moveClause r 4558 (sparseMask 0xf50b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1433 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4559 (r : Model) : Yes (asgn r) (seeds 4559) :=
  moveClause r 4559 (sparseMask 0x580b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1433 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4560 (r : Model) : Yes (asgn r) (seeds 4560) :=
  moveClause r 4560 (sparseMask 0x9c0b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1433 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed4561 (r : Model) : Yes (asgn r) (seeds 4561) :=
  moveClause r 4561 (sparseMask 0xf90b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1434 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4562 (r : Model) : Yes (asgn r) (seeds 4562) :=
  moveClause r 4562 (sparseMask 0x620b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1434 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4563 (r : Model) : Yes (asgn r) (seeds 4563) :=
  moveClause r 4563 (sparseMask 0xa00b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1434 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed4564 (r : Model) : Yes (asgn r) (seeds 4564) :=
  moveClause r 4564 (sparseMask 0x61009f00fa0b32) (by decide +kernel) fun h =>
  let h0 := pos h (eq1434 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := neg h (eq81 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed4566 (r : Model) : Yes (asgn r) (seeds 4566) :=
  moveClause r 4566 (sparseMask 0x3550b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq428 r) rfl
  h0.1 h1

theorem seed4567 (r : Model) : Yes (asgn r) (seeds 4567) :=
  moveClause r 4567 (sparseMask 0x3580b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 h0.2

theorem seed4568 (r : Model) : Yes (asgn r) (seeds 4568) :=
  moveClause r 4568 (sparseMask 0x35603570b34) (by decide +kernel) fun h =>
  let h0 := pos h (eq1435 r) rfl
  let h1 := pos h (eq428 r) rfl
  let h2 := neg h (eq429 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4570 (r : Model) : Yes (asgn r) (seeds 4570) :=
  moveClause r 4570 (sparseMask 0xa900df0461) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 4 3 h0 h1 h2

theorem seed4572 (r : Model) : Yes (asgn r) (seeds 4572) :=
  moveClause r 4572 (sparseMask 0x300b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1436 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4573 (r : Model) : Yes (asgn r) (seeds 4573) :=
  moveClause r 4573 (sparseMask 0xc60b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1436 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed4574 (r : Model) : Yes (asgn r) (seeds 4574) :=
  moveClause r 4574 (sparseMask 0xe90b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1437 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed4575 (r : Model) : Yes (asgn r) (seeds 4575) :=
  moveClause r 4575 (sparseMask 0x3a0b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1437 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4576 (r : Model) : Yes (asgn r) (seeds 4576) :=
  moveClause r 4576 (sparseMask 0xca0b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1437 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed4577 (r : Model) : Yes (asgn r) (seeds 4577) :=
  moveClause r 4577 (sparseMask 0xed0b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1438 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed4578 (r : Model) : Yes (asgn r) (seeds 4578) :=
  moveClause r 4578 (sparseMask 0x440b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1438 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4579 (r : Model) : Yes (asgn r) (seeds 4579) :=
  moveClause r 4579 (sparseMask 0xce0b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1438 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed4580 (r : Model) : Yes (asgn r) (seeds 4580) :=
  moveClause r 4580 (sparseMask 0xf10b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1439 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4581 (r : Model) : Yes (asgn r) (seeds 4581) :=
  moveClause r 4581 (sparseMask 0x4e0b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1439 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4582 (r : Model) : Yes (asgn r) (seeds 4582) :=
  moveClause r 4582 (sparseMask 0xd20b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1439 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed4583 (r : Model) : Yes (asgn r) (seeds 4583) :=
  moveClause r 4583 (sparseMask 0xf50b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1440 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4584 (r : Model) : Yes (asgn r) (seeds 4584) :=
  moveClause r 4584 (sparseMask 0x580b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1440 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4585 (r : Model) : Yes (asgn r) (seeds 4585) :=
  moveClause r 4585 (sparseMask 0xd60b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1440 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4586 (r : Model) : Yes (asgn r) (seeds 4586) :=
  moveClause r 4586 (sparseMask 0xf90b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1441 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4587 (r : Model) : Yes (asgn r) (seeds 4587) :=
  moveClause r 4587 (sparseMask 0x620b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1441 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4588 (r : Model) : Yes (asgn r) (seeds 4588) :=
  moveClause r 4588 (sparseMask 0xda0b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1441 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed4590 (r : Model) : Yes (asgn r) (seeds 4590) :=
  moveClause r 4590 (sparseMask 0x45d0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq560 r) rfl
  h0.1 h1

theorem seed4591 (r : Model) : Yes (asgn r) (seeds 4591) :=
  moveClause r 4591 (sparseMask 0x4600b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 h0.2

theorem seed4592 (r : Model) : Yes (asgn r) (seeds 4592) :=
  moveClause r 4592 (sparseMask 0x45e045f0b42) (by decide +kernel) fun h =>
  let h0 := pos h (eq1442 r) rfl
  let h1 := pos h (eq560 r) rfl
  let h2 := neg h (eq561 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4594 (r : Model) : Yes (asgn r) (seeds 4594) :=
  moveClause r 4594 (sparseMask 0xdf01190507) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.triangle 0 4 5 h0 h1 h2

theorem seed4596 (r : Model) : Yes (asgn r) (seeds 4596) :=
  moveClause r 4596 (sparseMask 0xe90b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1443 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed4597 (r : Model) : Yes (asgn r) (seeds 4597) :=
  moveClause r 4597 (sparseMask 0x3a0b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1443 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4598 (r : Model) : Yes (asgn r) (seeds 4598) :=
  moveClause r 4598 (sparseMask 0x1320b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1443 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed4599 (r : Model) : Yes (asgn r) (seeds 4599) :=
  moveClause r 4599 (sparseMask 0xed0b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1444 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed4600 (r : Model) : Yes (asgn r) (seeds 4600) :=
  moveClause r 4600 (sparseMask 0x440b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1444 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4601 (r : Model) : Yes (asgn r) (seeds 4601) :=
  moveClause r 4601 (sparseMask 0x1360b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1444 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed4602 (r : Model) : Yes (asgn r) (seeds 4602) :=
  moveClause r 4602 (sparseMask 0xf10b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1445 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4603 (r : Model) : Yes (asgn r) (seeds 4603) :=
  moveClause r 4603 (sparseMask 0x4e0b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1445 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4604 (r : Model) : Yes (asgn r) (seeds 4604) :=
  moveClause r 4604 (sparseMask 0x13a0b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1445 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed4605 (r : Model) : Yes (asgn r) (seeds 4605) :=
  moveClause r 4605 (sparseMask 0x580b49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1446 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4606 (r : Model) : Yes (asgn r) (seeds 4606) :=
  moveClause r 4606 (sparseMask 0x13e0b49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1446 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed4607 (r : Model) : Yes (asgn r) (seeds 4607) :=
  moveClause r 4607 (sparseMask 0x620b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1447 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4608 (r : Model) : Yes (asgn r) (seeds 4608) :=
  moveClause r 4608 (sparseMask 0x1420b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1447 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed4610 (r : Model) : Yes (asgn r) (seeds 4610) :=
  moveClause r 4610 (sparseMask 0x5810b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1448 r) rfl
  let h1 := neg h (eq706 r) rfl
  h0.1 h1

theorem seed4611 (r : Model) : Yes (asgn r) (seeds 4611) :=
  moveClause r 4611 (sparseMask 0xe60b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1448 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed4612 (r : Model) : Yes (asgn r) (seeds 4612) :=
  moveClause r 4612 (sparseMask 0xe505820b4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1448 r) rfl
  let h1 := pos h (eq706 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4613 (r : Model) : Yes (asgn r) (seeds 4613) :=
  moveClause r 4613 (sparseMask 0x6860b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1449 r) rfl
  let h1 := pos h (eq836 r) rfl
  h1 h0.2

theorem seed4614 (r : Model) : Yes (asgn r) (seeds 4614) :=
  moveClause r 4614 (sparseMask 0x59906850b50) (by decide +kernel) fun h =>
  let h0 := pos h (eq1449 r) rfl
  let h1 := neg h (eq718 r) rfl
  let h2 := neg h (eq836 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4616 (r : Model) : Yes (asgn r) (seeds 4616) :=
  moveClause r 4616 (sparseMask 0xdf0147050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 4 6 h0 h1 h2

theorem seed4618 (r : Model) : Yes (asgn r) (seeds 4618) :=
  moveClause r 4618 (sparseMask 0xed0b51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1450 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed4619 (r : Model) : Yes (asgn r) (seeds 4619) :=
  moveClause r 4619 (sparseMask 0x440b51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1450 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4620 (r : Model) : Yes (asgn r) (seeds 4620) :=
  moveClause r 4620 (sparseMask 0x15e0b51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1450 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed4621 (r : Model) : Yes (asgn r) (seeds 4621) :=
  moveClause r 4621 (sparseMask 0x4300ee015d0b52) (by decide +kernel) fun h =>
  let h0 := pos h (eq1450 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := neg h (eq35 r) rfl
  let h3 := neg h (eq176 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed4622 (r : Model) : Yes (asgn r) (seeds 4622) :=
  moveClause r 4622 (sparseMask 0xf10b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1451 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4623 (r : Model) : Yes (asgn r) (seeds 4623) :=
  moveClause r 4623 (sparseMask 0x4e0b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1451 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4624 (r : Model) : Yes (asgn r) (seeds 4624) :=
  moveClause r 4624 (sparseMask 0x1620b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1451 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4625 (r : Model) : Yes (asgn r) (seeds 4625) :=
  moveClause r 4625 (sparseMask 0xf50b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1452 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4626 (r : Model) : Yes (asgn r) (seeds 4626) :=
  moveClause r 4626 (sparseMask 0x580b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1452 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4627 (r : Model) : Yes (asgn r) (seeds 4627) :=
  moveClause r 4627 (sparseMask 0x1660b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1452 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4628 (r : Model) : Yes (asgn r) (seeds 4628) :=
  moveClause r 4628 (sparseMask 0xf90b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1453 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4629 (r : Model) : Yes (asgn r) (seeds 4629) :=
  moveClause r 4629 (sparseMask 0x620b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1453 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4630 (r : Model) : Yes (asgn r) (seeds 4630) :=
  moveClause r 4630 (sparseMask 0x16a0b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1453 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4632 (r : Model) : Yes (asgn r) (seeds 4632) :=
  moveClause r 4632 (sparseMask 0x59b0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := neg h (eq719 r) rfl
  h0.1 h1

theorem seed4633 (r : Model) : Yes (asgn r) (seeds 4633) :=
  moveClause r 4633 (sparseMask 0xea0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed4634 (r : Model) : Yes (asgn r) (seeds 4634) :=
  moveClause r 4634 (sparseMask 0xe9059c0b5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1454 r) rfl
  let h1 := pos h (eq719 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4635 (r : Model) : Yes (asgn r) (seeds 4635) :=
  moveClause r 4635 (sparseMask 0x5b20b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1455 r) rfl
  let h1 := pos h (eq730 r) rfl
  h1 h0.1

theorem seed4636 (r : Model) : Yes (asgn r) (seeds 4636) :=
  moveClause r 4636 (sparseMask 0x75c0b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1455 r) rfl
  let h1 := pos h (eq943 r) rfl
  h1 h0.2

theorem seed4637 (r : Model) : Yes (asgn r) (seeds 4637) :=
  moveClause r 4637 (sparseMask 0x5b1075b0b5c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1455 r) rfl
  let h1 := neg h (eq730 r) rfl
  let h2 := neg h (eq943 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4639 (r : Model) : Yes (asgn r) (seeds 4639) :=
  moveClause r 4639 (sparseMask 0xdf016f0513) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.triangle 0 4 7 h0 h1 h2

theorem seed4641 (r : Model) : Yes (asgn r) (seeds 4641) :=
  moveClause r 4641 (sparseMask 0xf10b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1456 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed4642 (r : Model) : Yes (asgn r) (seeds 4642) :=
  moveClause r 4642 (sparseMask 0x4e0b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1456 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4643 (r : Model) : Yes (asgn r) (seeds 4643) :=
  moveClause r 4643 (sparseMask 0x1840b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1456 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4644 (r : Model) : Yes (asgn r) (seeds 4644) :=
  moveClause r 4644 (sparseMask 0xf50b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1457 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4645 (r : Model) : Yes (asgn r) (seeds 4645) :=
  moveClause r 4645 (sparseMask 0x580b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1457 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4646 (r : Model) : Yes (asgn r) (seeds 4646) :=
  moveClause r 4646 (sparseMask 0x1880b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1457 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed4647 (r : Model) : Yes (asgn r) (seeds 4647) :=
  moveClause r 4647 (sparseMask 0xf90b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1458 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4648 (r : Model) : Yes (asgn r) (seeds 4648) :=
  moveClause r 4648 (sparseMask 0x620b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1458 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4649 (r : Model) : Yes (asgn r) (seeds 4649) :=
  moveClause r 4649 (sparseMask 0x18c0b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1458 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed4651 (r : Model) : Yes (asgn r) (seeds 4651) :=
  moveClause r 4651 (sparseMask 0x5b30b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq731 r) rfl
  h0.1 h1

theorem seed4652 (r : Model) : Yes (asgn r) (seeds 4652) :=
  moveClause r 4652 (sparseMask 0xee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed4653 (r : Model) : Yes (asgn r) (seeds 4653) :=
  moveClause r 4653 (sparseMask 0xed05b40b64) (by decide +kernel) fun h =>
  let h0 := pos h (eq1459 r) rfl
  let h1 := pos h (eq731 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4654 (r : Model) : Yes (asgn r) (seeds 4654) :=
  moveClause r 4654 (sparseMask 0x5c80b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1460 r) rfl
  let h1 := pos h (eq741 r) rfl
  h1 h0.1

theorem seed4655 (r : Model) : Yes (asgn r) (seeds 4655) :=
  moveClause r 4655 (sparseMask 0x81c0b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1460 r) rfl
  let h1 := pos h (eq1039 r) rfl
  h1 h0.2

theorem seed4656 (r : Model) : Yes (asgn r) (seeds 4656) :=
  moveClause r 4656 (sparseMask 0x5c7081b0b66) (by decide +kernel) fun h =>
  let h0 := pos h (eq1460 r) rfl
  let h1 := neg h (eq741 r) rfl
  let h2 := neg h (eq1039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4658 (r : Model) : Yes (asgn r) (seeds 4658) :=
  moveClause r 4658 (sparseMask 0xdf01910519) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 4 8 h0 h1 h2

theorem seed4660 (r : Model) : Yes (asgn r) (seeds 4660) :=
  moveClause r 4660 (sparseMask 0xf50b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1461 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed4661 (r : Model) : Yes (asgn r) (seeds 4661) :=
  moveClause r 4661 (sparseMask 0x580b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1461 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4662 (r : Model) : Yes (asgn r) (seeds 4662) :=
  moveClause r 4662 (sparseMask 0x1a40b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1461 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4663 (r : Model) : Yes (asgn r) (seeds 4663) :=
  moveClause r 4663 (sparseMask 0xf90b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1462 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4664 (r : Model) : Yes (asgn r) (seeds 4664) :=
  moveClause r 4664 (sparseMask 0x620b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1462 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4665 (r : Model) : Yes (asgn r) (seeds 4665) :=
  moveClause r 4665 (sparseMask 0x1a80b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1462 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4667 (r : Model) : Yes (asgn r) (seeds 4667) :=
  moveClause r 4667 (sparseMask 0x5c90b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := neg h (eq742 r) rfl
  h0.1 h1

theorem seed4668 (r : Model) : Yes (asgn r) (seeds 4668) :=
  moveClause r 4668 (sparseMask 0xf20b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed4669 (r : Model) : Yes (asgn r) (seeds 4669) :=
  moveClause r 4669 (sparseMask 0xf105ca0b6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1463 r) rfl
  let h1 := pos h (eq742 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4670 (r : Model) : Yes (asgn r) (seeds 4670) :=
  moveClause r 4670 (sparseMask 0x5dc0b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1464 r) rfl
  let h1 := pos h (eq751 r) rfl
  h1 h0.1

theorem seed4671 (r : Model) : Yes (asgn r) (seeds 4671) :=
  moveClause r 4671 (sparseMask 0x8c60b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1464 r) rfl
  let h1 := pos h (eq1124 r) rfl
  h1 h0.2

theorem seed4672 (r : Model) : Yes (asgn r) (seeds 4672) :=
  moveClause r 4672 (sparseMask 0x5db08c50b6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1464 r) rfl
  let h1 := neg h (eq751 r) rfl
  let h2 := neg h (eq1124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4675 (r : Model) : Yes (asgn r) (seeds 4675) :=
  moveClause r 4675 (sparseMask 0xf90b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1465 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed4676 (r : Model) : Yes (asgn r) (seeds 4676) :=
  moveClause r 4676 (sparseMask 0x620b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1465 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4677 (r : Model) : Yes (asgn r) (seeds 4677) :=
  moveClause r 4677 (sparseMask 0x1be0b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1465 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed4679 (r : Model) : Yes (asgn r) (seeds 4679) :=
  moveClause r 4679 (sparseMask 0x5dd0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1466 r) rfl
  let h1 := neg h (eq752 r) rfl
  h0.1 h1

end ElevenFiveSAT
