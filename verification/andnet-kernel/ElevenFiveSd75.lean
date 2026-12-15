import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13500 (r : Model) : Yes (asgn r) (seeds 13500) :=
  moveClause r 13500 (sparseMask 0xd90499079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.route 10 3 6 h0 h1 h2

theorem seed13502 (r : Model) : Yes (asgn r) (seeds 13502) :=
  moveClause r 13502 (sparseMask 0xb320db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4427 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed13503 (r : Model) : Yes (asgn r) (seeds 13503) :=
  moveClause r 13503 (sparseMask 0x15e20db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4427 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed13504 (r : Model) : Yes (asgn r) (seeds 13504) :=
  moveClause r 13504 (sparseMask 0x17e20db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4427 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13505 (r : Model) : Yes (asgn r) (seeds 13505) :=
  moveClause r 13505 (sparseMask 0x16220dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4428 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed13506 (r : Model) : Yes (asgn r) (seeds 13506) :=
  moveClause r 13506 (sparseMask 0x19e20dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4428 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13507 (r : Model) : Yes (asgn r) (seeds 13507) :=
  moveClause r 13507 (sparseMask 0x16620df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4429 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13508 (r : Model) : Yes (asgn r) (seeds 13508) :=
  moveClause r 13508 (sparseMask 0x1b820df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4429 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13510 (r : Model) : Yes (asgn r) (seeds 13510) :=
  moveClause r 13510 (sparseMask 0xb400d9017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 ((r.q.mono 10 3 7 h0 (swap r 7 10 h1)))

theorem seed13511 (r : Model) : Yes (asgn r) (seeds 13511) :=
  moveClause r 13511 (sparseMask 0xd904b10857) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.route 10 3 7 h0 h1 h2

theorem seed13513 (r : Model) : Yes (asgn r) (seeds 13513) :=
  moveClause r 13513 (sparseMask 0xb720e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4430 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed13514 (r : Model) : Yes (asgn r) (seeds 13514) :=
  moveClause r 13514 (sparseMask 0x18420e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4430 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13515 (r : Model) : Yes (asgn r) (seeds 13515) :=
  moveClause r 13515 (sparseMask 0x19e20e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4430 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13516 (r : Model) : Yes (asgn r) (seeds 13516) :=
  moveClause r 13516 (sparseMask 0xbb20e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4431 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13517 (r : Model) : Yes (asgn r) (seeds 13517) :=
  moveClause r 13517 (sparseMask 0x18820e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4431 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13518 (r : Model) : Yes (asgn r) (seeds 13518) :=
  moveClause r 13518 (sparseMask 0x1b820e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4431 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13520 (r : Model) : Yes (asgn r) (seeds 13520) :=
  moveClause r 13520 (sparseMask 0xb800d9019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 ((r.q.mono 10 3 8 h0 (swap r 8 10 h1)))

theorem seed13521 (r : Model) : Yes (asgn r) (seeds 13521) :=
  moveClause r 13521 (sparseMask 0xd904c708f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.route 10 3 8 h0 h1 h2

theorem seed13523 (r : Model) : Yes (asgn r) (seeds 13523) :=
  moveClause r 13523 (sparseMask 0xbb20e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4432 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13524 (r : Model) : Yes (asgn r) (seeds 13524) :=
  moveClause r 13524 (sparseMask 0x1a420e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4432 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.1

theorem seed13525 (r : Model) : Yes (asgn r) (seeds 13525) :=
  moveClause r 13525 (sparseMask 0x1b820e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4432 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13527 (r : Model) : Yes (asgn r) (seeds 13527) :=
  moveClause r 13527 (sparseMask 0xbc00d901b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 ((r.q.mono 10 3 9 h0 (swap r 9 10 h1)))

theorem seed13528 (r : Model) : Yes (asgn r) (seeds 13528) :=
  moveClause r 13528 (sparseMask 0xd904db096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.route 10 3 9 h0 h1 h2

theorem seed13531 (r : Model) : Yes (asgn r) (seeds 13531) :=
  moveClause r 13531 (sparseMask 0x6100e20113) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 10 4 0 h0 (swap r 0 10 h1)))

theorem seed13532 (r : Model) : Yes (asgn r) (seeds 13532) :=
  moveClause r 13532 (sparseMask 0xdf011301c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 10 4 0 h0 h1 h2

theorem seed13534 (r : Model) : Yes (asgn r) (seeds 13534) :=
  moveClause r 13534 (sparseMask 0x820e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4433 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13535 (r : Model) : Yes (asgn r) (seeds 13535) :=
  moveClause r 13535 (sparseMask 0xe20e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4434 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13536 (r : Model) : Yes (asgn r) (seeds 13536) :=
  moveClause r 13536 (sparseMask 0x1420eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4435 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed13537 (r : Model) : Yes (asgn r) (seeds 13537) :=
  moveClause r 13537 (sparseMask 0x1a20ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4436 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed13538 (r : Model) : Yes (asgn r) (seeds 13538) :=
  moveClause r 13538 (sparseMask 0x2020ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4437 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed13540 (r : Model) : Yes (asgn r) (seeds 13540) :=
  moveClause r 13540 (sparseMask 0x270113024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 10 4 1 h0 (swap r 1 10 h1)))

theorem seed13541 (r : Model) : Yes (asgn r) (seeds 13541) :=
  moveClause r 13541 (sparseMask 0x113024702d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 10 4 1 h0 h1 h2

theorem seed13543 (r : Model) : Yes (asgn r) (seeds 13543) :=
  moveClause r 13543 (sparseMask 0xe520f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4438 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed13544 (r : Model) : Yes (asgn r) (seeds 13544) :=
  moveClause r 13544 (sparseMask 0x2e20f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4438 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13545 (r : Model) : Yes (asgn r) (seeds 13545) :=
  moveClause r 13545 (sparseMask 0x12c20f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4438 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13546 (r : Model) : Yes (asgn r) (seeds 13546) :=
  moveClause r 13546 (sparseMask 0xe920f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4439 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed13547 (r : Model) : Yes (asgn r) (seeds 13547) :=
  moveClause r 13547 (sparseMask 0x3820f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4439 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13548 (r : Model) : Yes (asgn r) (seeds 13548) :=
  moveClause r 13548 (sparseMask 0x15820f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4439 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13549 (r : Model) : Yes (asgn r) (seeds 13549) :=
  moveClause r 13549 (sparseMask 0xed20f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4440 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed13550 (r : Model) : Yes (asgn r) (seeds 13550) :=
  moveClause r 13550 (sparseMask 0x4220f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4440 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13551 (r : Model) : Yes (asgn r) (seeds 13551) :=
  moveClause r 13551 (sparseMask 0x17e20f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4440 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13552 (r : Model) : Yes (asgn r) (seeds 13552) :=
  moveClause r 13552 (sparseMask 0xf120f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4441 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed13553 (r : Model) : Yes (asgn r) (seeds 13553) :=
  moveClause r 13553 (sparseMask 0x4c20f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4441 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13554 (r : Model) : Yes (asgn r) (seeds 13554) :=
  moveClause r 13554 (sparseMask 0x19e20f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4441 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13555 (r : Model) : Yes (asgn r) (seeds 13555) :=
  moveClause r 13555 (sparseMask 0xf520f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4442 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13556 (r : Model) : Yes (asgn r) (seeds 13556) :=
  moveClause r 13556 (sparseMask 0x5620f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4442 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13557 (r : Model) : Yes (asgn r) (seeds 13557) :=
  moveClause r 13557 (sparseMask 0x1b820f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4442 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13559 (r : Model) : Yes (asgn r) (seeds 13559) :=
  moveClause r 13559 (sparseMask 0x8501130358) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 10 4 2 h0 (swap r 2 10 h1)))

theorem seed13560 (r : Model) : Yes (asgn r) (seeds 13560) :=
  moveClause r 13560 (sparseMask 0x113035503e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 10 4 2 h0 h1 h2

theorem seed13562 (r : Model) : Yes (asgn r) (seeds 13562) :=
  moveClause r 13562 (sparseMask 0xe520fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4443 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed13563 (r : Model) : Yes (asgn r) (seeds 13563) :=
  moveClause r 13563 (sparseMask 0x8c20fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4443 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13564 (r : Model) : Yes (asgn r) (seeds 13564) :=
  moveClause r 13564 (sparseMask 0x12c20fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4443 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13565 (r : Model) : Yes (asgn r) (seeds 13565) :=
  moveClause r 13565 (sparseMask 0xe920fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4444 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed13566 (r : Model) : Yes (asgn r) (seeds 13566) :=
  moveClause r 13566 (sparseMask 0x9020fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4444 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13567 (r : Model) : Yes (asgn r) (seeds 13567) :=
  moveClause r 13567 (sparseMask 0x15820fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4444 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13568 (r : Model) : Yes (asgn r) (seeds 13568) :=
  moveClause r 13568 (sparseMask 0xed20ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4445 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed13569 (r : Model) : Yes (asgn r) (seeds 13569) :=
  moveClause r 13569 (sparseMask 0x9420ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4445 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13570 (r : Model) : Yes (asgn r) (seeds 13570) :=
  moveClause r 13570 (sparseMask 0x17e20ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4445 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13571 (r : Model) : Yes (asgn r) (seeds 13571) :=
  moveClause r 13571 (sparseMask 0xf12101) (by decide +kernel) fun h =>
  let h0 := neg h (eq4446 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed13572 (r : Model) : Yes (asgn r) (seeds 13572) :=
  moveClause r 13572 (sparseMask 0x982101) (by decide +kernel) fun h =>
  let h0 := neg h (eq4446 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13573 (r : Model) : Yes (asgn r) (seeds 13573) :=
  moveClause r 13573 (sparseMask 0x19e2101) (by decide +kernel) fun h =>
  let h0 := neg h (eq4446 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13574 (r : Model) : Yes (asgn r) (seeds 13574) :=
  moveClause r 13574 (sparseMask 0xf52103) (by decide +kernel) fun h =>
  let h0 := neg h (eq4447 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13575 (r : Model) : Yes (asgn r) (seeds 13575) :=
  moveClause r 13575 (sparseMask 0x9c2103) (by decide +kernel) fun h =>
  let h0 := neg h (eq4447 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13576 (r : Model) : Yes (asgn r) (seeds 13576) :=
  moveClause r 13576 (sparseMask 0x1b82103) (by decide +kernel) fun h =>
  let h0 := neg h (eq4447 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13578 (r : Model) : Yes (asgn r) (seeds 13578) :=
  moveClause r 13578 (sparseMask 0xbf01130460) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 10 4 3 h0 (swap r 3 10 h1)))

theorem seed13579 (r : Model) : Yes (asgn r) (seeds 13579) :=
  moveClause r 13579 (sparseMask 0x113045d04eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 10 4 3 h0 h1 h2

theorem seed13581 (r : Model) : Yes (asgn r) (seeds 13581) :=
  moveClause r 13581 (sparseMask 0xc62105) (by decide +kernel) fun h =>
  let h0 := neg h (eq4448 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13582 (r : Model) : Yes (asgn r) (seeds 13582) :=
  moveClause r 13582 (sparseMask 0x12c2105) (by decide +kernel) fun h =>
  let h0 := neg h (eq4448 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13583 (r : Model) : Yes (asgn r) (seeds 13583) :=
  moveClause r 13583 (sparseMask 0xe92107) (by decide +kernel) fun h =>
  let h0 := neg h (eq4449 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed13584 (r : Model) : Yes (asgn r) (seeds 13584) :=
  moveClause r 13584 (sparseMask 0xca2107) (by decide +kernel) fun h =>
  let h0 := neg h (eq4449 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13585 (r : Model) : Yes (asgn r) (seeds 13585) :=
  moveClause r 13585 (sparseMask 0x1582107) (by decide +kernel) fun h =>
  let h0 := neg h (eq4449 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13586 (r : Model) : Yes (asgn r) (seeds 13586) :=
  moveClause r 13586 (sparseMask 0xed2109) (by decide +kernel) fun h =>
  let h0 := neg h (eq4450 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed13587 (r : Model) : Yes (asgn r) (seeds 13587) :=
  moveClause r 13587 (sparseMask 0xce2109) (by decide +kernel) fun h =>
  let h0 := neg h (eq4450 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13588 (r : Model) : Yes (asgn r) (seeds 13588) :=
  moveClause r 13588 (sparseMask 0x17e2109) (by decide +kernel) fun h =>
  let h0 := neg h (eq4450 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13589 (r : Model) : Yes (asgn r) (seeds 13589) :=
  moveClause r 13589 (sparseMask 0xf1210b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4451 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed13590 (r : Model) : Yes (asgn r) (seeds 13590) :=
  moveClause r 13590 (sparseMask 0xd2210b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4451 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13591 (r : Model) : Yes (asgn r) (seeds 13591) :=
  moveClause r 13591 (sparseMask 0x19e210b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4451 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13592 (r : Model) : Yes (asgn r) (seeds 13592) :=
  moveClause r 13592 (sparseMask 0xf5210d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4452 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13593 (r : Model) : Yes (asgn r) (seeds 13593) :=
  moveClause r 13593 (sparseMask 0xd6210d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4452 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13594 (r : Model) : Yes (asgn r) (seeds 13594) :=
  moveClause r 13594 (sparseMask 0x1b8210d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4452 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13596 (r : Model) : Yes (asgn r) (seeds 13596) :=
  moveClause r 13596 (sparseMask 0xe60113012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 ((r.q.mono 10 4 5 h0 (swap r 5 10 h1)))

theorem seed13597 (r : Model) : Yes (asgn r) (seeds 13597) :=
  moveClause r 13597 (sparseMask 0x113058106d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.route 10 4 5 h0 h1 h2

theorem seed13599 (r : Model) : Yes (asgn r) (seeds 13599) :=
  moveClause r 13599 (sparseMask 0xe9210f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4453 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed13600 (r : Model) : Yes (asgn r) (seeds 13600) :=
  moveClause r 13600 (sparseMask 0x132210f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4453 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13601 (r : Model) : Yes (asgn r) (seeds 13601) :=
  moveClause r 13601 (sparseMask 0x158210f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4453 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13602 (r : Model) : Yes (asgn r) (seeds 13602) :=
  moveClause r 13602 (sparseMask 0x1362111) (by decide +kernel) fun h =>
  let h0 := neg h (eq4454 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed13603 (r : Model) : Yes (asgn r) (seeds 13603) :=
  moveClause r 13603 (sparseMask 0x17e2111) (by decide +kernel) fun h =>
  let h0 := neg h (eq4454 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13604 (r : Model) : Yes (asgn r) (seeds 13604) :=
  moveClause r 13604 (sparseMask 0x13a2113) (by decide +kernel) fun h =>
  let h0 := neg h (eq4455 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed13605 (r : Model) : Yes (asgn r) (seeds 13605) :=
  moveClause r 13605 (sparseMask 0x19e2113) (by decide +kernel) fun h =>
  let h0 := neg h (eq4455 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13606 (r : Model) : Yes (asgn r) (seeds 13606) :=
  moveClause r 13606 (sparseMask 0x13e2115) (by decide +kernel) fun h =>
  let h0 := neg h (eq4456 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed13607 (r : Model) : Yes (asgn r) (seeds 13607) :=
  moveClause r 13607 (sparseMask 0x1b82115) (by decide +kernel) fun h =>
  let h0 := neg h (eq4456 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13609 (r : Model) : Yes (asgn r) (seeds 13609) :=
  moveClause r 13609 (sparseMask 0xea01130157) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 ((r.q.mono 10 4 6 h0 (swap r 6 10 h1)))

theorem seed13610 (r : Model) : Yes (asgn r) (seeds 13610) :=
  moveClause r 13610 (sparseMask 0x113059b079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.route 10 4 6 h0 h1 h2

theorem seed13612 (r : Model) : Yes (asgn r) (seeds 13612) :=
  moveClause r 13612 (sparseMask 0xed2117) (by decide +kernel) fun h =>
  let h0 := neg h (eq4457 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed13613 (r : Model) : Yes (asgn r) (seeds 13613) :=
  moveClause r 13613 (sparseMask 0x15e2117) (by decide +kernel) fun h =>
  let h0 := neg h (eq4457 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed13614 (r : Model) : Yes (asgn r) (seeds 13614) :=
  moveClause r 13614 (sparseMask 0x17e2117) (by decide +kernel) fun h =>
  let h0 := neg h (eq4457 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13615 (r : Model) : Yes (asgn r) (seeds 13615) :=
  moveClause r 13615 (sparseMask 0xf12119) (by decide +kernel) fun h =>
  let h0 := neg h (eq4458 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed13616 (r : Model) : Yes (asgn r) (seeds 13616) :=
  moveClause r 13616 (sparseMask 0x1622119) (by decide +kernel) fun h =>
  let h0 := neg h (eq4458 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed13617 (r : Model) : Yes (asgn r) (seeds 13617) :=
  moveClause r 13617 (sparseMask 0x19e2119) (by decide +kernel) fun h =>
  let h0 := neg h (eq4458 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13618 (r : Model) : Yes (asgn r) (seeds 13618) :=
  moveClause r 13618 (sparseMask 0xf5211b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4459 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13619 (r : Model) : Yes (asgn r) (seeds 13619) :=
  moveClause r 13619 (sparseMask 0x166211b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4459 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13620 (r : Model) : Yes (asgn r) (seeds 13620) :=
  moveClause r 13620 (sparseMask 0x1b8211b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4459 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13622 (r : Model) : Yes (asgn r) (seeds 13622) :=
  moveClause r 13622 (sparseMask 0xee0113017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 ((r.q.mono 10 4 7 h0 (swap r 7 10 h1)))

theorem seed13623 (r : Model) : Yes (asgn r) (seeds 13623) :=
  moveClause r 13623 (sparseMask 0x11305b30857) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.route 10 4 7 h0 h1 h2

theorem seed13625 (r : Model) : Yes (asgn r) (seeds 13625) :=
  moveClause r 13625 (sparseMask 0xf1211d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4460 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed13626 (r : Model) : Yes (asgn r) (seeds 13626) :=
  moveClause r 13626 (sparseMask 0x184211d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4460 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13627 (r : Model) : Yes (asgn r) (seeds 13627) :=
  moveClause r 13627 (sparseMask 0x19e211d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4460 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13628 (r : Model) : Yes (asgn r) (seeds 13628) :=
  moveClause r 13628 (sparseMask 0xf20183019d211e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4460 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq208 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed13629 (r : Model) : Yes (asgn r) (seeds 13629) :=
  moveClause r 13629 (sparseMask 0xf5211f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4461 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13630 (r : Model) : Yes (asgn r) (seeds 13630) :=
  moveClause r 13630 (sparseMask 0x188211f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4461 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13631 (r : Model) : Yes (asgn r) (seeds 13631) :=
  moveClause r 13631 (sparseMask 0x1b8211f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4461 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13633 (r : Model) : Yes (asgn r) (seeds 13633) :=
  moveClause r 13633 (sparseMask 0xf20113019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 ((r.q.mono 10 4 8 h0 (swap r 8 10 h1)))

theorem seed13634 (r : Model) : Yes (asgn r) (seeds 13634) :=
  moveClause r 13634 (sparseMask 0x11305c908f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.route 10 4 8 h0 h1 h2

theorem seed13636 (r : Model) : Yes (asgn r) (seeds 13636) :=
  moveClause r 13636 (sparseMask 0xf52121) (by decide +kernel) fun h =>
  let h0 := neg h (eq4462 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed13637 (r : Model) : Yes (asgn r) (seeds 13637) :=
  moveClause r 13637 (sparseMask 0x1a42121) (by decide +kernel) fun h =>
  let h0 := neg h (eq4462 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.1

theorem seed13638 (r : Model) : Yes (asgn r) (seeds 13638) :=
  moveClause r 13638 (sparseMask 0x1b82121) (by decide +kernel) fun h =>
  let h0 := neg h (eq4462 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13639 (r : Model) : Yes (asgn r) (seeds 13639) :=
  moveClause r 13639 (sparseMask 0xf601a301b72122) (by decide +kernel) fun h =>
  let h0 := pos h (eq4462 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed13641 (r : Model) : Yes (asgn r) (seeds 13641) :=
  moveClause r 13641 (sparseMask 0xf6011301b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 ((r.q.mono 10 4 9 h0 (swap r 9 10 h1)))

theorem seed13642 (r : Model) : Yes (asgn r) (seeds 13642) :=
  moveClause r 13642 (sparseMask 0x11305dd096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.route 10 4 9 h0 h1 h2

theorem seed13645 (r : Model) : Yes (asgn r) (seeds 13645) :=
  moveClause r 13645 (sparseMask 0x3000610141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 (swap r 5 0 (r.q.mono 10 5 0 h0 (swap r 0 10 h1)))

theorem seed13647 (r : Model) : Yes (asgn r) (seeds 13647) :=
  moveClause r 13647 (sparseMask 0x2d00600141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := pos h (eq49 r) rfl
  h2 (r.q.trans 10 5 1 h0 h1)

theorem seed13648 (r : Model) : Yes (asgn r) (seeds 13648) :=
  moveClause r 13648 (sparseMask 0xa00270141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 (swap r 5 1 (r.q.mono 10 5 1 h0 (swap r 1 10 h1)))

theorem seed13649 (r : Model) : Yes (asgn r) (seeds 13649) :=
  moveClause r 13649 (sparseMask 0x14101dd02d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.route 10 5 1 h0 h1 h2

theorem seed13651 (r : Model) : Yes (asgn r) (seeds 13651) :=
  moveClause r 13651 (sparseMask 0x382123) (by decide +kernel) fun h =>
  let h0 := neg h (eq4467 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13652 (r : Model) : Yes (asgn r) (seeds 13652) :=
  moveClause r 13652 (sparseMask 0x1582123) (by decide +kernel) fun h =>
  let h0 := neg h (eq4467 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13653 (r : Model) : Yes (asgn r) (seeds 13653) :=
  moveClause r 13653 (sparseMask 0x422125) (by decide +kernel) fun h =>
  let h0 := neg h (eq4468 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13654 (r : Model) : Yes (asgn r) (seeds 13654) :=
  moveClause r 13654 (sparseMask 0x17e2125) (by decide +kernel) fun h =>
  let h0 := neg h (eq4468 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13655 (r : Model) : Yes (asgn r) (seeds 13655) :=
  moveClause r 13655 (sparseMask 0x1232127) (by decide +kernel) fun h =>
  let h0 := neg h (eq4469 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13656 (r : Model) : Yes (asgn r) (seeds 13656) :=
  moveClause r 13656 (sparseMask 0x4c2127) (by decide +kernel) fun h =>
  let h0 := neg h (eq4469 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13657 (r : Model) : Yes (asgn r) (seeds 13657) :=
  moveClause r 13657 (sparseMask 0x19e2127) (by decide +kernel) fun h =>
  let h0 := neg h (eq4469 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13658 (r : Model) : Yes (asgn r) (seeds 13658) :=
  moveClause r 13658 (sparseMask 0x1272129) (by decide +kernel) fun h =>
  let h0 := neg h (eq4470 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed13659 (r : Model) : Yes (asgn r) (seeds 13659) :=
  moveClause r 13659 (sparseMask 0x562129) (by decide +kernel) fun h =>
  let h0 := neg h (eq4470 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13660 (r : Model) : Yes (asgn r) (seeds 13660) :=
  moveClause r 13660 (sparseMask 0x1b82129) (by decide +kernel) fun h =>
  let h0 := neg h (eq4470 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13662 (r : Model) : Yes (asgn r) (seeds 13662) :=
  moveClause r 13662 (sparseMask 0x8b00a00141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := pos h (eq81 r) rfl
  h2 (r.q.trans 10 5 2 h0 h1)

theorem seed13663 (r : Model) : Yes (asgn r) (seeds 13663) :=
  moveClause r 13663 (sparseMask 0x7200850141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 (swap r 5 2 (r.q.mono 10 5 2 h0 (swap r 2 10 h1)))

theorem seed13664 (r : Model) : Yes (asgn r) (seeds 13664) :=
  moveClause r 13664 (sparseMask 0x14102f103e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.route 10 5 2 h0 h1 h2

theorem seed13666 (r : Model) : Yes (asgn r) (seeds 13666) :=
  moveClause r 13666 (sparseMask 0x11b212b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4471 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed13667 (r : Model) : Yes (asgn r) (seeds 13667) :=
  moveClause r 13667 (sparseMask 0x90212b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4471 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13668 (r : Model) : Yes (asgn r) (seeds 13668) :=
  moveClause r 13668 (sparseMask 0x158212b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4471 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13669 (r : Model) : Yes (asgn r) (seeds 13669) :=
  moveClause r 13669 (sparseMask 0x11f212d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4472 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed13670 (r : Model) : Yes (asgn r) (seeds 13670) :=
  moveClause r 13670 (sparseMask 0x94212d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4472 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13671 (r : Model) : Yes (asgn r) (seeds 13671) :=
  moveClause r 13671 (sparseMask 0x17e212d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4472 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13672 (r : Model) : Yes (asgn r) (seeds 13672) :=
  moveClause r 13672 (sparseMask 0x123212f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4473 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13673 (r : Model) : Yes (asgn r) (seeds 13673) :=
  moveClause r 13673 (sparseMask 0x98212f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4473 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13674 (r : Model) : Yes (asgn r) (seeds 13674) :=
  moveClause r 13674 (sparseMask 0x19e212f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4473 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13675 (r : Model) : Yes (asgn r) (seeds 13675) :=
  moveClause r 13675 (sparseMask 0x9c2131) (by decide +kernel) fun h =>
  let h0 := neg h (eq4474 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13676 (r : Model) : Yes (asgn r) (seeds 13676) :=
  moveClause r 13676 (sparseMask 0x1b82131) (by decide +kernel) fun h =>
  let h0 := neg h (eq4474 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13678 (r : Model) : Yes (asgn r) (seeds 13678) :=
  moveClause r 13678 (sparseMask 0xc500da0141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := pos h (eq110 r) rfl
  h2 (r.q.trans 10 5 3 h0 h1)

theorem seed13679 (r : Model) : Yes (asgn r) (seeds 13679) :=
  moveClause r 13679 (sparseMask 0xac00bf0141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 (swap r 5 3 (r.q.mono 10 5 3 h0 (swap r 3 10 h1)))

end ElevenFiveSAT
