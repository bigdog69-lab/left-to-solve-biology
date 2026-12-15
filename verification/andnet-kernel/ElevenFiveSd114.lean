import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20520 (r : Model) : Yes (asgn r) (seeds 20520) :=
  moveClause r 20520 (sparseMask 0x1b72c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq5958 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed20521 (r : Model) : Yes (asgn r) (seeds 20521) :=
  moveClause r 20521 (sparseMask 0xf92c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq5958 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20522 (r : Model) : Yes (asgn r) (seeds 20522) :=
  moveClause r 20522 (sparseMask 0xfa01b82c5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5958 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20523 (r : Model) : Yes (asgn r) (seeds 20523) :=
  moveClause r 20523 (sparseMask 0x2c592c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5959 r) rfl
  let h1 := neg h (eq5958 r) rfl
  h0.1 h1

theorem seed20524 (r : Model) : Yes (asgn r) (seeds 20524) :=
  moveClause r 20524 (sparseMask 0xb752c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5959 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed20525 (r : Model) : Yes (asgn r) (seeds 20525) :=
  moveClause r 20525 (sparseMask 0x9812c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5959 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.2 h1

theorem seed20526 (r : Model) : Yes (asgn r) (seeds 20526) :=
  moveClause r 20526 (sparseMask 0x9820b762c5a2c5c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5959 r) rfl
  let h1 := pos h (eq5958 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1218 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20528 (r : Model) : Yes (asgn r) (seeds 20528) :=
  moveClause r 20528 (sparseMask 0xe12c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5960 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20529 (r : Model) : Yes (asgn r) (seeds 20529) :=
  moveClause r 20529 (sparseMask 0x612c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5960 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.2 h1

theorem seed20530 (r : Model) : Yes (asgn r) (seeds 20530) :=
  moveClause r 20530 (sparseMask 0x6200e22c5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5960 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20531 (r : Model) : Yes (asgn r) (seeds 20531) :=
  moveClause r 20531 (sparseMask 0x2c5d2c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5961 r) rfl
  let h1 := neg h (eq5960 r) rfl
  h0.1 h1

theorem seed20532 (r : Model) : Yes (asgn r) (seeds 20532) :=
  moveClause r 20532 (sparseMask 0x9fd2c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5961 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20533 (r : Model) : Yes (asgn r) (seeds 20533) :=
  moveClause r 20533 (sparseMask 0x652c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5961 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.2 h1

theorem seed20534 (r : Model) : Yes (asgn r) (seeds 20534) :=
  moveClause r 20534 (sparseMask 0x6609fe2c5e2c60) (by decide +kernel) fun h =>
  let h0 := pos h (eq5961 r) rfl
  let h1 := pos h (eq5960 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq52 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20535 (r : Model) : Yes (asgn r) (seeds 20535) :=
  moveClause r 20535 (sparseMask 0x2492c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5962 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20536 (r : Model) : Yes (asgn r) (seeds 20536) :=
  moveClause r 20536 (sparseMask 0x272c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5962 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed20537 (r : Model) : Yes (asgn r) (seeds 20537) :=
  moveClause r 20537 (sparseMask 0x28024a2c62) (by decide +kernel) fun h =>
  let h0 := pos h (eq5962 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20538 (r : Model) : Yes (asgn r) (seeds 20538) :=
  moveClause r 20538 (sparseMask 0x2c612c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5963 r) rfl
  let h1 := neg h (eq5962 r) rfl
  h0.1 h1

theorem seed20539 (r : Model) : Yes (asgn r) (seeds 20539) :=
  moveClause r 20539 (sparseMask 0xb252c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5963 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20540 (r : Model) : Yes (asgn r) (seeds 20540) :=
  moveClause r 20540 (sparseMask 0x1fd2c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5963 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.2 h1

theorem seed20541 (r : Model) : Yes (asgn r) (seeds 20541) :=
  moveClause r 20541 (sparseMask 0x1fe0b262c622c64) (by decide +kernel) fun h =>
  let h0 := pos h (eq5963 r) rfl
  let h1 := pos h (eq5962 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq256 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20542 (r : Model) : Yes (asgn r) (seeds 20542) :=
  moveClause r 20542 (sparseMask 0x3572c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq5964 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed20543 (r : Model) : Yes (asgn r) (seeds 20543) :=
  moveClause r 20543 (sparseMask 0x852c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq5964 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed20544 (r : Model) : Yes (asgn r) (seeds 20544) :=
  moveClause r 20544 (sparseMask 0x8603582c66) (by decide +kernel) fun h =>
  let h0 := pos h (eq5964 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20545 (r : Model) : Yes (asgn r) (seeds 20545) :=
  moveClause r 20545 (sparseMask 0x2c652c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5965 r) rfl
  let h1 := neg h (eq5964 r) rfl
  h0.1 h1

theorem seed20546 (r : Model) : Yes (asgn r) (seeds 20546) :=
  moveClause r 20546 (sparseMask 0xb332c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5965 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20547 (r : Model) : Yes (asgn r) (seeds 20547) :=
  moveClause r 20547 (sparseMask 0x3112c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5965 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.2 h1

theorem seed20548 (r : Model) : Yes (asgn r) (seeds 20548) :=
  moveClause r 20548 (sparseMask 0x3120b342c662c68) (by decide +kernel) fun h =>
  let h0 := pos h (eq5965 r) rfl
  let h1 := pos h (eq5964 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq394 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20549 (r : Model) : Yes (asgn r) (seeds 20549) :=
  moveClause r 20549 (sparseMask 0x45f2c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq5966 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20550 (r : Model) : Yes (asgn r) (seeds 20550) :=
  moveClause r 20550 (sparseMask 0xbf2c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq5966 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed20551 (r : Model) : Yes (asgn r) (seeds 20551) :=
  moveClause r 20551 (sparseMask 0xc004602c6a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5966 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20552 (r : Model) : Yes (asgn r) (seeds 20552) :=
  moveClause r 20552 (sparseMask 0x2c692c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5967 r) rfl
  let h1 := neg h (eq5966 r) rfl
  h0.1 h1

theorem seed20553 (r : Model) : Yes (asgn r) (seeds 20553) :=
  moveClause r 20553 (sparseMask 0xb412c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5967 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20554 (r : Model) : Yes (asgn r) (seeds 20554) :=
  moveClause r 20554 (sparseMask 0x41f2c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5967 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.2 h1

theorem seed20555 (r : Model) : Yes (asgn r) (seeds 20555) :=
  moveClause r 20555 (sparseMask 0x4200b422c6a2c6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5967 r) rfl
  let h1 := pos h (eq5966 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq529 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20556 (r : Model) : Yes (asgn r) (seeds 20556) :=
  moveClause r 20556 (sparseMask 0xe52c6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5968 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.2 h1

theorem seed20557 (r : Model) : Yes (asgn r) (seeds 20557) :=
  moveClause r 20557 (sparseMask 0xe6012c2c6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5968 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20558 (r : Model) : Yes (asgn r) (seeds 20558) :=
  moveClause r 20558 (sparseMask 0x2c6d2c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5969 r) rfl
  let h1 := neg h (eq5968 r) rfl
  h0.1 h1

theorem seed20559 (r : Model) : Yes (asgn r) (seeds 20559) :=
  moveClause r 20559 (sparseMask 0xb4d2c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5969 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed20560 (r : Model) : Yes (asgn r) (seeds 20560) :=
  moveClause r 20560 (sparseMask 0x6212c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5969 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.2 h1

theorem seed20561 (r : Model) : Yes (asgn r) (seeds 20561) :=
  moveClause r 20561 (sparseMask 0x6220b4e2c6e2c70) (by decide +kernel) fun h =>
  let h0 := pos h (eq5969 r) rfl
  let h1 := pos h (eq5968 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq786 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20562 (r : Model) : Yes (asgn r) (seeds 20562) :=
  moveClause r 20562 (sparseMask 0x1572c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5970 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed20563 (r : Model) : Yes (asgn r) (seeds 20563) :=
  moveClause r 20563 (sparseMask 0xe92c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5970 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20564 (r : Model) : Yes (asgn r) (seeds 20564) :=
  moveClause r 20564 (sparseMask 0xea01582c72) (by decide +kernel) fun h =>
  let h0 := pos h (eq5970 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20565 (r : Model) : Yes (asgn r) (seeds 20565) :=
  moveClause r 20565 (sparseMask 0x2c712c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5971 r) rfl
  let h1 := neg h (eq5970 r) rfl
  h0.1 h1

theorem seed20566 (r : Model) : Yes (asgn r) (seeds 20566) :=
  moveClause r 20566 (sparseMask 0xb592c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5971 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed20567 (r : Model) : Yes (asgn r) (seeds 20567) :=
  moveClause r 20567 (sparseMask 0x6ff2c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5971 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.2 h1

theorem seed20568 (r : Model) : Yes (asgn r) (seeds 20568) :=
  moveClause r 20568 (sparseMask 0x7000b5a2c722c74) (by decide +kernel) fun h =>
  let h0 := pos h (eq5971 r) rfl
  let h1 := pos h (eq5970 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq897 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20569 (r : Model) : Yes (asgn r) (seeds 20569) :=
  moveClause r 20569 (sparseMask 0x17d2c75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5972 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed20570 (r : Model) : Yes (asgn r) (seeds 20570) :=
  moveClause r 20570 (sparseMask 0xed2c75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5972 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20571 (r : Model) : Yes (asgn r) (seeds 20571) :=
  moveClause r 20571 (sparseMask 0xee017e2c76) (by decide +kernel) fun h =>
  let h0 := pos h (eq5972 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20572 (r : Model) : Yes (asgn r) (seeds 20572) :=
  moveClause r 20572 (sparseMask 0x2c752c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5973 r) rfl
  let h1 := neg h (eq5972 r) rfl
  h0.1 h1

theorem seed20573 (r : Model) : Yes (asgn r) (seeds 20573) :=
  moveClause r 20573 (sparseMask 0xb632c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5973 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed20574 (r : Model) : Yes (asgn r) (seeds 20574) :=
  moveClause r 20574 (sparseMask 0x7c72c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5973 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.2 h1

theorem seed20575 (r : Model) : Yes (asgn r) (seeds 20575) :=
  moveClause r 20575 (sparseMask 0x7c80b642c762c78) (by decide +kernel) fun h =>
  let h0 := pos h (eq5973 r) rfl
  let h1 := pos h (eq5972 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq997 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20576 (r : Model) : Yes (asgn r) (seeds 20576) :=
  moveClause r 20576 (sparseMask 0x19d2c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5974 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed20577 (r : Model) : Yes (asgn r) (seeds 20577) :=
  moveClause r 20577 (sparseMask 0xf12c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5974 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20578 (r : Model) : Yes (asgn r) (seeds 20578) :=
  moveClause r 20578 (sparseMask 0xf2019e2c7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5974 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20579 (r : Model) : Yes (asgn r) (seeds 20579) :=
  moveClause r 20579 (sparseMask 0x2c792c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5975 r) rfl
  let h1 := neg h (eq5974 r) rfl
  h0.1 h1

theorem seed20580 (r : Model) : Yes (asgn r) (seeds 20580) :=
  moveClause r 20580 (sparseMask 0xb6b2c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5975 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed20581 (r : Model) : Yes (asgn r) (seeds 20581) :=
  moveClause r 20581 (sparseMask 0x8792c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5975 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.2 h1

theorem seed20582 (r : Model) : Yes (asgn r) (seeds 20582) :=
  moveClause r 20582 (sparseMask 0x87a0b6c2c7a2c7c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5975 r) rfl
  let h1 := pos h (eq5974 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1086 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20583 (r : Model) : Yes (asgn r) (seeds 20583) :=
  moveClause r 20583 (sparseMask 0x1b72c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5976 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed20584 (r : Model) : Yes (asgn r) (seeds 20584) :=
  moveClause r 20584 (sparseMask 0xf52c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5976 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed20585 (r : Model) : Yes (asgn r) (seeds 20585) :=
  moveClause r 20585 (sparseMask 0xf601b82c7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5976 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20586 (r : Model) : Yes (asgn r) (seeds 20586) :=
  moveClause r 20586 (sparseMask 0x2c7d2c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5977 r) rfl
  let h1 := neg h (eq5976 r) rfl
  h0.1 h1

theorem seed20587 (r : Model) : Yes (asgn r) (seeds 20587) :=
  moveClause r 20587 (sparseMask 0xb712c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5977 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed20588 (r : Model) : Yes (asgn r) (seeds 20588) :=
  moveClause r 20588 (sparseMask 0x90f2c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5977 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.2 h1

theorem seed20589 (r : Model) : Yes (asgn r) (seeds 20589) :=
  moveClause r 20589 (sparseMask 0x9100b722c7e2c80) (by decide +kernel) fun h =>
  let h0 := pos h (eq5977 r) rfl
  let h1 := pos h (eq5976 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1161 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20591 (r : Model) : Yes (asgn r) (seeds 20591) :=
  moveClause r 20591 (sparseMask 0x392c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5978 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed20592 (r : Model) : Yes (asgn r) (seeds 20592) :=
  moveClause r 20592 (sparseMask 0x2f2c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5978 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed20593 (r : Model) : Yes (asgn r) (seeds 20593) :=
  moveClause r 20593 (sparseMask 0x30003a2c82) (by decide +kernel) fun h =>
  let h0 := pos h (eq5978 r) rfl
  let h1 := pos h (eq30 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20594 (r : Model) : Yes (asgn r) (seeds 20594) :=
  moveClause r 20594 (sparseMask 0x2c812c83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5979 r) rfl
  let h1 := neg h (eq5978 r) rfl
  h0.1 h1

theorem seed20595 (r : Model) : Yes (asgn r) (seeds 20595) :=
  moveClause r 20595 (sparseMask 0x3d2c83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5979 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.1 h1

theorem seed20596 (r : Model) : Yes (asgn r) (seeds 20596) :=
  moveClause r 20596 (sparseMask 0x332c83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5979 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20597 (r : Model) : Yes (asgn r) (seeds 20597) :=
  moveClause r 20597 (sparseMask 0x34003e2c822c84) (by decide +kernel) fun h =>
  let h0 := pos h (eq5979 r) rfl
  let h1 := pos h (eq5978 r) rfl
  let h2 := pos h (eq32 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20598 (r : Model) : Yes (asgn r) (seeds 20598) :=
  moveClause r 20598 (sparseMask 0xf2c85) (by decide +kernel) fun h =>
  let h0 := neg h (eq5980 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed20599 (r : Model) : Yes (asgn r) (seeds 20599) :=
  moveClause r 20599 (sparseMask 0x92c85) (by decide +kernel) fun h =>
  let h0 := neg h (eq5980 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed20600 (r : Model) : Yes (asgn r) (seeds 20600) :=
  moveClause r 20600 (sparseMask 0xa00102c86) (by decide +kernel) fun h =>
  let h0 := pos h (eq5980 r) rfl
  let h1 := pos h (eq9 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20601 (r : Model) : Yes (asgn r) (seeds 20601) :=
  moveClause r 20601 (sparseMask 0x2c852c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5981 r) rfl
  let h1 := neg h (eq5980 r) rfl
  h0.1 h1

theorem seed20602 (r : Model) : Yes (asgn r) (seeds 20602) :=
  moveClause r 20602 (sparseMask 0x1e52c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5981 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.1 h1

theorem seed20603 (r : Model) : Yes (asgn r) (seeds 20603) :=
  moveClause r 20603 (sparseMask 0x1df2c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5981 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20604 (r : Model) : Yes (asgn r) (seeds 20604) :=
  moveClause r 20604 (sparseMask 0x1e001e62c862c88) (by decide +kernel) fun h =>
  let h0 := pos h (eq5981 r) rfl
  let h1 := pos h (eq5980 r) rfl
  let h2 := pos h (eq244 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20605 (r : Model) : Yes (asgn r) (seeds 20605) :=
  moveClause r 20605 (sparseMask 0x752c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq5982 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed20606 (r : Model) : Yes (asgn r) (seeds 20606) :=
  moveClause r 20606 (sparseMask 0x712c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq5982 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed20607 (r : Model) : Yes (asgn r) (seeds 20607) :=
  moveClause r 20607 (sparseMask 0x7200762c8a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5982 r) rfl
  let h1 := pos h (eq60 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20608 (r : Model) : Yes (asgn r) (seeds 20608) :=
  moveClause r 20608 (sparseMask 0x2c892c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5983 r) rfl
  let h1 := neg h (eq5982 r) rfl
  h0.1 h1

theorem seed20609 (r : Model) : Yes (asgn r) (seeds 20609) :=
  moveClause r 20609 (sparseMask 0x2f92c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5983 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.1 h1

theorem seed20610 (r : Model) : Yes (asgn r) (seeds 20610) :=
  moveClause r 20610 (sparseMask 0x2f32c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5983 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20611 (r : Model) : Yes (asgn r) (seeds 20611) :=
  moveClause r 20611 (sparseMask 0x2f402fa2c8a2c8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5983 r) rfl
  let h1 := pos h (eq5982 r) rfl
  let h2 := pos h (eq382 r) rfl
  let h3 := pos h (eq379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20612 (r : Model) : Yes (asgn r) (seeds 20612) :=
  moveClause r 20612 (sparseMask 0xaf2c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5984 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed20613 (r : Model) : Yes (asgn r) (seeds 20613) :=
  moveClause r 20613 (sparseMask 0xab2c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5984 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20614 (r : Model) : Yes (asgn r) (seeds 20614) :=
  moveClause r 20614 (sparseMask 0xac00b02c8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5984 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20615 (r : Model) : Yes (asgn r) (seeds 20615) :=
  moveClause r 20615 (sparseMask 0x2c8d2c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5985 r) rfl
  let h1 := neg h (eq5984 r) rfl
  h0.1 h1

theorem seed20616 (r : Model) : Yes (asgn r) (seeds 20616) :=
  moveClause r 20616 (sparseMask 0x4072c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5985 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.1 h1

theorem seed20617 (r : Model) : Yes (asgn r) (seeds 20617) :=
  moveClause r 20617 (sparseMask 0x4012c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5985 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20618 (r : Model) : Yes (asgn r) (seeds 20618) :=
  moveClause r 20618 (sparseMask 0x40204082c8e2c90) (by decide +kernel) fun h =>
  let h0 := pos h (eq5985 r) rfl
  let h1 := pos h (eq5984 r) rfl
  let h2 := pos h (eq517 r) rfl
  let h3 := pos h (eq514 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20619 (r : Model) : Yes (asgn r) (seeds 20619) :=
  moveClause r 20619 (sparseMask 0xe92c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq5986 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed20620 (r : Model) : Yes (asgn r) (seeds 20620) :=
  moveClause r 20620 (sparseMask 0xe600ea2c92) (by decide +kernel) fun h =>
  let h0 := pos h (eq5986 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20621 (r : Model) : Yes (asgn r) (seeds 20621) :=
  moveClause r 20621 (sparseMask 0x2c912c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5987 r) rfl
  let h1 := neg h (eq5986 r) rfl
  h0.1 h1

theorem seed20622 (r : Model) : Yes (asgn r) (seeds 20622) :=
  moveClause r 20622 (sparseMask 0x50f2c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5987 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.1 h1

theorem seed20623 (r : Model) : Yes (asgn r) (seeds 20623) :=
  moveClause r 20623 (sparseMask 0x5092c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5987 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed20624 (r : Model) : Yes (asgn r) (seeds 20624) :=
  moveClause r 20624 (sparseMask 0x50a05102c922c94) (by decide +kernel) fun h =>
  let h0 := pos h (eq5987 r) rfl
  let h1 := pos h (eq5986 r) rfl
  let h2 := pos h (eq649 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20625 (r : Model) : Yes (asgn r) (seeds 20625) :=
  moveClause r 20625 (sparseMask 0x14b2c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5988 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed20626 (r : Model) : Yes (asgn r) (seeds 20626) :=
  moveClause r 20626 (sparseMask 0x11f2c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5988 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.2 h1

theorem seed20627 (r : Model) : Yes (asgn r) (seeds 20627) :=
  moveClause r 20627 (sparseMask 0x120014c2c96) (by decide +kernel) fun h =>
  let h0 := pos h (eq5988 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20628 (r : Model) : Yes (asgn r) (seeds 20628) :=
  moveClause r 20628 (sparseMask 0x2c952c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5989 r) rfl
  let h1 := neg h (eq5988 r) rfl
  h0.1 h1

theorem seed20629 (r : Model) : Yes (asgn r) (seeds 20629) :=
  moveClause r 20629 (sparseMask 0x7b52c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5989 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.1 h1

theorem seed20630 (r : Model) : Yes (asgn r) (seeds 20630) :=
  moveClause r 20630 (sparseMask 0x7b12c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5989 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed20631 (r : Model) : Yes (asgn r) (seeds 20631) :=
  moveClause r 20631 (sparseMask 0x7b207b62c962c98) (by decide +kernel) fun h =>
  let h0 := pos h (eq5989 r) rfl
  let h1 := pos h (eq5988 r) rfl
  let h2 := pos h (eq988 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20632 (r : Model) : Yes (asgn r) (seeds 20632) :=
  moveClause r 20632 (sparseMask 0x14f2c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5990 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed20633 (r : Model) : Yes (asgn r) (seeds 20633) :=
  moveClause r 20633 (sparseMask 0x1232c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5990 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.2 h1

theorem seed20634 (r : Model) : Yes (asgn r) (seeds 20634) :=
  moveClause r 20634 (sparseMask 0x12401502c9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5990 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20635 (r : Model) : Yes (asgn r) (seeds 20635) :=
  moveClause r 20635 (sparseMask 0x2c992c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5991 r) rfl
  let h1 := neg h (eq5990 r) rfl
  h0.1 h1

theorem seed20636 (r : Model) : Yes (asgn r) (seeds 20636) :=
  moveClause r 20636 (sparseMask 0x8692c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5991 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.1 h1

theorem seed20637 (r : Model) : Yes (asgn r) (seeds 20637) :=
  moveClause r 20637 (sparseMask 0x8652c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5991 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed20638 (r : Model) : Yes (asgn r) (seeds 20638) :=
  moveClause r 20638 (sparseMask 0x866086a2c9a2c9c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5991 r) rfl
  let h1 := pos h (eq5990 r) rfl
  let h2 := pos h (eq1078 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20639 (r : Model) : Yes (asgn r) (seeds 20639) :=
  moveClause r 20639 (sparseMask 0x1532c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5992 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed20640 (r : Model) : Yes (asgn r) (seeds 20640) :=
  moveClause r 20640 (sparseMask 0x1272c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5992 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.2 h1

theorem seed20641 (r : Model) : Yes (asgn r) (seeds 20641) :=
  moveClause r 20641 (sparseMask 0x12801542c9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5992 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20642 (r : Model) : Yes (asgn r) (seeds 20642) :=
  moveClause r 20642 (sparseMask 0x2c9d2c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5993 r) rfl
  let h1 := neg h (eq5992 r) rfl
  h0.1 h1

theorem seed20643 (r : Model) : Yes (asgn r) (seeds 20643) :=
  moveClause r 20643 (sparseMask 0x9012c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5993 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.1 h1

theorem seed20644 (r : Model) : Yes (asgn r) (seeds 20644) :=
  moveClause r 20644 (sparseMask 0x8fd2c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5993 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed20645 (r : Model) : Yes (asgn r) (seeds 20645) :=
  moveClause r 20645 (sparseMask 0x8fe09022c9e2ca0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5993 r) rfl
  let h1 := pos h (eq5992 r) rfl
  let h2 := pos h (eq1154 r) rfl
  let h3 := pos h (eq1152 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20646 (r : Model) : Yes (asgn r) (seeds 20646) :=
  moveClause r 20646 (sparseMask 0x1572ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5994 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed20647 (r : Model) : Yes (asgn r) (seeds 20647) :=
  moveClause r 20647 (sparseMask 0x12b2ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5994 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.2 h1

theorem seed20648 (r : Model) : Yes (asgn r) (seeds 20648) :=
  moveClause r 20648 (sparseMask 0x12c01582ca2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5994 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20649 (r : Model) : Yes (asgn r) (seeds 20649) :=
  moveClause r 20649 (sparseMask 0x2ca12ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5995 r) rfl
  let h1 := neg h (eq5994 r) rfl
  h0.1 h1

theorem seed20650 (r : Model) : Yes (asgn r) (seeds 20650) :=
  moveClause r 20650 (sparseMask 0x9752ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5995 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.1 h1

theorem seed20651 (r : Model) : Yes (asgn r) (seeds 20651) :=
  moveClause r 20651 (sparseMask 0x9712ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5995 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed20652 (r : Model) : Yes (asgn r) (seeds 20652) :=
  moveClause r 20652 (sparseMask 0x97209762ca22ca4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5995 r) rfl
  let h1 := pos h (eq5994 r) rfl
  let h2 := pos h (eq1212 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20654 (r : Model) : Yes (asgn r) (seeds 20654) :=
  moveClause r 20654 (sparseMask 0x432ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5996 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed20655 (r : Model) : Yes (asgn r) (seeds 20655) :=
  moveClause r 20655 (sparseMask 0x2f2ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5996 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed20656 (r : Model) : Yes (asgn r) (seeds 20656) :=
  moveClause r 20656 (sparseMask 0x3000442ca6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5996 r) rfl
  let h1 := pos h (eq35 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20657 (r : Model) : Yes (asgn r) (seeds 20657) :=
  moveClause r 20657 (sparseMask 0x2ca52ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5997 r) rfl
  let h1 := neg h (eq5996 r) rfl
  h0.1 h1

theorem seed20658 (r : Model) : Yes (asgn r) (seeds 20658) :=
  moveClause r 20658 (sparseMask 0x472ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5997 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.1 h1

theorem seed20659 (r : Model) : Yes (asgn r) (seeds 20659) :=
  moveClause r 20659 (sparseMask 0x332ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5997 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20660 (r : Model) : Yes (asgn r) (seeds 20660) :=
  moveClause r 20660 (sparseMask 0x152ca9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5998 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed20661 (r : Model) : Yes (asgn r) (seeds 20661) :=
  moveClause r 20661 (sparseMask 0xa00162caa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5998 r) rfl
  let h1 := pos h (eq12 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20662 (r : Model) : Yes (asgn r) (seeds 20662) :=
  moveClause r 20662 (sparseMask 0x2ca92cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5999 r) rfl
  let h1 := neg h (eq5998 r) rfl
  h0.1 h1

theorem seed20663 (r : Model) : Yes (asgn r) (seeds 20663) :=
  moveClause r 20663 (sparseMask 0x1eb2cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5999 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.1 h1

theorem seed20664 (r : Model) : Yes (asgn r) (seeds 20664) :=
  moveClause r 20664 (sparseMask 0x1df2cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5999 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20665 (r : Model) : Yes (asgn r) (seeds 20665) :=
  moveClause r 20665 (sparseMask 0x712cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq6000 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed20666 (r : Model) : Yes (asgn r) (seeds 20666) :=
  moveClause r 20666 (sparseMask 0x72007a2cae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6000 r) rfl
  let h1 := pos h (eq62 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20667 (r : Model) : Yes (asgn r) (seeds 20667) :=
  moveClause r 20667 (sparseMask 0x2cad2caf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6001 r) rfl
  let h1 := neg h (eq6000 r) rfl
  h0.1 h1

theorem seed20668 (r : Model) : Yes (asgn r) (seeds 20668) :=
  moveClause r 20668 (sparseMask 0x2ff2caf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6001 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.1 h1

theorem seed20669 (r : Model) : Yes (asgn r) (seeds 20669) :=
  moveClause r 20669 (sparseMask 0x2f32caf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6001 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20670 (r : Model) : Yes (asgn r) (seeds 20670) :=
  moveClause r 20670 (sparseMask 0x2f403002cae2cb0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6001 r) rfl
  let h1 := pos h (eq6000 r) rfl
  let h2 := pos h (eq385 r) rfl
  let h3 := pos h (eq379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20671 (r : Model) : Yes (asgn r) (seeds 20671) :=
  moveClause r 20671 (sparseMask 0xac00b42cb2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6002 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20672 (r : Model) : Yes (asgn r) (seeds 20672) :=
  moveClause r 20672 (sparseMask 0x2cb12cb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6003 r) rfl
  let h1 := neg h (eq6002 r) rfl
  h0.1 h1

theorem seed20673 (r : Model) : Yes (asgn r) (seeds 20673) :=
  moveClause r 20673 (sparseMask 0x40d2cb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6003 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.1 h1

theorem seed20674 (r : Model) : Yes (asgn r) (seeds 20674) :=
  moveClause r 20674 (sparseMask 0x4012cb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6003 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20675 (r : Model) : Yes (asgn r) (seeds 20675) :=
  moveClause r 20675 (sparseMask 0xed2cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6004 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed20676 (r : Model) : Yes (asgn r) (seeds 20676) :=
  moveClause r 20676 (sparseMask 0xe52cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6004 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.2 h1

theorem seed20677 (r : Model) : Yes (asgn r) (seeds 20677) :=
  moveClause r 20677 (sparseMask 0xe600ee2cb6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6004 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20678 (r : Model) : Yes (asgn r) (seeds 20678) :=
  moveClause r 20678 (sparseMask 0x2cb52cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6005 r) rfl
  let h1 := neg h (eq6004 r) rfl
  h0.1 h1

theorem seed20679 (r : Model) : Yes (asgn r) (seeds 20679) :=
  moveClause r 20679 (sparseMask 0x5152cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6005 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.1 h1

theorem seed20680 (r : Model) : Yes (asgn r) (seeds 20680) :=
  moveClause r 20680 (sparseMask 0x5092cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6005 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed20681 (r : Model) : Yes (asgn r) (seeds 20681) :=
  moveClause r 20681 (sparseMask 0x50a05162cb62cb8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6005 r) rfl
  let h1 := pos h (eq6004 r) rfl
  let h2 := pos h (eq652 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20682 (r : Model) : Yes (asgn r) (seeds 20682) :=
  moveClause r 20682 (sparseMask 0x11c014c2cba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6006 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20683 (r : Model) : Yes (asgn r) (seeds 20683) :=
  moveClause r 20683 (sparseMask 0x2cb92cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6007 r) rfl
  let h1 := neg h (eq6006 r) rfl
  h0.1 h1

theorem seed20684 (r : Model) : Yes (asgn r) (seeds 20684) :=
  moveClause r 20684 (sparseMask 0x6ed2cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6007 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.1 h1

theorem seed20685 (r : Model) : Yes (asgn r) (seeds 20685) :=
  moveClause r 20685 (sparseMask 0x6e72cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6007 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed20686 (r : Model) : Yes (asgn r) (seeds 20686) :=
  moveClause r 20686 (sparseMask 0x1752cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6008 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20687 (r : Model) : Yes (asgn r) (seeds 20687) :=
  moveClause r 20687 (sparseMask 0x12401762cbe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6008 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20688 (r : Model) : Yes (asgn r) (seeds 20688) :=
  moveClause r 20688 (sparseMask 0x2cbd2cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6009 r) rfl
  let h1 := neg h (eq6008 r) rfl
  h0.1 h1

theorem seed20689 (r : Model) : Yes (asgn r) (seeds 20689) :=
  moveClause r 20689 (sparseMask 0x86d2cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6009 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.1 h1

theorem seed20690 (r : Model) : Yes (asgn r) (seeds 20690) :=
  moveClause r 20690 (sparseMask 0x8652cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6009 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed20691 (r : Model) : Yes (asgn r) (seeds 20691) :=
  moveClause r 20691 (sparseMask 0x866086e2cbe2cc0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6009 r) rfl
  let h1 := pos h (eq6008 r) rfl
  let h2 := pos h (eq1080 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20692 (r : Model) : Yes (asgn r) (seeds 20692) :=
  moveClause r 20692 (sparseMask 0x1272cc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6010 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.2 h1

theorem seed20693 (r : Model) : Yes (asgn r) (seeds 20693) :=
  moveClause r 20693 (sparseMask 0x128017a2cc2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6010 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20694 (r : Model) : Yes (asgn r) (seeds 20694) :=
  moveClause r 20694 (sparseMask 0x2cc12cc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6011 r) rfl
  let h1 := neg h (eq6010 r) rfl
  h0.1 h1

theorem seed20695 (r : Model) : Yes (asgn r) (seeds 20695) :=
  moveClause r 20695 (sparseMask 0x9052cc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6011 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.1 h1

theorem seed20696 (r : Model) : Yes (asgn r) (seeds 20696) :=
  moveClause r 20696 (sparseMask 0x8fd2cc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6011 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed20697 (r : Model) : Yes (asgn r) (seeds 20697) :=
  moveClause r 20697 (sparseMask 0x12c017e2cc6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6012 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20698 (r : Model) : Yes (asgn r) (seeds 20698) :=
  moveClause r 20698 (sparseMask 0x2cc52cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6013 r) rfl
  let h1 := neg h (eq6012 r) rfl
  h0.1 h1

theorem seed20699 (r : Model) : Yes (asgn r) (seeds 20699) :=
  moveClause r 20699 (sparseMask 0x9792cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6013 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.1 h1

end ElevenFiveSAT
