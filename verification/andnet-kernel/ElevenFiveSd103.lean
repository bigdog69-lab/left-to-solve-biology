import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18540 (r : Model) : Yes (asgn r) (seeds 18540) :=
  moveClause r 18540 (sparseMask 0x12b2795) (by decide +kernel) fun h =>
  let h0 := neg h (eq5346 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed18541 (r : Model) : Yes (asgn r) (seeds 18541) :=
  moveClause r 18541 (sparseMask 0x62012c2796) (by decide +kernel) fun h =>
  let h0 := pos h (eq5346 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18542 (r : Model) : Yes (asgn r) (seeds 18542) :=
  moveClause r 18542 (sparseMask 0x27952797) (by decide +kernel) fun h =>
  let h0 := neg h (eq5347 r) rfl
  let h1 := neg h (eq5346 r) rfl
  h0.1 h1

theorem seed18543 (r : Model) : Yes (asgn r) (seeds 18543) :=
  moveClause r 18543 (sparseMask 0xccb2797) (by decide +kernel) fun h =>
  let h0 := neg h (eq5347 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18544 (r : Model) : Yes (asgn r) (seeds 18544) :=
  moveClause r 18544 (sparseMask 0x9712797) (by decide +kernel) fun h =>
  let h0 := neg h (eq5347 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed18545 (r : Model) : Yes (asgn r) (seeds 18545) :=
  moveClause r 18545 (sparseMask 0x9720ccc27962798) (by decide +kernel) fun h =>
  let h0 := pos h (eq5347 r) rfl
  let h1 := pos h (eq5346 r) rfl
  let h2 := pos h (eq1639 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18547 (r : Model) : Yes (asgn r) (seeds 18547) :=
  moveClause r 18547 (sparseMask 0x32799) (by decide +kernel) fun h =>
  let h0 := neg h (eq5348 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18548 (r : Model) : Yes (asgn r) (seeds 18548) :=
  moveClause r 18548 (sparseMask 0x9e1279b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5349 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18549 (r : Model) : Yes (asgn r) (seeds 18549) :=
  moveClause r 18549 (sparseMask 0x1e5279b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5349 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed18550 (r : Model) : Yes (asgn r) (seeds 18550) :=
  moveClause r 18550 (sparseMask 0x1e609e2279a279c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5349 r) rfl
  let h1 := pos h (eq5348 r) rfl
  let h2 := pos h (eq1266 r) rfl
  let h3 := pos h (eq244 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18551 (r : Model) : Yes (asgn r) (seeds 18551) :=
  moveClause r 18551 (sparseMask 0x6d279d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5350 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18552 (r : Model) : Yes (asgn r) (seeds 18552) :=
  moveClause r 18552 (sparseMask 0xa5d279f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5351 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18553 (r : Model) : Yes (asgn r) (seeds 18553) :=
  moveClause r 18553 (sparseMask 0x2f9279f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5351 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed18554 (r : Model) : Yes (asgn r) (seeds 18554) :=
  moveClause r 18554 (sparseMask 0x2fa0a5e279e27a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5351 r) rfl
  let h1 := pos h (eq5350 r) rfl
  let h2 := pos h (eq1328 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18555 (r : Model) : Yes (asgn r) (seeds 18555) :=
  moveClause r 18555 (sparseMask 0xaf27a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5352 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed18556 (r : Model) : Yes (asgn r) (seeds 18556) :=
  moveClause r 18556 (sparseMask 0xa727a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5352 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18557 (r : Model) : Yes (asgn r) (seeds 18557) :=
  moveClause r 18557 (sparseMask 0xa800b027a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5352 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18558 (r : Model) : Yes (asgn r) (seeds 18558) :=
  moveClause r 18558 (sparseMask 0x27a127a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5353 r) rfl
  let h1 := neg h (eq5352 r) rfl
  h0.1 h1

theorem seed18559 (r : Model) : Yes (asgn r) (seeds 18559) :=
  moveClause r 18559 (sparseMask 0xac127a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5353 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18560 (r : Model) : Yes (asgn r) (seeds 18560) :=
  moveClause r 18560 (sparseMask 0x40727a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5353 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed18561 (r : Model) : Yes (asgn r) (seeds 18561) :=
  moveClause r 18561 (sparseMask 0x4080ac227a227a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5353 r) rfl
  let h1 := pos h (eq5352 r) rfl
  let h2 := pos h (eq1378 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18562 (r : Model) : Yes (asgn r) (seeds 18562) :=
  moveClause r 18562 (sparseMask 0xe927a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5354 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed18563 (r : Model) : Yes (asgn r) (seeds 18563) :=
  moveClause r 18563 (sparseMask 0xe127a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5354 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18564 (r : Model) : Yes (asgn r) (seeds 18564) :=
  moveClause r 18564 (sparseMask 0xe200ea27a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5354 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18565 (r : Model) : Yes (asgn r) (seeds 18565) :=
  moveClause r 18565 (sparseMask 0x27a527a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5355 r) rfl
  let h1 := neg h (eq5354 r) rfl
  h0.1 h1

theorem seed18566 (r : Model) : Yes (asgn r) (seeds 18566) :=
  moveClause r 18566 (sparseMask 0xb2327a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5355 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18567 (r : Model) : Yes (asgn r) (seeds 18567) :=
  moveClause r 18567 (sparseMask 0x50f27a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5355 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed18568 (r : Model) : Yes (asgn r) (seeds 18568) :=
  moveClause r 18568 (sparseMask 0x5100b2427a627a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5355 r) rfl
  let h1 := pos h (eq5354 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18569 (r : Model) : Yes (asgn r) (seeds 18569) :=
  moveClause r 18569 (sparseMask 0x11b27a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5356 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed18570 (r : Model) : Yes (asgn r) (seeds 18570) :=
  moveClause r 18570 (sparseMask 0x2f27a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5356 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18571 (r : Model) : Yes (asgn r) (seeds 18571) :=
  moveClause r 18571 (sparseMask 0x30011c27aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5356 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18572 (r : Model) : Yes (asgn r) (seeds 18572) :=
  moveClause r 18572 (sparseMask 0x27a927ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5357 r) rfl
  let h1 := neg h (eq5356 r) rfl
  h0.1 h1

theorem seed18573 (r : Model) : Yes (asgn r) (seeds 18573) :=
  moveClause r 18573 (sparseMask 0xb8127ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5357 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18574 (r : Model) : Yes (asgn r) (seeds 18574) :=
  moveClause r 18574 (sparseMask 0x60927ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5357 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed18575 (r : Model) : Yes (asgn r) (seeds 18575) :=
  moveClause r 18575 (sparseMask 0x60a0b8227aa27ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5357 r) rfl
  let h1 := pos h (eq5356 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq774 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18576 (r : Model) : Yes (asgn r) (seeds 18576) :=
  moveClause r 18576 (sparseMask 0x14b27ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5358 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed18577 (r : Model) : Yes (asgn r) (seeds 18577) :=
  moveClause r 18577 (sparseMask 0x4327ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5358 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18578 (r : Model) : Yes (asgn r) (seeds 18578) :=
  moveClause r 18578 (sparseMask 0x44014c27ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5358 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18579 (r : Model) : Yes (asgn r) (seeds 18579) :=
  moveClause r 18579 (sparseMask 0x27ad27af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5359 r) rfl
  let h1 := neg h (eq5358 r) rfl
  h0.1 h1

theorem seed18580 (r : Model) : Yes (asgn r) (seeds 18580) :=
  moveClause r 18580 (sparseMask 0xc0b27af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5359 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18581 (r : Model) : Yes (asgn r) (seeds 18581) :=
  moveClause r 18581 (sparseMask 0x7b527af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5359 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed18582 (r : Model) : Yes (asgn r) (seeds 18582) :=
  moveClause r 18582 (sparseMask 0x7b60c0c27ae27b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5359 r) rfl
  let h1 := pos h (eq5358 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18583 (r : Model) : Yes (asgn r) (seeds 18583) :=
  moveClause r 18583 (sparseMask 0x14f27b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5360 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed18584 (r : Model) : Yes (asgn r) (seeds 18584) :=
  moveClause r 18584 (sparseMask 0x4d27b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5360 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18585 (r : Model) : Yes (asgn r) (seeds 18585) :=
  moveClause r 18585 (sparseMask 0x4e015027b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5360 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18586 (r : Model) : Yes (asgn r) (seeds 18586) :=
  moveClause r 18586 (sparseMask 0x27b127b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5361 r) rfl
  let h1 := neg h (eq5360 r) rfl
  h0.1 h1

theorem seed18587 (r : Model) : Yes (asgn r) (seeds 18587) :=
  moveClause r 18587 (sparseMask 0xc4d27b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5361 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18588 (r : Model) : Yes (asgn r) (seeds 18588) :=
  moveClause r 18588 (sparseMask 0x86927b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5361 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed18589 (r : Model) : Yes (asgn r) (seeds 18589) :=
  moveClause r 18589 (sparseMask 0x86a0c4e27b227b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5361 r) rfl
  let h1 := pos h (eq5360 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18590 (r : Model) : Yes (asgn r) (seeds 18590) :=
  moveClause r 18590 (sparseMask 0x58015427b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5362 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18591 (r : Model) : Yes (asgn r) (seeds 18591) :=
  moveClause r 18591 (sparseMask 0x27b527b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5363 r) rfl
  let h1 := neg h (eq5362 r) rfl
  h0.1 h1

theorem seed18592 (r : Model) : Yes (asgn r) (seeds 18592) :=
  moveClause r 18592 (sparseMask 0xc8d27b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5363 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18593 (r : Model) : Yes (asgn r) (seeds 18593) :=
  moveClause r 18593 (sparseMask 0x90127b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5363 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed18594 (r : Model) : Yes (asgn r) (seeds 18594) :=
  moveClause r 18594 (sparseMask 0x62015827ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5364 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18595 (r : Model) : Yes (asgn r) (seeds 18595) :=
  moveClause r 18595 (sparseMask 0x27b927bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5365 r) rfl
  let h1 := neg h (eq5364 r) rfl
  h0.1 h1

theorem seed18596 (r : Model) : Yes (asgn r) (seeds 18596) :=
  moveClause r 18596 (sparseMask 0xccb27bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5365 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18597 (r : Model) : Yes (asgn r) (seeds 18597) :=
  moveClause r 18597 (sparseMask 0x97527bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5365 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed18599 (r : Model) : Yes (asgn r) (seeds 18599) :=
  moveClause r 18599 (sparseMask 0x327bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5366 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18600 (r : Model) : Yes (asgn r) (seeds 18600) :=
  moveClause r 18600 (sparseMask 0x9e127bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5367 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18601 (r : Model) : Yes (asgn r) (seeds 18601) :=
  moveClause r 18601 (sparseMask 0x1eb27bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5367 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed18602 (r : Model) : Yes (asgn r) (seeds 18602) :=
  moveClause r 18602 (sparseMask 0x1ec09e227be27c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5367 r) rfl
  let h1 := pos h (eq5366 r) rfl
  let h2 := pos h (eq1266 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18603 (r : Model) : Yes (asgn r) (seeds 18603) :=
  moveClause r 18603 (sparseMask 0x6d27c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5368 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18604 (r : Model) : Yes (asgn r) (seeds 18604) :=
  moveClause r 18604 (sparseMask 0xa5d27c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5369 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18605 (r : Model) : Yes (asgn r) (seeds 18605) :=
  moveClause r 18605 (sparseMask 0x2ff27c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5369 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed18606 (r : Model) : Yes (asgn r) (seeds 18606) :=
  moveClause r 18606 (sparseMask 0x3000a5e27c227c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5369 r) rfl
  let h1 := pos h (eq5368 r) rfl
  let h2 := pos h (eq1328 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18607 (r : Model) : Yes (asgn r) (seeds 18607) :=
  moveClause r 18607 (sparseMask 0xa727c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5370 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18608 (r : Model) : Yes (asgn r) (seeds 18608) :=
  moveClause r 18608 (sparseMask 0xa800b427c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5370 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18609 (r : Model) : Yes (asgn r) (seeds 18609) :=
  moveClause r 18609 (sparseMask 0x27c527c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5371 r) rfl
  let h1 := neg h (eq5370 r) rfl
  h0.1 h1

theorem seed18610 (r : Model) : Yes (asgn r) (seeds 18610) :=
  moveClause r 18610 (sparseMask 0xac127c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5371 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18611 (r : Model) : Yes (asgn r) (seeds 18611) :=
  moveClause r 18611 (sparseMask 0x40d27c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5371 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed18612 (r : Model) : Yes (asgn r) (seeds 18612) :=
  moveClause r 18612 (sparseMask 0x40e0ac227c627c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5371 r) rfl
  let h1 := pos h (eq5370 r) rfl
  let h2 := pos h (eq1378 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18613 (r : Model) : Yes (asgn r) (seeds 18613) :=
  moveClause r 18613 (sparseMask 0xed27c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5372 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed18614 (r : Model) : Yes (asgn r) (seeds 18614) :=
  moveClause r 18614 (sparseMask 0xe127c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5372 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18615 (r : Model) : Yes (asgn r) (seeds 18615) :=
  moveClause r 18615 (sparseMask 0xe200ee27ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5372 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18616 (r : Model) : Yes (asgn r) (seeds 18616) :=
  moveClause r 18616 (sparseMask 0x27c927cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5373 r) rfl
  let h1 := neg h (eq5372 r) rfl
  h0.1 h1

theorem seed18617 (r : Model) : Yes (asgn r) (seeds 18617) :=
  moveClause r 18617 (sparseMask 0xb2327cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5373 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18618 (r : Model) : Yes (asgn r) (seeds 18618) :=
  moveClause r 18618 (sparseMask 0x51527cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5373 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed18619 (r : Model) : Yes (asgn r) (seeds 18619) :=
  moveClause r 18619 (sparseMask 0x5160b2427ca27cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5373 r) rfl
  let h1 := pos h (eq5372 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18620 (r : Model) : Yes (asgn r) (seeds 18620) :=
  moveClause r 18620 (sparseMask 0x11f27cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5374 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed18621 (r : Model) : Yes (asgn r) (seeds 18621) :=
  moveClause r 18621 (sparseMask 0x2f27cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5374 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18622 (r : Model) : Yes (asgn r) (seeds 18622) :=
  moveClause r 18622 (sparseMask 0x30012027ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5374 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18623 (r : Model) : Yes (asgn r) (seeds 18623) :=
  moveClause r 18623 (sparseMask 0x27cd27cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5375 r) rfl
  let h1 := neg h (eq5374 r) rfl
  h0.1 h1

theorem seed18624 (r : Model) : Yes (asgn r) (seeds 18624) :=
  moveClause r 18624 (sparseMask 0xb8127cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5375 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18625 (r : Model) : Yes (asgn r) (seeds 18625) :=
  moveClause r 18625 (sparseMask 0x60f27cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5375 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed18626 (r : Model) : Yes (asgn r) (seeds 18626) :=
  moveClause r 18626 (sparseMask 0x6100b8227ce27d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5375 r) rfl
  let h1 := pos h (eq5374 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18627 (r : Model) : Yes (asgn r) (seeds 18627) :=
  moveClause r 18627 (sparseMask 0x14b27d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5376 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed18628 (r : Model) : Yes (asgn r) (seeds 18628) :=
  moveClause r 18628 (sparseMask 0x3927d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5376 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18629 (r : Model) : Yes (asgn r) (seeds 18629) :=
  moveClause r 18629 (sparseMask 0x3a014c27d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5376 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18630 (r : Model) : Yes (asgn r) (seeds 18630) :=
  moveClause r 18630 (sparseMask 0x27d127d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5377 r) rfl
  let h1 := neg h (eq5376 r) rfl
  h0.1 h1

theorem seed18631 (r : Model) : Yes (asgn r) (seeds 18631) :=
  moveClause r 18631 (sparseMask 0xbc727d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5377 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18632 (r : Model) : Yes (asgn r) (seeds 18632) :=
  moveClause r 18632 (sparseMask 0x6ed27d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5377 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed18633 (r : Model) : Yes (asgn r) (seeds 18633) :=
  moveClause r 18633 (sparseMask 0x6ee0bc827d227d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5377 r) rfl
  let h1 := pos h (eq5376 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18634 (r : Model) : Yes (asgn r) (seeds 18634) :=
  moveClause r 18634 (sparseMask 0x17527d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5378 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed18635 (r : Model) : Yes (asgn r) (seeds 18635) :=
  moveClause r 18635 (sparseMask 0x4d27d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5378 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18636 (r : Model) : Yes (asgn r) (seeds 18636) :=
  moveClause r 18636 (sparseMask 0x4e017627d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5378 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18637 (r : Model) : Yes (asgn r) (seeds 18637) :=
  moveClause r 18637 (sparseMask 0x27d527d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5379 r) rfl
  let h1 := neg h (eq5378 r) rfl
  h0.1 h1

theorem seed18638 (r : Model) : Yes (asgn r) (seeds 18638) :=
  moveClause r 18638 (sparseMask 0xc4d27d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5379 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18639 (r : Model) : Yes (asgn r) (seeds 18639) :=
  moveClause r 18639 (sparseMask 0x86d27d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5379 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed18640 (r : Model) : Yes (asgn r) (seeds 18640) :=
  moveClause r 18640 (sparseMask 0x86e0c4e27d627d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5379 r) rfl
  let h1 := pos h (eq5378 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18641 (r : Model) : Yes (asgn r) (seeds 18641) :=
  moveClause r 18641 (sparseMask 0x17927d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5380 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed18642 (r : Model) : Yes (asgn r) (seeds 18642) :=
  moveClause r 18642 (sparseMask 0x58017a27da) (by decide +kernel) fun h =>
  let h0 := pos h (eq5380 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18643 (r : Model) : Yes (asgn r) (seeds 18643) :=
  moveClause r 18643 (sparseMask 0x27d927db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5381 r) rfl
  let h1 := neg h (eq5380 r) rfl
  h0.1 h1

theorem seed18644 (r : Model) : Yes (asgn r) (seeds 18644) :=
  moveClause r 18644 (sparseMask 0xc8d27db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5381 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18645 (r : Model) : Yes (asgn r) (seeds 18645) :=
  moveClause r 18645 (sparseMask 0x90527db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5381 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed18646 (r : Model) : Yes (asgn r) (seeds 18646) :=
  moveClause r 18646 (sparseMask 0x9060c8e27da27dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5381 r) rfl
  let h1 := pos h (eq5380 r) rfl
  let h2 := pos h (eq1608 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18647 (r : Model) : Yes (asgn r) (seeds 18647) :=
  moveClause r 18647 (sparseMask 0x17d27dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5382 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed18648 (r : Model) : Yes (asgn r) (seeds 18648) :=
  moveClause r 18648 (sparseMask 0x62017e27de) (by decide +kernel) fun h =>
  let h0 := pos h (eq5382 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18649 (r : Model) : Yes (asgn r) (seeds 18649) :=
  moveClause r 18649 (sparseMask 0x27dd27df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5383 r) rfl
  let h1 := neg h (eq5382 r) rfl
  h0.1 h1

theorem seed18650 (r : Model) : Yes (asgn r) (seeds 18650) :=
  moveClause r 18650 (sparseMask 0xccb27df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5383 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18651 (r : Model) : Yes (asgn r) (seeds 18651) :=
  moveClause r 18651 (sparseMask 0x97927df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5383 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed18653 (r : Model) : Yes (asgn r) (seeds 18653) :=
  moveClause r 18653 (sparseMask 0x327e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5384 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18654 (r : Model) : Yes (asgn r) (seeds 18654) :=
  moveClause r 18654 (sparseMask 0x9e127e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5385 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18655 (r : Model) : Yes (asgn r) (seeds 18655) :=
  moveClause r 18655 (sparseMask 0x1f127e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5385 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed18656 (r : Model) : Yes (asgn r) (seeds 18656) :=
  moveClause r 18656 (sparseMask 0x1f209e227e227e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5385 r) rfl
  let h1 := pos h (eq5384 r) rfl
  let h2 := pos h (eq1266 r) rfl
  let h3 := pos h (eq250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18657 (r : Model) : Yes (asgn r) (seeds 18657) :=
  moveClause r 18657 (sparseMask 0x6d27e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5386 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18658 (r : Model) : Yes (asgn r) (seeds 18658) :=
  moveClause r 18658 (sparseMask 0xa5d27e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5387 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18659 (r : Model) : Yes (asgn r) (seeds 18659) :=
  moveClause r 18659 (sparseMask 0x30527e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5387 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed18660 (r : Model) : Yes (asgn r) (seeds 18660) :=
  moveClause r 18660 (sparseMask 0x3060a5e27e627e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5387 r) rfl
  let h1 := pos h (eq5386 r) rfl
  let h2 := pos h (eq1328 r) rfl
  let h3 := pos h (eq388 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18661 (r : Model) : Yes (asgn r) (seeds 18661) :=
  moveClause r 18661 (sparseMask 0xa727e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5388 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18662 (r : Model) : Yes (asgn r) (seeds 18662) :=
  moveClause r 18662 (sparseMask 0xa800b827ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5388 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18663 (r : Model) : Yes (asgn r) (seeds 18663) :=
  moveClause r 18663 (sparseMask 0x27e927eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5389 r) rfl
  let h1 := neg h (eq5388 r) rfl
  h0.1 h1

theorem seed18664 (r : Model) : Yes (asgn r) (seeds 18664) :=
  moveClause r 18664 (sparseMask 0xac127eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5389 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18665 (r : Model) : Yes (asgn r) (seeds 18665) :=
  moveClause r 18665 (sparseMask 0x41327eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5389 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed18666 (r : Model) : Yes (asgn r) (seeds 18666) :=
  moveClause r 18666 (sparseMask 0x4140ac227ea27ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5389 r) rfl
  let h1 := pos h (eq5388 r) rfl
  let h2 := pos h (eq1378 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18667 (r : Model) : Yes (asgn r) (seeds 18667) :=
  moveClause r 18667 (sparseMask 0xf127ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5390 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed18668 (r : Model) : Yes (asgn r) (seeds 18668) :=
  moveClause r 18668 (sparseMask 0xe127ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5390 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18669 (r : Model) : Yes (asgn r) (seeds 18669) :=
  moveClause r 18669 (sparseMask 0xe200f227ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5390 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18670 (r : Model) : Yes (asgn r) (seeds 18670) :=
  moveClause r 18670 (sparseMask 0x27ed27ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5391 r) rfl
  let h1 := neg h (eq5390 r) rfl
  h0.1 h1

theorem seed18671 (r : Model) : Yes (asgn r) (seeds 18671) :=
  moveClause r 18671 (sparseMask 0xb2327ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5391 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18672 (r : Model) : Yes (asgn r) (seeds 18672) :=
  moveClause r 18672 (sparseMask 0x51b27ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5391 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed18673 (r : Model) : Yes (asgn r) (seeds 18673) :=
  moveClause r 18673 (sparseMask 0x51c0b2427ee27f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5391 r) rfl
  let h1 := pos h (eq5390 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18674 (r : Model) : Yes (asgn r) (seeds 18674) :=
  moveClause r 18674 (sparseMask 0x12327f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5392 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed18675 (r : Model) : Yes (asgn r) (seeds 18675) :=
  moveClause r 18675 (sparseMask 0x2f27f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5392 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18676 (r : Model) : Yes (asgn r) (seeds 18676) :=
  moveClause r 18676 (sparseMask 0x30012427f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5392 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18677 (r : Model) : Yes (asgn r) (seeds 18677) :=
  moveClause r 18677 (sparseMask 0x27f127f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5393 r) rfl
  let h1 := neg h (eq5392 r) rfl
  h0.1 h1

theorem seed18678 (r : Model) : Yes (asgn r) (seeds 18678) :=
  moveClause r 18678 (sparseMask 0xb8127f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5393 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18679 (r : Model) : Yes (asgn r) (seeds 18679) :=
  moveClause r 18679 (sparseMask 0x61527f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5393 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed18680 (r : Model) : Yes (asgn r) (seeds 18680) :=
  moveClause r 18680 (sparseMask 0x6160b8227f227f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5393 r) rfl
  let h1 := pos h (eq5392 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq780 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18681 (r : Model) : Yes (asgn r) (seeds 18681) :=
  moveClause r 18681 (sparseMask 0x14f27f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5394 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed18682 (r : Model) : Yes (asgn r) (seeds 18682) :=
  moveClause r 18682 (sparseMask 0x3927f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5394 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18683 (r : Model) : Yes (asgn r) (seeds 18683) :=
  moveClause r 18683 (sparseMask 0x3a015027f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5394 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18684 (r : Model) : Yes (asgn r) (seeds 18684) :=
  moveClause r 18684 (sparseMask 0x27f527f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5395 r) rfl
  let h1 := neg h (eq5394 r) rfl
  h0.1 h1

theorem seed18685 (r : Model) : Yes (asgn r) (seeds 18685) :=
  moveClause r 18685 (sparseMask 0xbc727f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5395 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18686 (r : Model) : Yes (asgn r) (seeds 18686) :=
  moveClause r 18686 (sparseMask 0x6f327f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5395 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed18687 (r : Model) : Yes (asgn r) (seeds 18687) :=
  moveClause r 18687 (sparseMask 0x6f40bc827f627f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5395 r) rfl
  let h1 := pos h (eq5394 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18688 (r : Model) : Yes (asgn r) (seeds 18688) :=
  moveClause r 18688 (sparseMask 0x17527f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5396 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed18689 (r : Model) : Yes (asgn r) (seeds 18689) :=
  moveClause r 18689 (sparseMask 0x4327f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5396 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18690 (r : Model) : Yes (asgn r) (seeds 18690) :=
  moveClause r 18690 (sparseMask 0x44017627fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5396 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18691 (r : Model) : Yes (asgn r) (seeds 18691) :=
  moveClause r 18691 (sparseMask 0x27f927fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5397 r) rfl
  let h1 := neg h (eq5396 r) rfl
  h0.1 h1

theorem seed18692 (r : Model) : Yes (asgn r) (seeds 18692) :=
  moveClause r 18692 (sparseMask 0xc0b27fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5397 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18693 (r : Model) : Yes (asgn r) (seeds 18693) :=
  moveClause r 18693 (sparseMask 0x7bb27fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5397 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed18694 (r : Model) : Yes (asgn r) (seeds 18694) :=
  moveClause r 18694 (sparseMask 0x7bc0c0c27fa27fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5397 r) rfl
  let h1 := pos h (eq5396 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18695 (r : Model) : Yes (asgn r) (seeds 18695) :=
  moveClause r 18695 (sparseMask 0x58019a27fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5398 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18696 (r : Model) : Yes (asgn r) (seeds 18696) :=
  moveClause r 18696 (sparseMask 0x27fd27ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5399 r) rfl
  let h1 := neg h (eq5398 r) rfl
  h0.1 h1

theorem seed18697 (r : Model) : Yes (asgn r) (seeds 18697) :=
  moveClause r 18697 (sparseMask 0xc8d27ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5399 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18698 (r : Model) : Yes (asgn r) (seeds 18698) :=
  moveClause r 18698 (sparseMask 0x90927ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5399 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed18699 (r : Model) : Yes (asgn r) (seeds 18699) :=
  moveClause r 18699 (sparseMask 0x19d2801) (by decide +kernel) fun h =>
  let h0 := neg h (eq5400 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed18700 (r : Model) : Yes (asgn r) (seeds 18700) :=
  moveClause r 18700 (sparseMask 0x62019e2802) (by decide +kernel) fun h =>
  let h0 := pos h (eq5400 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18701 (r : Model) : Yes (asgn r) (seeds 18701) :=
  moveClause r 18701 (sparseMask 0x28012803) (by decide +kernel) fun h =>
  let h0 := neg h (eq5401 r) rfl
  let h1 := neg h (eq5400 r) rfl
  h0.1 h1

theorem seed18702 (r : Model) : Yes (asgn r) (seeds 18702) :=
  moveClause r 18702 (sparseMask 0xccb2803) (by decide +kernel) fun h =>
  let h0 := neg h (eq5401 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18703 (r : Model) : Yes (asgn r) (seeds 18703) :=
  moveClause r 18703 (sparseMask 0x97d2803) (by decide +kernel) fun h =>
  let h0 := neg h (eq5401 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed18705 (r : Model) : Yes (asgn r) (seeds 18705) :=
  moveClause r 18705 (sparseMask 0x9e12805) (by decide +kernel) fun h =>
  let h0 := neg h (eq5403 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18706 (r : Model) : Yes (asgn r) (seeds 18706) :=
  moveClause r 18706 (sparseMask 0x1f72805) (by decide +kernel) fun h =>
  let h0 := neg h (eq5403 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.2 h1

theorem seed18707 (r : Model) : Yes (asgn r) (seeds 18707) :=
  moveClause r 18707 (sparseMask 0x6d2807) (by decide +kernel) fun h =>
  let h0 := neg h (eq5404 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18708 (r : Model) : Yes (asgn r) (seeds 18708) :=
  moveClause r 18708 (sparseMask 0xa5d2809) (by decide +kernel) fun h =>
  let h0 := neg h (eq5405 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18709 (r : Model) : Yes (asgn r) (seeds 18709) :=
  moveClause r 18709 (sparseMask 0x30b2809) (by decide +kernel) fun h =>
  let h0 := neg h (eq5405 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.2 h1

theorem seed18710 (r : Model) : Yes (asgn r) (seeds 18710) :=
  moveClause r 18710 (sparseMask 0x30c0a5e2808280a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5405 r) rfl
  let h1 := pos h (eq5404 r) rfl
  let h2 := pos h (eq1328 r) rfl
  let h3 := pos h (eq391 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18711 (r : Model) : Yes (asgn r) (seeds 18711) :=
  moveClause r 18711 (sparseMask 0xa7280b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5406 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18712 (r : Model) : Yes (asgn r) (seeds 18712) :=
  moveClause r 18712 (sparseMask 0xa800bc280c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5406 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18713 (r : Model) : Yes (asgn r) (seeds 18713) :=
  moveClause r 18713 (sparseMask 0x280b280d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5407 r) rfl
  let h1 := neg h (eq5406 r) rfl
  h0.1 h1

theorem seed18714 (r : Model) : Yes (asgn r) (seeds 18714) :=
  moveClause r 18714 (sparseMask 0xac1280d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5407 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18715 (r : Model) : Yes (asgn r) (seeds 18715) :=
  moveClause r 18715 (sparseMask 0x419280d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5407 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.2 h1

theorem seed18716 (r : Model) : Yes (asgn r) (seeds 18716) :=
  moveClause r 18716 (sparseMask 0x41a0ac2280c280e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5407 r) rfl
  let h1 := pos h (eq5406 r) rfl
  let h2 := pos h (eq1378 r) rfl
  let h3 := pos h (eq526 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18717 (r : Model) : Yes (asgn r) (seeds 18717) :=
  moveClause r 18717 (sparseMask 0xf5280f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5408 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed18718 (r : Model) : Yes (asgn r) (seeds 18718) :=
  moveClause r 18718 (sparseMask 0xe1280f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5408 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18719 (r : Model) : Yes (asgn r) (seeds 18719) :=
  moveClause r 18719 (sparseMask 0xe200f62810) (by decide +kernel) fun h =>
  let h0 := pos h (eq5408 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
