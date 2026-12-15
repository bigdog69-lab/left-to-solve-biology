import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed540 (r : Model) : Yes (asgn r) (seeds 540) :=
  moveClause r 540 (sparseMask 0xbc0233) (by decide +kernel) fun h =>
  let h0 := neg h (eq283 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed541 (r : Model) : Yes (asgn r) (seeds 541) :=
  moveClause r 541 (sparseMask 0x5500bb0234) (by decide +kernel) fun h =>
  let h0 := pos h (eq283 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed542 (r : Model) : Yes (asgn r) (seeds 542) :=
  moveClause r 542 (sparseMask 0x600235) (by decide +kernel) fun h =>
  let h0 := neg h (eq284 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed543 (r : Model) : Yes (asgn r) (seeds 543) :=
  moveClause r 543 (sparseMask 0xc00235) (by decide +kernel) fun h =>
  let h0 := neg h (eq284 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed544 (r : Model) : Yes (asgn r) (seeds 544) :=
  moveClause r 544 (sparseMask 0x5f00bf0236) (by decide +kernel) fun h =>
  let h0 := pos h (eq284 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed545 (r : Model) : Yes (asgn r) (seeds 545) :=
  moveClause r 545 (sparseMask 0x2350237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq284 r) rfl
  h0.1 h1

theorem seed546 (r : Model) : Yes (asgn r) (seeds 546) :=
  moveClause r 546 (sparseMask 0x2330237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq283 r) rfl
  h0.2.1 h1

theorem seed547 (r : Model) : Yes (asgn r) (seeds 547) :=
  moveClause r 547 (sparseMask 0x2310237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq282 r) rfl
  h0.2.2.1 h1

theorem seed548 (r : Model) : Yes (asgn r) (seeds 548) :=
  moveClause r 548 (sparseMask 0x22f0237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq281 r) rfl
  h0.2.2.2.1 h1

theorem seed549 (r : Model) : Yes (asgn r) (seeds 549) :=
  moveClause r 549 (sparseMask 0x22d0237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq280 r) rfl
  h0.2.2.2.2.1 h1

theorem seed550 (r : Model) : Yes (asgn r) (seeds 550) :=
  moveClause r 550 (sparseMask 0x22b0237) (by decide +kernel) fun h =>
  let h0 := neg h (eq285 r) rfl
  let h1 := neg h (eq279 r) rfl
  h0.2.2.2.2.2 h1

theorem seed551 (r : Model) : Yes (asgn r) (seeds 551) :=
  moveClause r 551 (sparseMask 0x22c022e02300232023402360238) (by decide +kernel) fun h =>
  let h0 := pos h (eq285 r) rfl
  let h1 := pos h (eq284 r) rfl
  let h2 := pos h (eq283 r) rfl
  let h3 := pos h (eq282 r) rfl
  let h4 := pos h (eq281 r) rfl
  let h5 := pos h (eq280 r) rfl
  let h6 := pos h (eq279 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed552 (r : Model) : Yes (asgn r) (seeds 552) :=
  moveClause r 552 (sparseMask 0x2250238) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := pos h (eq285 r) rfl
  h1 ⟨(fun x : q284 r => r.q.forward 1 3 10 h0 x.1 (swap r 3 10 x.2)),(fun x : q283 r => r.q.forward 1 3 9 h0 x.1 (swap r 3 9 x.2)),(fun x : q282 r => r.q.forward 1 3 8 h0 x.1 (swap r 3 8 x.2)),(fun x : q281 r => r.q.forward 1 3 7 h0 x.1 (swap r 3 7 x.2)),(fun x : q280 r => r.q.forward 1 3 6 h0 x.1 (swap r 3 6 x.2)),(fun x : q279 r => r.q.forward 1 3 5 h0 x.1 (swap r 3 5 x.2))⟩

theorem seed553 (r : Model) : Yes (asgn r) (seeds 553) :=
  moveClause r 553 (sparseMask 0xc60239) (by decide +kernel) fun h =>
  let h0 := neg h (eq286 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed554 (r : Model) : Yes (asgn r) (seeds 554) :=
  moveClause r 554 (sparseMask 0x1e00239) (by decide +kernel) fun h =>
  let h0 := neg h (eq286 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.2

theorem seed555 (r : Model) : Yes (asgn r) (seeds 555) :=
  moveClause r 555 (sparseMask 0xc501df023a) (by decide +kernel) fun h =>
  let h0 := pos h (eq286 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq241 r) rfl
  h0 ⟨h1,h2⟩

theorem seed556 (r : Model) : Yes (asgn r) (seeds 556) :=
  moveClause r 556 (sparseMask 0xca023b) (by decide +kernel) fun h =>
  let h0 := neg h (eq287 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed557 (r : Model) : Yes (asgn r) (seeds 557) :=
  moveClause r 557 (sparseMask 0x1e6023b) (by decide +kernel) fun h =>
  let h0 := neg h (eq287 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.2

theorem seed558 (r : Model) : Yes (asgn r) (seeds 558) :=
  moveClause r 558 (sparseMask 0xc901e5023c) (by decide +kernel) fun h =>
  let h0 := pos h (eq287 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq244 r) rfl
  h0 ⟨h1,h2⟩

theorem seed559 (r : Model) : Yes (asgn r) (seeds 559) :=
  moveClause r 559 (sparseMask 0xce023d) (by decide +kernel) fun h =>
  let h0 := neg h (eq288 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed560 (r : Model) : Yes (asgn r) (seeds 560) :=
  moveClause r 560 (sparseMask 0x1ec023d) (by decide +kernel) fun h =>
  let h0 := neg h (eq288 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed561 (r : Model) : Yes (asgn r) (seeds 561) :=
  moveClause r 561 (sparseMask 0xcd01eb023e) (by decide +kernel) fun h =>
  let h0 := pos h (eq288 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed562 (r : Model) : Yes (asgn r) (seeds 562) :=
  moveClause r 562 (sparseMask 0xd2023f) (by decide +kernel) fun h =>
  let h0 := neg h (eq289 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed563 (r : Model) : Yes (asgn r) (seeds 563) :=
  moveClause r 563 (sparseMask 0x1f2023f) (by decide +kernel) fun h =>
  let h0 := neg h (eq289 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed564 (r : Model) : Yes (asgn r) (seeds 564) :=
  moveClause r 564 (sparseMask 0xd101f10240) (by decide +kernel) fun h =>
  let h0 := pos h (eq289 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed565 (r : Model) : Yes (asgn r) (seeds 565) :=
  moveClause r 565 (sparseMask 0xd60241) (by decide +kernel) fun h =>
  let h0 := neg h (eq290 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed566 (r : Model) : Yes (asgn r) (seeds 566) :=
  moveClause r 566 (sparseMask 0x1f80241) (by decide +kernel) fun h =>
  let h0 := neg h (eq290 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed567 (r : Model) : Yes (asgn r) (seeds 567) :=
  moveClause r 567 (sparseMask 0xd501f70242) (by decide +kernel) fun h =>
  let h0 := pos h (eq290 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed568 (r : Model) : Yes (asgn r) (seeds 568) :=
  moveClause r 568 (sparseMask 0xda0243) (by decide +kernel) fun h =>
  let h0 := neg h (eq291 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed569 (r : Model) : Yes (asgn r) (seeds 569) :=
  moveClause r 569 (sparseMask 0x1fe0243) (by decide +kernel) fun h =>
  let h0 := neg h (eq291 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed570 (r : Model) : Yes (asgn r) (seeds 570) :=
  moveClause r 570 (sparseMask 0xd901fd0244) (by decide +kernel) fun h =>
  let h0 := pos h (eq291 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed571 (r : Model) : Yes (asgn r) (seeds 571) :=
  moveClause r 571 (sparseMask 0x2430245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq291 r) rfl
  h0.1 h1

theorem seed572 (r : Model) : Yes (asgn r) (seeds 572) :=
  moveClause r 572 (sparseMask 0x2410245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq290 r) rfl
  h0.2.1 h1

theorem seed573 (r : Model) : Yes (asgn r) (seeds 573) :=
  moveClause r 573 (sparseMask 0x23f0245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq289 r) rfl
  h0.2.2.1 h1

theorem seed574 (r : Model) : Yes (asgn r) (seeds 574) :=
  moveClause r 574 (sparseMask 0x23d0245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq288 r) rfl
  h0.2.2.2.1 h1

theorem seed575 (r : Model) : Yes (asgn r) (seeds 575) :=
  moveClause r 575 (sparseMask 0x23b0245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq287 r) rfl
  h0.2.2.2.2.1 h1

theorem seed576 (r : Model) : Yes (asgn r) (seeds 576) :=
  moveClause r 576 (sparseMask 0x2390245) (by decide +kernel) fun h =>
  let h0 := neg h (eq292 r) rfl
  let h1 := neg h (eq286 r) rfl
  h0.2.2.2.2.2 h1

theorem seed577 (r : Model) : Yes (asgn r) (seeds 577) :=
  moveClause r 577 (sparseMask 0x23a023c023e0240024202440246) (by decide +kernel) fun h =>
  let h0 := pos h (eq292 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq288 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed578 (r : Model) : Yes (asgn r) (seeds 578) :=
  moveClause r 578 (sparseMask 0x2250246) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := pos h (eq292 r) rfl
  h1 ⟨(fun x : q291 r => r.q.back 1 3 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q290 r => r.q.back 1 3 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q289 r => r.q.back 1 3 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q288 r => r.q.back 1 3 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q287 r => r.q.back 1 3 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q286 r => r.q.back 1 3 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩)⟩

theorem seed579 (r : Model) : Yes (asgn r) (seeds 579) :=
  moveClause r 579 (sparseMask 0x247024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 ((r.q.sub 1 4 h0))

theorem seed580 (r : Model) : Yes (asgn r) (seeds 580) :=
  moveClause r 580 (sparseMask 0x247024b) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq295 r) rfl
  r.q.asymm 1 4 h0 h1

theorem seed581 (r : Model) : Yes (asgn r) (seeds 581) :=
  moveClause r 581 (sparseMask 0x2e024d) (by decide +kernel) fun h =>
  let h0 := neg h (eq296 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed582 (r : Model) : Yes (asgn r) (seeds 582) :=
  moveClause r 582 (sparseMask 0xe6024d) (by decide +kernel) fun h =>
  let h0 := neg h (eq296 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed583 (r : Model) : Yes (asgn r) (seeds 583) :=
  moveClause r 583 (sparseMask 0x2d00e5024e) (by decide +kernel) fun h =>
  let h0 := pos h (eq296 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed584 (r : Model) : Yes (asgn r) (seeds 584) :=
  moveClause r 584 (sparseMask 0x38024f) (by decide +kernel) fun h =>
  let h0 := neg h (eq297 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed585 (r : Model) : Yes (asgn r) (seeds 585) :=
  moveClause r 585 (sparseMask 0xea024f) (by decide +kernel) fun h =>
  let h0 := neg h (eq297 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed586 (r : Model) : Yes (asgn r) (seeds 586) :=
  moveClause r 586 (sparseMask 0x3700e90250) (by decide +kernel) fun h =>
  let h0 := pos h (eq297 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed587 (r : Model) : Yes (asgn r) (seeds 587) :=
  moveClause r 587 (sparseMask 0x420251) (by decide +kernel) fun h =>
  let h0 := neg h (eq298 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed588 (r : Model) : Yes (asgn r) (seeds 588) :=
  moveClause r 588 (sparseMask 0xee0251) (by decide +kernel) fun h =>
  let h0 := neg h (eq298 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed589 (r : Model) : Yes (asgn r) (seeds 589) :=
  moveClause r 589 (sparseMask 0x4100ed0252) (by decide +kernel) fun h =>
  let h0 := pos h (eq298 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed590 (r : Model) : Yes (asgn r) (seeds 590) :=
  moveClause r 590 (sparseMask 0x4c0253) (by decide +kernel) fun h =>
  let h0 := neg h (eq299 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed591 (r : Model) : Yes (asgn r) (seeds 591) :=
  moveClause r 591 (sparseMask 0xf20253) (by decide +kernel) fun h =>
  let h0 := neg h (eq299 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed592 (r : Model) : Yes (asgn r) (seeds 592) :=
  moveClause r 592 (sparseMask 0x4b00f10254) (by decide +kernel) fun h =>
  let h0 := pos h (eq299 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed593 (r : Model) : Yes (asgn r) (seeds 593) :=
  moveClause r 593 (sparseMask 0x560255) (by decide +kernel) fun h =>
  let h0 := neg h (eq300 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed594 (r : Model) : Yes (asgn r) (seeds 594) :=
  moveClause r 594 (sparseMask 0xf60255) (by decide +kernel) fun h =>
  let h0 := neg h (eq300 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed595 (r : Model) : Yes (asgn r) (seeds 595) :=
  moveClause r 595 (sparseMask 0x5500f50256) (by decide +kernel) fun h =>
  let h0 := pos h (eq300 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed596 (r : Model) : Yes (asgn r) (seeds 596) :=
  moveClause r 596 (sparseMask 0x600257) (by decide +kernel) fun h =>
  let h0 := neg h (eq301 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed597 (r : Model) : Yes (asgn r) (seeds 597) :=
  moveClause r 597 (sparseMask 0xfa0257) (by decide +kernel) fun h =>
  let h0 := neg h (eq301 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed598 (r : Model) : Yes (asgn r) (seeds 598) :=
  moveClause r 598 (sparseMask 0x5f00f90258) (by decide +kernel) fun h =>
  let h0 := pos h (eq301 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed599 (r : Model) : Yes (asgn r) (seeds 599) :=
  moveClause r 599 (sparseMask 0x2570259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq301 r) rfl
  h0.1 h1

theorem seed600 (r : Model) : Yes (asgn r) (seeds 600) :=
  moveClause r 600 (sparseMask 0x2550259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq300 r) rfl
  h0.2.1 h1

theorem seed601 (r : Model) : Yes (asgn r) (seeds 601) :=
  moveClause r 601 (sparseMask 0x2530259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq299 r) rfl
  h0.2.2.1 h1

theorem seed602 (r : Model) : Yes (asgn r) (seeds 602) :=
  moveClause r 602 (sparseMask 0x2510259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq298 r) rfl
  h0.2.2.2.1 h1

theorem seed603 (r : Model) : Yes (asgn r) (seeds 603) :=
  moveClause r 603 (sparseMask 0x24f0259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq297 r) rfl
  h0.2.2.2.2.1 h1

theorem seed604 (r : Model) : Yes (asgn r) (seeds 604) :=
  moveClause r 604 (sparseMask 0x24d0259) (by decide +kernel) fun h =>
  let h0 := neg h (eq302 r) rfl
  let h1 := neg h (eq296 r) rfl
  h0.2.2.2.2.2 h1

theorem seed605 (r : Model) : Yes (asgn r) (seeds 605) :=
  moveClause r 605 (sparseMask 0x24e02500252025402560258025a) (by decide +kernel) fun h =>
  let h0 := pos h (eq302 r) rfl
  let h1 := pos h (eq301 r) rfl
  let h2 := pos h (eq300 r) rfl
  let h3 := pos h (eq299 r) rfl
  let h4 := pos h (eq298 r) rfl
  let h5 := pos h (eq297 r) rfl
  let h6 := pos h (eq296 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed606 (r : Model) : Yes (asgn r) (seeds 606) :=
  moveClause r 606 (sparseMask 0x247025a) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := pos h (eq302 r) rfl
  h1 ⟨(fun x : q301 r => r.q.forward 1 4 10 h0 x.1 (swap r 4 10 x.2)),(fun x : q300 r => r.q.forward 1 4 9 h0 x.1 (swap r 4 9 x.2)),(fun x : q299 r => r.q.forward 1 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q298 r => r.q.forward 1 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q297 r => r.q.forward 1 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q296 r => r.q.forward 1 4 5 h0 x.1 (swap r 4 5 x.2))⟩

theorem seed607 (r : Model) : Yes (asgn r) (seeds 607) :=
  moveClause r 607 (sparseMask 0x100025b) (by decide +kernel) fun h =>
  let h0 := neg h (eq303 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed608 (r : Model) : Yes (asgn r) (seeds 608) :=
  moveClause r 608 (sparseMask 0x1e0025b) (by decide +kernel) fun h =>
  let h0 := neg h (eq303 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.2

theorem seed609 (r : Model) : Yes (asgn r) (seeds 609) :=
  moveClause r 609 (sparseMask 0xff01df025c) (by decide +kernel) fun h =>
  let h0 := pos h (eq303 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq241 r) rfl
  h0 ⟨h1,h2⟩

theorem seed610 (r : Model) : Yes (asgn r) (seeds 610) :=
  moveClause r 610 (sparseMask 0x104025d) (by decide +kernel) fun h =>
  let h0 := neg h (eq304 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed611 (r : Model) : Yes (asgn r) (seeds 611) :=
  moveClause r 611 (sparseMask 0x1e6025d) (by decide +kernel) fun h =>
  let h0 := neg h (eq304 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.2

theorem seed612 (r : Model) : Yes (asgn r) (seeds 612) :=
  moveClause r 612 (sparseMask 0x10301e5025e) (by decide +kernel) fun h =>
  let h0 := pos h (eq304 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq244 r) rfl
  h0 ⟨h1,h2⟩

theorem seed613 (r : Model) : Yes (asgn r) (seeds 613) :=
  moveClause r 613 (sparseMask 0x108025f) (by decide +kernel) fun h =>
  let h0 := neg h (eq305 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed614 (r : Model) : Yes (asgn r) (seeds 614) :=
  moveClause r 614 (sparseMask 0x1ec025f) (by decide +kernel) fun h =>
  let h0 := neg h (eq305 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed615 (r : Model) : Yes (asgn r) (seeds 615) :=
  moveClause r 615 (sparseMask 0x10701eb0260) (by decide +kernel) fun h =>
  let h0 := pos h (eq305 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed616 (r : Model) : Yes (asgn r) (seeds 616) :=
  moveClause r 616 (sparseMask 0x10c0261) (by decide +kernel) fun h =>
  let h0 := neg h (eq306 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed617 (r : Model) : Yes (asgn r) (seeds 617) :=
  moveClause r 617 (sparseMask 0x1f20261) (by decide +kernel) fun h =>
  let h0 := neg h (eq306 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed618 (r : Model) : Yes (asgn r) (seeds 618) :=
  moveClause r 618 (sparseMask 0x10b01f10262) (by decide +kernel) fun h =>
  let h0 := pos h (eq306 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed619 (r : Model) : Yes (asgn r) (seeds 619) :=
  moveClause r 619 (sparseMask 0x1100263) (by decide +kernel) fun h =>
  let h0 := neg h (eq307 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed620 (r : Model) : Yes (asgn r) (seeds 620) :=
  moveClause r 620 (sparseMask 0x1f80263) (by decide +kernel) fun h =>
  let h0 := neg h (eq307 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed621 (r : Model) : Yes (asgn r) (seeds 621) :=
  moveClause r 621 (sparseMask 0x10f01f70264) (by decide +kernel) fun h =>
  let h0 := pos h (eq307 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed622 (r : Model) : Yes (asgn r) (seeds 622) :=
  moveClause r 622 (sparseMask 0x1140265) (by decide +kernel) fun h =>
  let h0 := neg h (eq308 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed623 (r : Model) : Yes (asgn r) (seeds 623) :=
  moveClause r 623 (sparseMask 0x1fe0265) (by decide +kernel) fun h =>
  let h0 := neg h (eq308 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed624 (r : Model) : Yes (asgn r) (seeds 624) :=
  moveClause r 624 (sparseMask 0x11301fd0266) (by decide +kernel) fun h =>
  let h0 := pos h (eq308 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed625 (r : Model) : Yes (asgn r) (seeds 625) :=
  moveClause r 625 (sparseMask 0x2650267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq308 r) rfl
  h0.1 h1

theorem seed626 (r : Model) : Yes (asgn r) (seeds 626) :=
  moveClause r 626 (sparseMask 0x2630267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq307 r) rfl
  h0.2.1 h1

theorem seed627 (r : Model) : Yes (asgn r) (seeds 627) :=
  moveClause r 627 (sparseMask 0x2610267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq306 r) rfl
  h0.2.2.1 h1

theorem seed628 (r : Model) : Yes (asgn r) (seeds 628) :=
  moveClause r 628 (sparseMask 0x25f0267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq305 r) rfl
  h0.2.2.2.1 h1

theorem seed629 (r : Model) : Yes (asgn r) (seeds 629) :=
  moveClause r 629 (sparseMask 0x25d0267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq304 r) rfl
  h0.2.2.2.2.1 h1

theorem seed630 (r : Model) : Yes (asgn r) (seeds 630) :=
  moveClause r 630 (sparseMask 0x25b0267) (by decide +kernel) fun h =>
  let h0 := neg h (eq309 r) rfl
  let h1 := neg h (eq303 r) rfl
  h0.2.2.2.2.2 h1

theorem seed631 (r : Model) : Yes (asgn r) (seeds 631) :=
  moveClause r 631 (sparseMask 0x25c025e02600262026402660268) (by decide +kernel) fun h =>
  let h0 := pos h (eq309 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq305 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed632 (r : Model) : Yes (asgn r) (seeds 632) :=
  moveClause r 632 (sparseMask 0x2470268) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := pos h (eq309 r) rfl
  h1 ⟨(fun x : q308 r => r.q.back 1 4 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q307 r => r.q.back 1 4 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q306 r => r.q.back 1 4 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q305 r => r.q.back 1 4 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q304 r => r.q.back 1 4 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q303 r => r.q.back 1 4 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩)⟩

theorem seed633 (r : Model) : Yes (asgn r) (seeds 633) :=
  moveClause r 633 (sparseMask 0xa01dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 ((r.q.sub 1 5 h0))

theorem seed634 (r : Model) : Yes (asgn r) (seeds 634) :=
  moveClause r 634 (sparseMask 0x1dd0269) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq310 r) rfl
  r.q.asymm 1 5 h0 h1

theorem seed635 (r : Model) : Yes (asgn r) (seeds 635) :=
  moveClause r 635 (sparseMask 0x38026b) (by decide +kernel) fun h =>
  let h0 := neg h (eq311 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed636 (r : Model) : Yes (asgn r) (seeds 636) :=
  moveClause r 636 (sparseMask 0x11c026b) (by decide +kernel) fun h =>
  let h0 := neg h (eq311 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed637 (r : Model) : Yes (asgn r) (seeds 637) :=
  moveClause r 637 (sparseMask 0x37011b026c) (by decide +kernel) fun h =>
  let h0 := pos h (eq311 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed638 (r : Model) : Yes (asgn r) (seeds 638) :=
  moveClause r 638 (sparseMask 0x42026d) (by decide +kernel) fun h =>
  let h0 := neg h (eq312 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed639 (r : Model) : Yes (asgn r) (seeds 639) :=
  moveClause r 639 (sparseMask 0x120026d) (by decide +kernel) fun h =>
  let h0 := neg h (eq312 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed640 (r : Model) : Yes (asgn r) (seeds 640) :=
  moveClause r 640 (sparseMask 0x41011f026e) (by decide +kernel) fun h =>
  let h0 := pos h (eq312 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed641 (r : Model) : Yes (asgn r) (seeds 641) :=
  moveClause r 641 (sparseMask 0x4c026f) (by decide +kernel) fun h =>
  let h0 := neg h (eq313 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed642 (r : Model) : Yes (asgn r) (seeds 642) :=
  moveClause r 642 (sparseMask 0x124026f) (by decide +kernel) fun h =>
  let h0 := neg h (eq313 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed643 (r : Model) : Yes (asgn r) (seeds 643) :=
  moveClause r 643 (sparseMask 0x4b01230270) (by decide +kernel) fun h =>
  let h0 := pos h (eq313 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed644 (r : Model) : Yes (asgn r) (seeds 644) :=
  moveClause r 644 (sparseMask 0x560271) (by decide +kernel) fun h =>
  let h0 := neg h (eq314 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed645 (r : Model) : Yes (asgn r) (seeds 645) :=
  moveClause r 645 (sparseMask 0x1280271) (by decide +kernel) fun h =>
  let h0 := neg h (eq314 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed646 (r : Model) : Yes (asgn r) (seeds 646) :=
  moveClause r 646 (sparseMask 0x5501270272) (by decide +kernel) fun h =>
  let h0 := pos h (eq314 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed647 (r : Model) : Yes (asgn r) (seeds 647) :=
  moveClause r 647 (sparseMask 0x600273) (by decide +kernel) fun h =>
  let h0 := neg h (eq315 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed648 (r : Model) : Yes (asgn r) (seeds 648) :=
  moveClause r 648 (sparseMask 0x12c0273) (by decide +kernel) fun h =>
  let h0 := neg h (eq315 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed649 (r : Model) : Yes (asgn r) (seeds 649) :=
  moveClause r 649 (sparseMask 0x5f012b0274) (by decide +kernel) fun h =>
  let h0 := pos h (eq315 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed650 (r : Model) : Yes (asgn r) (seeds 650) :=
  moveClause r 650 (sparseMask 0x2730275) (by decide +kernel) fun h =>
  let h0 := neg h (eq316 r) rfl
  let h1 := neg h (eq315 r) rfl
  h0.1 h1

theorem seed651 (r : Model) : Yes (asgn r) (seeds 651) :=
  moveClause r 651 (sparseMask 0x2710275) (by decide +kernel) fun h =>
  let h0 := neg h (eq316 r) rfl
  let h1 := neg h (eq314 r) rfl
  h0.2.1 h1

theorem seed652 (r : Model) : Yes (asgn r) (seeds 652) :=
  moveClause r 652 (sparseMask 0x26f0275) (by decide +kernel) fun h =>
  let h0 := neg h (eq316 r) rfl
  let h1 := neg h (eq313 r) rfl
  h0.2.2.1 h1

theorem seed653 (r : Model) : Yes (asgn r) (seeds 653) :=
  moveClause r 653 (sparseMask 0x26d0275) (by decide +kernel) fun h =>
  let h0 := neg h (eq316 r) rfl
  let h1 := neg h (eq312 r) rfl
  h0.2.2.2.1 h1

theorem seed654 (r : Model) : Yes (asgn r) (seeds 654) :=
  moveClause r 654 (sparseMask 0x26b0275) (by decide +kernel) fun h =>
  let h0 := neg h (eq316 r) rfl
  let h1 := neg h (eq311 r) rfl
  h0.2.2.2.2 h1

theorem seed655 (r : Model) : Yes (asgn r) (seeds 655) :=
  moveClause r 655 (sparseMask 0x26c026e0270027202740276) (by decide +kernel) fun h =>
  let h0 := pos h (eq316 r) rfl
  let h1 := pos h (eq315 r) rfl
  let h2 := pos h (eq314 r) rfl
  let h3 := pos h (eq313 r) rfl
  let h4 := pos h (eq312 r) rfl
  let h5 := pos h (eq311 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed656 (r : Model) : Yes (asgn r) (seeds 656) :=
  moveClause r 656 (sparseMask 0x1dd0276) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := pos h (eq316 r) rfl
  h1 ⟨(fun x : q315 r => r.q.forward 1 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q314 r => r.q.forward 1 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q313 r => r.q.forward 1 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q312 r => r.q.forward 1 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q311 r => r.q.forward 1 5 6 h0 x.1 (swap r 5 6 x.2))⟩

theorem seed657 (r : Model) : Yes (asgn r) (seeds 657) :=
  moveClause r 657 (sparseMask 0x1320277) (by decide +kernel) fun h =>
  let h0 := neg h (eq317 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed658 (r : Model) : Yes (asgn r) (seeds 658) :=
  moveClause r 658 (sparseMask 0x1e60277) (by decide +kernel) fun h =>
  let h0 := neg h (eq317 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.2

theorem seed659 (r : Model) : Yes (asgn r) (seeds 659) :=
  moveClause r 659 (sparseMask 0x13101e50278) (by decide +kernel) fun h =>
  let h0 := pos h (eq317 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq244 r) rfl
  h0 ⟨h1,h2⟩

theorem seed660 (r : Model) : Yes (asgn r) (seeds 660) :=
  moveClause r 660 (sparseMask 0x1360279) (by decide +kernel) fun h =>
  let h0 := neg h (eq318 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed661 (r : Model) : Yes (asgn r) (seeds 661) :=
  moveClause r 661 (sparseMask 0x1ec0279) (by decide +kernel) fun h =>
  let h0 := neg h (eq318 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed662 (r : Model) : Yes (asgn r) (seeds 662) :=
  moveClause r 662 (sparseMask 0x13501eb027a) (by decide +kernel) fun h =>
  let h0 := pos h (eq318 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed663 (r : Model) : Yes (asgn r) (seeds 663) :=
  moveClause r 663 (sparseMask 0x13a027b) (by decide +kernel) fun h =>
  let h0 := neg h (eq319 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed664 (r : Model) : Yes (asgn r) (seeds 664) :=
  moveClause r 664 (sparseMask 0x1f2027b) (by decide +kernel) fun h =>
  let h0 := neg h (eq319 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed665 (r : Model) : Yes (asgn r) (seeds 665) :=
  moveClause r 665 (sparseMask 0x13901f1027c) (by decide +kernel) fun h =>
  let h0 := pos h (eq319 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed666 (r : Model) : Yes (asgn r) (seeds 666) :=
  moveClause r 666 (sparseMask 0x13e027d) (by decide +kernel) fun h =>
  let h0 := neg h (eq320 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed667 (r : Model) : Yes (asgn r) (seeds 667) :=
  moveClause r 667 (sparseMask 0x1f8027d) (by decide +kernel) fun h =>
  let h0 := neg h (eq320 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed668 (r : Model) : Yes (asgn r) (seeds 668) :=
  moveClause r 668 (sparseMask 0x13d01f7027e) (by decide +kernel) fun h =>
  let h0 := pos h (eq320 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed669 (r : Model) : Yes (asgn r) (seeds 669) :=
  moveClause r 669 (sparseMask 0x142027f) (by decide +kernel) fun h =>
  let h0 := neg h (eq321 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed670 (r : Model) : Yes (asgn r) (seeds 670) :=
  moveClause r 670 (sparseMask 0x1fe027f) (by decide +kernel) fun h =>
  let h0 := neg h (eq321 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed671 (r : Model) : Yes (asgn r) (seeds 671) :=
  moveClause r 671 (sparseMask 0x14101fd0280) (by decide +kernel) fun h =>
  let h0 := pos h (eq321 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed672 (r : Model) : Yes (asgn r) (seeds 672) :=
  moveClause r 672 (sparseMask 0x27f0281) (by decide +kernel) fun h =>
  let h0 := neg h (eq322 r) rfl
  let h1 := neg h (eq321 r) rfl
  h0.1 h1

theorem seed673 (r : Model) : Yes (asgn r) (seeds 673) :=
  moveClause r 673 (sparseMask 0x27d0281) (by decide +kernel) fun h =>
  let h0 := neg h (eq322 r) rfl
  let h1 := neg h (eq320 r) rfl
  h0.2.1 h1

theorem seed674 (r : Model) : Yes (asgn r) (seeds 674) :=
  moveClause r 674 (sparseMask 0x27b0281) (by decide +kernel) fun h =>
  let h0 := neg h (eq322 r) rfl
  let h1 := neg h (eq319 r) rfl
  h0.2.2.1 h1

theorem seed675 (r : Model) : Yes (asgn r) (seeds 675) :=
  moveClause r 675 (sparseMask 0x2790281) (by decide +kernel) fun h =>
  let h0 := neg h (eq322 r) rfl
  let h1 := neg h (eq318 r) rfl
  h0.2.2.2.1 h1

theorem seed676 (r : Model) : Yes (asgn r) (seeds 676) :=
  moveClause r 676 (sparseMask 0x2770281) (by decide +kernel) fun h =>
  let h0 := neg h (eq322 r) rfl
  let h1 := neg h (eq317 r) rfl
  h0.2.2.2.2 h1

theorem seed677 (r : Model) : Yes (asgn r) (seeds 677) :=
  moveClause r 677 (sparseMask 0x278027a027c027e02800282) (by decide +kernel) fun h =>
  let h0 := pos h (eq322 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq319 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed678 (r : Model) : Yes (asgn r) (seeds 678) :=
  moveClause r 678 (sparseMask 0x1dd0282) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := pos h (eq322 r) rfl
  h1 ⟨(fun x : q321 r => r.q.back 1 5 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q320 r => r.q.back 1 5 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q319 r => r.q.back 1 5 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q318 r => r.q.back 1 5 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q317 r => r.q.back 1 5 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩)⟩

theorem seed679 (r : Model) : Yes (asgn r) (seeds 679) :=
  moveClause r 679 (sparseMask 0x1001e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 ((r.q.sub 1 6 h0))

theorem seed680 (r : Model) : Yes (asgn r) (seeds 680) :=
  moveClause r 680 (sparseMask 0x1e30283) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq323 r) rfl
  r.q.asymm 1 6 h0 h1

theorem seed681 (r : Model) : Yes (asgn r) (seeds 681) :=
  moveClause r 681 (sparseMask 0x2e0285) (by decide +kernel) fun h =>
  let h0 := neg h (eq324 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed682 (r : Model) : Yes (asgn r) (seeds 682) :=
  moveClause r 682 (sparseMask 0x11c0285) (by decide +kernel) fun h =>
  let h0 := neg h (eq324 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed683 (r : Model) : Yes (asgn r) (seeds 683) :=
  moveClause r 683 (sparseMask 0x420287) (by decide +kernel) fun h =>
  let h0 := neg h (eq325 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed684 (r : Model) : Yes (asgn r) (seeds 684) :=
  moveClause r 684 (sparseMask 0x14c0287) (by decide +kernel) fun h =>
  let h0 := neg h (eq325 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed685 (r : Model) : Yes (asgn r) (seeds 685) :=
  moveClause r 685 (sparseMask 0x41014b0288) (by decide +kernel) fun h =>
  let h0 := pos h (eq325 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed686 (r : Model) : Yes (asgn r) (seeds 686) :=
  moveClause r 686 (sparseMask 0x4c0289) (by decide +kernel) fun h =>
  let h0 := neg h (eq326 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed687 (r : Model) : Yes (asgn r) (seeds 687) :=
  moveClause r 687 (sparseMask 0x1500289) (by decide +kernel) fun h =>
  let h0 := neg h (eq326 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed688 (r : Model) : Yes (asgn r) (seeds 688) :=
  moveClause r 688 (sparseMask 0x4b014f028a) (by decide +kernel) fun h =>
  let h0 := pos h (eq326 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed689 (r : Model) : Yes (asgn r) (seeds 689) :=
  moveClause r 689 (sparseMask 0x56028b) (by decide +kernel) fun h =>
  let h0 := neg h (eq327 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed690 (r : Model) : Yes (asgn r) (seeds 690) :=
  moveClause r 690 (sparseMask 0x154028b) (by decide +kernel) fun h =>
  let h0 := neg h (eq327 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed691 (r : Model) : Yes (asgn r) (seeds 691) :=
  moveClause r 691 (sparseMask 0x550153028c) (by decide +kernel) fun h =>
  let h0 := pos h (eq327 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed692 (r : Model) : Yes (asgn r) (seeds 692) :=
  moveClause r 692 (sparseMask 0x60028d) (by decide +kernel) fun h =>
  let h0 := neg h (eq328 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed693 (r : Model) : Yes (asgn r) (seeds 693) :=
  moveClause r 693 (sparseMask 0x158028d) (by decide +kernel) fun h =>
  let h0 := neg h (eq328 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed694 (r : Model) : Yes (asgn r) (seeds 694) :=
  moveClause r 694 (sparseMask 0x5f0157028e) (by decide +kernel) fun h =>
  let h0 := pos h (eq328 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed695 (r : Model) : Yes (asgn r) (seeds 695) :=
  moveClause r 695 (sparseMask 0x28d028f) (by decide +kernel) fun h =>
  let h0 := neg h (eq329 r) rfl
  let h1 := neg h (eq328 r) rfl
  h0.1 h1

theorem seed696 (r : Model) : Yes (asgn r) (seeds 696) :=
  moveClause r 696 (sparseMask 0x28b028f) (by decide +kernel) fun h =>
  let h0 := neg h (eq329 r) rfl
  let h1 := neg h (eq327 r) rfl
  h0.2.1 h1

theorem seed697 (r : Model) : Yes (asgn r) (seeds 697) :=
  moveClause r 697 (sparseMask 0x289028f) (by decide +kernel) fun h =>
  let h0 := neg h (eq329 r) rfl
  let h1 := neg h (eq326 r) rfl
  h0.2.2.1 h1

theorem seed698 (r : Model) : Yes (asgn r) (seeds 698) :=
  moveClause r 698 (sparseMask 0x287028f) (by decide +kernel) fun h =>
  let h0 := neg h (eq329 r) rfl
  let h1 := neg h (eq325 r) rfl
  h0.2.2.2.1 h1

theorem seed699 (r : Model) : Yes (asgn r) (seeds 699) :=
  moveClause r 699 (sparseMask 0x2860288028a028c028e0290) (by decide +kernel) fun h =>
  let h0 := pos h (eq329 r) rfl
  let h1 := pos h (eq328 r) rfl
  let h2 := pos h (eq327 r) rfl
  let h3 := pos h (eq326 r) rfl
  let h4 := pos h (eq325 r) rfl
  let h5 := pos h (eq324 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed700 (r : Model) : Yes (asgn r) (seeds 700) :=
  moveClause r 700 (sparseMask 0x1e30290) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := pos h (eq329 r) rfl
  h1 ⟨(fun x : q328 r => r.q.forward 1 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q327 r => r.q.forward 1 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q326 r => r.q.forward 1 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q325 r => r.q.forward 1 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q324 r => r.q.forward 1 6 5 h0 x.1 x.2)⟩

theorem seed701 (r : Model) : Yes (asgn r) (seeds 701) :=
  moveClause r 701 (sparseMask 0x15e0291) (by decide +kernel) fun h =>
  let h0 := neg h (eq330 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed702 (r : Model) : Yes (asgn r) (seeds 702) :=
  moveClause r 702 (sparseMask 0x1ec0291) (by decide +kernel) fun h =>
  let h0 := neg h (eq330 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.2

theorem seed703 (r : Model) : Yes (asgn r) (seeds 703) :=
  moveClause r 703 (sparseMask 0x15d01eb0292) (by decide +kernel) fun h =>
  let h0 := pos h (eq330 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed704 (r : Model) : Yes (asgn r) (seeds 704) :=
  moveClause r 704 (sparseMask 0x1620293) (by decide +kernel) fun h =>
  let h0 := neg h (eq331 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed705 (r : Model) : Yes (asgn r) (seeds 705) :=
  moveClause r 705 (sparseMask 0x1f20293) (by decide +kernel) fun h =>
  let h0 := neg h (eq331 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed706 (r : Model) : Yes (asgn r) (seeds 706) :=
  moveClause r 706 (sparseMask 0x16101f10294) (by decide +kernel) fun h =>
  let h0 := pos h (eq331 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed707 (r : Model) : Yes (asgn r) (seeds 707) :=
  moveClause r 707 (sparseMask 0x1660295) (by decide +kernel) fun h =>
  let h0 := neg h (eq332 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed708 (r : Model) : Yes (asgn r) (seeds 708) :=
  moveClause r 708 (sparseMask 0x1f80295) (by decide +kernel) fun h =>
  let h0 := neg h (eq332 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed709 (r : Model) : Yes (asgn r) (seeds 709) :=
  moveClause r 709 (sparseMask 0x16501f70296) (by decide +kernel) fun h =>
  let h0 := pos h (eq332 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed710 (r : Model) : Yes (asgn r) (seeds 710) :=
  moveClause r 710 (sparseMask 0x16a0297) (by decide +kernel) fun h =>
  let h0 := neg h (eq333 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed711 (r : Model) : Yes (asgn r) (seeds 711) :=
  moveClause r 711 (sparseMask 0x1fe0297) (by decide +kernel) fun h =>
  let h0 := neg h (eq333 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed712 (r : Model) : Yes (asgn r) (seeds 712) :=
  moveClause r 712 (sparseMask 0x16901fd0298) (by decide +kernel) fun h =>
  let h0 := pos h (eq333 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed713 (r : Model) : Yes (asgn r) (seeds 713) :=
  moveClause r 713 (sparseMask 0x2970299) (by decide +kernel) fun h =>
  let h0 := neg h (eq334 r) rfl
  let h1 := neg h (eq333 r) rfl
  h0.1 h1

theorem seed714 (r : Model) : Yes (asgn r) (seeds 714) :=
  moveClause r 714 (sparseMask 0x2950299) (by decide +kernel) fun h =>
  let h0 := neg h (eq334 r) rfl
  let h1 := neg h (eq332 r) rfl
  h0.2.1 h1

theorem seed715 (r : Model) : Yes (asgn r) (seeds 715) :=
  moveClause r 715 (sparseMask 0x2930299) (by decide +kernel) fun h =>
  let h0 := neg h (eq334 r) rfl
  let h1 := neg h (eq331 r) rfl
  h0.2.2.1 h1

theorem seed716 (r : Model) : Yes (asgn r) (seeds 716) :=
  moveClause r 716 (sparseMask 0x2910299) (by decide +kernel) fun h =>
  let h0 := neg h (eq334 r) rfl
  let h1 := neg h (eq330 r) rfl
  h0.2.2.2 h1

theorem seed717 (r : Model) : Yes (asgn r) (seeds 717) :=
  moveClause r 717 (sparseMask 0x292029402960298029a) (by decide +kernel) fun h =>
  let h0 := pos h (eq334 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq332 r) rfl
  let h3 := pos h (eq331 r) rfl
  let h4 := pos h (eq330 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed718 (r : Model) : Yes (asgn r) (seeds 718) :=
  moveClause r 718 (sparseMask 0x1e3029a) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := pos h (eq334 r) rfl
  h1 ⟨(fun x : q333 r => r.q.back 1 6 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q332 r => r.q.back 1 6 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q331 r => r.q.back 1 6 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q330 r => r.q.back 1 6 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩)⟩

theorem seed719 (r : Model) : Yes (asgn r) (seeds 719) :=
  moveClause r 719 (sparseMask 0x1601e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 ((r.q.sub 1 7 h0))

end ElevenFiveSAT
