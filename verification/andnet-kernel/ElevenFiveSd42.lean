import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7562 (r : Model) : Yes (asgn r) (seeds 7562) :=
  moveClause r 7562 (sparseMask 0x811271) (by decide +kernel) fun h =>
  let h0 := neg h (eq2385 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7563 (r : Model) : Yes (asgn r) (seeds 7563) :=
  moveClause r 7563 (sparseMask 0xbc1271) (by decide +kernel) fun h =>
  let h0 := neg h (eq2385 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7564 (r : Model) : Yes (asgn r) (seeds 7564) :=
  moveClause r 7564 (sparseMask 0x1a41271) (by decide +kernel) fun h =>
  let h0 := neg h (eq2385 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7565 (r : Model) : Yes (asgn r) (seeds 7565) :=
  moveClause r 7565 (sparseMask 0x851273) (by decide +kernel) fun h =>
  let h0 := neg h (eq2386 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7566 (r : Model) : Yes (asgn r) (seeds 7566) :=
  moveClause r 7566 (sparseMask 0xc01273) (by decide +kernel) fun h =>
  let h0 := neg h (eq2386 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7567 (r : Model) : Yes (asgn r) (seeds 7567) :=
  moveClause r 7567 (sparseMask 0x1a81273) (by decide +kernel) fun h =>
  let h0 := neg h (eq2386 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7570 (r : Model) : Yes (asgn r) (seeds 7570) :=
  moveClause r 7570 (sparseMask 0x851275) (by decide +kernel) fun h =>
  let h0 := neg h (eq2387 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7571 (r : Model) : Yes (asgn r) (seeds 7571) :=
  moveClause r 7571 (sparseMask 0xc01275) (by decide +kernel) fun h =>
  let h0 := neg h (eq2387 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7572 (r : Model) : Yes (asgn r) (seeds 7572) :=
  moveClause r 7572 (sparseMask 0x1be1275) (by decide +kernel) fun h =>
  let h0 := neg h (eq2387 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7576 (r : Model) : Yes (asgn r) (seeds 7576) :=
  moveClause r 7576 (sparseMask 0xa500e3045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.triangle 3 4 0 h0 h1 h2

theorem seed7578 (r : Model) : Yes (asgn r) (seeds 7578) :=
  moveClause r 7578 (sparseMask 0x81277) (by decide +kernel) fun h =>
  let h0 := neg h (eq2388 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7579 (r : Model) : Yes (asgn r) (seeds 7579) :=
  moveClause r 7579 (sparseMask 0xac1277) (by decide +kernel) fun h =>
  let h0 := neg h (eq2388 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7580 (r : Model) : Yes (asgn r) (seeds 7580) :=
  moveClause r 7580 (sparseMask 0xe1279) (by decide +kernel) fun h =>
  let h0 := neg h (eq2389 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7581 (r : Model) : Yes (asgn r) (seeds 7581) :=
  moveClause r 7581 (sparseMask 0xb01279) (by decide +kernel) fun h =>
  let h0 := neg h (eq2389 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7582 (r : Model) : Yes (asgn r) (seeds 7582) :=
  moveClause r 7582 (sparseMask 0x14127b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2390 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7583 (r : Model) : Yes (asgn r) (seeds 7583) :=
  moveClause r 7583 (sparseMask 0xb4127b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2390 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7584 (r : Model) : Yes (asgn r) (seeds 7584) :=
  moveClause r 7584 (sparseMask 0x1a127d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2391 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7585 (r : Model) : Yes (asgn r) (seeds 7585) :=
  moveClause r 7585 (sparseMask 0xb8127d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2391 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7586 (r : Model) : Yes (asgn r) (seeds 7586) :=
  moveClause r 7586 (sparseMask 0xf5127f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2392 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed7587 (r : Model) : Yes (asgn r) (seeds 7587) :=
  moveClause r 7587 (sparseMask 0x20127f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2392 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7588 (r : Model) : Yes (asgn r) (seeds 7588) :=
  moveClause r 7588 (sparseMask 0xbc127f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2392 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7589 (r : Model) : Yes (asgn r) (seeds 7589) :=
  moveClause r 7589 (sparseMask 0xf91281) (by decide +kernel) fun h =>
  let h0 := neg h (eq2393 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7590 (r : Model) : Yes (asgn r) (seeds 7590) :=
  moveClause r 7590 (sparseMask 0x261281) (by decide +kernel) fun h =>
  let h0 := neg h (eq2393 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed7591 (r : Model) : Yes (asgn r) (seeds 7591) :=
  moveClause r 7591 (sparseMask 0xc01281) (by decide +kernel) fun h =>
  let h0 := neg h (eq2393 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7593 (r : Model) : Yes (asgn r) (seeds 7593) :=
  moveClause r 7593 (sparseMask 0x225024b045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.triangle 3 4 1 h0 h1 h2

theorem seed7595 (r : Model) : Yes (asgn r) (seeds 7595) :=
  moveClause r 7595 (sparseMask 0x2e1283) (by decide +kernel) fun h =>
  let h0 := neg h (eq2394 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7596 (r : Model) : Yes (asgn r) (seeds 7596) :=
  moveClause r 7596 (sparseMask 0xac1283) (by decide +kernel) fun h =>
  let h0 := neg h (eq2394 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7597 (r : Model) : Yes (asgn r) (seeds 7597) :=
  moveClause r 7597 (sparseMask 0x381285) (by decide +kernel) fun h =>
  let h0 := neg h (eq2395 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7598 (r : Model) : Yes (asgn r) (seeds 7598) :=
  moveClause r 7598 (sparseMask 0xb01285) (by decide +kernel) fun h =>
  let h0 := neg h (eq2395 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7599 (r : Model) : Yes (asgn r) (seeds 7599) :=
  moveClause r 7599 (sparseMask 0xed1287) (by decide +kernel) fun h =>
  let h0 := neg h (eq2396 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed7600 (r : Model) : Yes (asgn r) (seeds 7600) :=
  moveClause r 7600 (sparseMask 0x421287) (by decide +kernel) fun h =>
  let h0 := neg h (eq2396 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7601 (r : Model) : Yes (asgn r) (seeds 7601) :=
  moveClause r 7601 (sparseMask 0xb41287) (by decide +kernel) fun h =>
  let h0 := neg h (eq2396 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7602 (r : Model) : Yes (asgn r) (seeds 7602) :=
  moveClause r 7602 (sparseMask 0x4c1289) (by decide +kernel) fun h =>
  let h0 := neg h (eq2397 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7603 (r : Model) : Yes (asgn r) (seeds 7603) :=
  moveClause r 7603 (sparseMask 0xb81289) (by decide +kernel) fun h =>
  let h0 := neg h (eq2397 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7604 (r : Model) : Yes (asgn r) (seeds 7604) :=
  moveClause r 7604 (sparseMask 0xf5128b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2398 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed7605 (r : Model) : Yes (asgn r) (seeds 7605) :=
  moveClause r 7605 (sparseMask 0x56128b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2398 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7606 (r : Model) : Yes (asgn r) (seeds 7606) :=
  moveClause r 7606 (sparseMask 0xbc128b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2398 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7607 (r : Model) : Yes (asgn r) (seeds 7607) :=
  moveClause r 7607 (sparseMask 0xf9128d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2399 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7608 (r : Model) : Yes (asgn r) (seeds 7608) :=
  moveClause r 7608 (sparseMask 0x60128d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2399 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7609 (r : Model) : Yes (asgn r) (seeds 7609) :=
  moveClause r 7609 (sparseMask 0xc0128d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2399 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7612 (r : Model) : Yes (asgn r) (seeds 7612) :=
  moveClause r 7612 (sparseMask 0x8c128f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2400 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed7613 (r : Model) : Yes (asgn r) (seeds 7613) :=
  moveClause r 7613 (sparseMask 0xe91291) (by decide +kernel) fun h =>
  let h0 := neg h (eq2401 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed7614 (r : Model) : Yes (asgn r) (seeds 7614) :=
  moveClause r 7614 (sparseMask 0x901291) (by decide +kernel) fun h =>
  let h0 := neg h (eq2401 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7615 (r : Model) : Yes (asgn r) (seeds 7615) :=
  moveClause r 7615 (sparseMask 0xb01291) (by decide +kernel) fun h =>
  let h0 := neg h (eq2401 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7616 (r : Model) : Yes (asgn r) (seeds 7616) :=
  moveClause r 7616 (sparseMask 0xed1293) (by decide +kernel) fun h =>
  let h0 := neg h (eq2402 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed7617 (r : Model) : Yes (asgn r) (seeds 7617) :=
  moveClause r 7617 (sparseMask 0x941293) (by decide +kernel) fun h =>
  let h0 := neg h (eq2402 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7618 (r : Model) : Yes (asgn r) (seeds 7618) :=
  moveClause r 7618 (sparseMask 0xb41293) (by decide +kernel) fun h =>
  let h0 := neg h (eq2402 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7619 (r : Model) : Yes (asgn r) (seeds 7619) :=
  moveClause r 7619 (sparseMask 0xf11295) (by decide +kernel) fun h =>
  let h0 := neg h (eq2403 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed7620 (r : Model) : Yes (asgn r) (seeds 7620) :=
  moveClause r 7620 (sparseMask 0x981295) (by decide +kernel) fun h =>
  let h0 := neg h (eq2403 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed7621 (r : Model) : Yes (asgn r) (seeds 7621) :=
  moveClause r 7621 (sparseMask 0xb81295) (by decide +kernel) fun h =>
  let h0 := neg h (eq2403 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7622 (r : Model) : Yes (asgn r) (seeds 7622) :=
  moveClause r 7622 (sparseMask 0xf51297) (by decide +kernel) fun h =>
  let h0 := neg h (eq2404 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed7623 (r : Model) : Yes (asgn r) (seeds 7623) :=
  moveClause r 7623 (sparseMask 0x9c1297) (by decide +kernel) fun h =>
  let h0 := neg h (eq2404 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed7624 (r : Model) : Yes (asgn r) (seeds 7624) :=
  moveClause r 7624 (sparseMask 0xbc1297) (by decide +kernel) fun h =>
  let h0 := neg h (eq2404 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7625 (r : Model) : Yes (asgn r) (seeds 7625) :=
  moveClause r 7625 (sparseMask 0xf91299) (by decide +kernel) fun h =>
  let h0 := neg h (eq2405 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7626 (r : Model) : Yes (asgn r) (seeds 7626) :=
  moveClause r 7626 (sparseMask 0xa01299) (by decide +kernel) fun h =>
  let h0 := neg h (eq2405 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed7627 (r : Model) : Yes (asgn r) (seeds 7627) :=
  moveClause r 7627 (sparseMask 0xc01299) (by decide +kernel) fun h =>
  let h0 := neg h (eq2405 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7629 (r : Model) : Yes (asgn r) (seeds 7629) :=
  moveClause r 7629 (sparseMask 0x45d047f0507) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.triangle 3 4 5 h0 h1 h2

theorem seed7631 (r : Model) : Yes (asgn r) (seeds 7631) :=
  moveClause r 7631 (sparseMask 0xe9129b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2406 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed7632 (r : Model) : Yes (asgn r) (seeds 7632) :=
  moveClause r 7632 (sparseMask 0xed129d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2407 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed7633 (r : Model) : Yes (asgn r) (seeds 7633) :=
  moveClause r 7633 (sparseMask 0xb4129d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2407 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7634 (r : Model) : Yes (asgn r) (seeds 7634) :=
  moveClause r 7634 (sparseMask 0xb8129f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2408 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7635 (r : Model) : Yes (asgn r) (seeds 7635) :=
  moveClause r 7635 (sparseMask 0xbc12a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2409 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7636 (r : Model) : Yes (asgn r) (seeds 7636) :=
  moveClause r 7636 (sparseMask 0xc012a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2410 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7639 (r : Model) : Yes (asgn r) (seeds 7639) :=
  moveClause r 7639 (sparseMask 0x45d0499050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 4 6 h0 h1 h2

theorem seed7641 (r : Model) : Yes (asgn r) (seeds 7641) :=
  moveClause r 7641 (sparseMask 0xed12a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2411 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed7642 (r : Model) : Yes (asgn r) (seeds 7642) :=
  moveClause r 7642 (sparseMask 0xb412a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2411 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7643 (r : Model) : Yes (asgn r) (seeds 7643) :=
  moveClause r 7643 (sparseMask 0x15e12a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2411 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed7644 (r : Model) : Yes (asgn r) (seeds 7644) :=
  moveClause r 7644 (sparseMask 0xf112a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2412 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed7645 (r : Model) : Yes (asgn r) (seeds 7645) :=
  moveClause r 7645 (sparseMask 0xb812a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2412 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7646 (r : Model) : Yes (asgn r) (seeds 7646) :=
  moveClause r 7646 (sparseMask 0x16212a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2412 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed7647 (r : Model) : Yes (asgn r) (seeds 7647) :=
  moveClause r 7647 (sparseMask 0xbc12a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2413 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7648 (r : Model) : Yes (asgn r) (seeds 7648) :=
  moveClause r 7648 (sparseMask 0x16612a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2413 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed7649 (r : Model) : Yes (asgn r) (seeds 7649) :=
  moveClause r 7649 (sparseMask 0xf912ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2414 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7650 (r : Model) : Yes (asgn r) (seeds 7650) :=
  moveClause r 7650 (sparseMask 0xc012ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2414 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7651 (r : Model) : Yes (asgn r) (seeds 7651) :=
  moveClause r 7651 (sparseMask 0x16a12ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2414 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7654 (r : Model) : Yes (asgn r) (seeds 7654) :=
  moveClause r 7654 (sparseMask 0x45d04b10513) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.triangle 3 4 7 h0 h1 h2

theorem seed7656 (r : Model) : Yes (asgn r) (seeds 7656) :=
  moveClause r 7656 (sparseMask 0xf112ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2415 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed7657 (r : Model) : Yes (asgn r) (seeds 7657) :=
  moveClause r 7657 (sparseMask 0xb812ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2415 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7658 (r : Model) : Yes (asgn r) (seeds 7658) :=
  moveClause r 7658 (sparseMask 0x18412ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2415 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7659 (r : Model) : Yes (asgn r) (seeds 7659) :=
  moveClause r 7659 (sparseMask 0xf512af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2416 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed7660 (r : Model) : Yes (asgn r) (seeds 7660) :=
  moveClause r 7660 (sparseMask 0xbc12af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2416 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7661 (r : Model) : Yes (asgn r) (seeds 7661) :=
  moveClause r 7661 (sparseMask 0x18812af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2416 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7662 (r : Model) : Yes (asgn r) (seeds 7662) :=
  moveClause r 7662 (sparseMask 0xf912b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2417 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7663 (r : Model) : Yes (asgn r) (seeds 7663) :=
  moveClause r 7663 (sparseMask 0xc012b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2417 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7664 (r : Model) : Yes (asgn r) (seeds 7664) :=
  moveClause r 7664 (sparseMask 0x18c12b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2417 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed7667 (r : Model) : Yes (asgn r) (seeds 7667) :=
  moveClause r 7667 (sparseMask 0x45d04c70519) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.triangle 3 4 8 h0 h1 h2

theorem seed7669 (r : Model) : Yes (asgn r) (seeds 7669) :=
  moveClause r 7669 (sparseMask 0xf512b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2418 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed7670 (r : Model) : Yes (asgn r) (seeds 7670) :=
  moveClause r 7670 (sparseMask 0xbc12b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2418 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7671 (r : Model) : Yes (asgn r) (seeds 7671) :=
  moveClause r 7671 (sparseMask 0x1a412b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2418 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7672 (r : Model) : Yes (asgn r) (seeds 7672) :=
  moveClause r 7672 (sparseMask 0xf912b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2419 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7673 (r : Model) : Yes (asgn r) (seeds 7673) :=
  moveClause r 7673 (sparseMask 0xc012b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2419 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7674 (r : Model) : Yes (asgn r) (seeds 7674) :=
  moveClause r 7674 (sparseMask 0x1a812b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2419 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7675 (r : Model) : Yes (asgn r) (seeds 7675) :=
  moveClause r 7675 (sparseMask 0xbf00fa01a712b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq2419 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := neg h (eq213 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed7678 (r : Model) : Yes (asgn r) (seeds 7678) :=
  moveClause r 7678 (sparseMask 0x45d04db051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.triangle 3 4 9 h0 h1 h2

theorem seed7680 (r : Model) : Yes (asgn r) (seeds 7680) :=
  moveClause r 7680 (sparseMask 0xf912b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2420 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed7681 (r : Model) : Yes (asgn r) (seeds 7681) :=
  moveClause r 7681 (sparseMask 0xc012b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2420 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7682 (r : Model) : Yes (asgn r) (seeds 7682) :=
  moveClause r 7682 (sparseMask 0x1be12b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2420 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7685 (r : Model) : Yes (asgn r) (seeds 7685) :=
  moveClause r 7685 (sparseMask 0x45d04eb0525) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.triangle 3 4 10 h0 h1 h2

theorem seed7689 (r : Model) : Yes (asgn r) (seeds 7689) :=
  moveClause r 7689 (sparseMask 0xa5011903ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.triangle 3 5 0 h0 h1 h2

theorem seed7691 (r : Model) : Yes (asgn r) (seeds 7691) :=
  moveClause r 7691 (sparseMask 0xe12b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2421 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7692 (r : Model) : Yes (asgn r) (seeds 7692) :=
  moveClause r 7692 (sparseMask 0x1412bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2422 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7693 (r : Model) : Yes (asgn r) (seeds 7693) :=
  moveClause r 7693 (sparseMask 0x1a12bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2423 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7694 (r : Model) : Yes (asgn r) (seeds 7694) :=
  moveClause r 7694 (sparseMask 0xb812bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2423 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7695 (r : Model) : Yes (asgn r) (seeds 7695) :=
  moveClause r 7695 (sparseMask 0x12712bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2424 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed7696 (r : Model) : Yes (asgn r) (seeds 7696) :=
  moveClause r 7696 (sparseMask 0x2012bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2424 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7697 (r : Model) : Yes (asgn r) (seeds 7697) :=
  moveClause r 7697 (sparseMask 0xbc12bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2424 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7698 (r : Model) : Yes (asgn r) (seeds 7698) :=
  moveClause r 7698 (sparseMask 0x12b12c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2425 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed7699 (r : Model) : Yes (asgn r) (seeds 7699) :=
  moveClause r 7699 (sparseMask 0xc012c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2425 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7701 (r : Model) : Yes (asgn r) (seeds 7701) :=
  moveClause r 7701 (sparseMask 0x225026903ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.triangle 3 5 1 h0 h1 h2

theorem seed7703 (r : Model) : Yes (asgn r) (seeds 7703) :=
  moveClause r 7703 (sparseMask 0x3812c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2426 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7704 (r : Model) : Yes (asgn r) (seeds 7704) :=
  moveClause r 7704 (sparseMask 0x4212c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2427 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7705 (r : Model) : Yes (asgn r) (seeds 7705) :=
  moveClause r 7705 (sparseMask 0xb412c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2427 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7706 (r : Model) : Yes (asgn r) (seeds 7706) :=
  moveClause r 7706 (sparseMask 0xb812c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2428 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7707 (r : Model) : Yes (asgn r) (seeds 7707) :=
  moveClause r 7707 (sparseMask 0xbc12c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2429 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7708 (r : Model) : Yes (asgn r) (seeds 7708) :=
  moveClause r 7708 (sparseMask 0x6012cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2430 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7709 (r : Model) : Yes (asgn r) (seeds 7709) :=
  moveClause r 7709 (sparseMask 0xc012cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2430 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7711 (r : Model) : Yes (asgn r) (seeds 7711) :=
  moveClause r 7711 (sparseMask 0x333037703ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.triangle 3 5 2 h0 h1 h2

theorem seed7713 (r : Model) : Yes (asgn r) (seeds 7713) :=
  moveClause r 7713 (sparseMask 0x9012cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2431 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7714 (r : Model) : Yes (asgn r) (seeds 7714) :=
  moveClause r 7714 (sparseMask 0xb012cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2431 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7715 (r : Model) : Yes (asgn r) (seeds 7715) :=
  moveClause r 7715 (sparseMask 0x9412cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2432 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7716 (r : Model) : Yes (asgn r) (seeds 7716) :=
  moveClause r 7716 (sparseMask 0xb412cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2432 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7717 (r : Model) : Yes (asgn r) (seeds 7717) :=
  moveClause r 7717 (sparseMask 0xb812d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2433 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7718 (r : Model) : Yes (asgn r) (seeds 7718) :=
  moveClause r 7718 (sparseMask 0xbc12d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2434 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7719 (r : Model) : Yes (asgn r) (seeds 7719) :=
  moveClause r 7719 (sparseMask 0x12b12d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2435 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed7720 (r : Model) : Yes (asgn r) (seeds 7720) :=
  moveClause r 7720 (sparseMask 0xa012d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2435 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed7721 (r : Model) : Yes (asgn r) (seeds 7721) :=
  moveClause r 7721 (sparseMask 0xc012d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2435 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7723 (r : Model) : Yes (asgn r) (seeds 7723) :=
  moveClause r 7723 (sparseMask 0x3ff04610581) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 5 4 h0 h1 h2

theorem seed7725 (r : Model) : Yes (asgn r) (seeds 7725) :=
  moveClause r 7725 (sparseMask 0x10412d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2436 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7726 (r : Model) : Yes (asgn r) (seeds 7726) :=
  moveClause r 7726 (sparseMask 0xb412d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2437 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7727 (r : Model) : Yes (asgn r) (seeds 7727) :=
  moveClause r 7727 (sparseMask 0xb812db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2438 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7728 (r : Model) : Yes (asgn r) (seeds 7728) :=
  moveClause r 7728 (sparseMask 0xbc12dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2439 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7729 (r : Model) : Yes (asgn r) (seeds 7729) :=
  moveClause r 7729 (sparseMask 0xc012df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2440 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7731 (r : Model) : Yes (asgn r) (seeds 7731) :=
  moveClause r 7731 (sparseMask 0x3ff04990607) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 5 6 h0 h1 h2

theorem seed7733 (r : Model) : Yes (asgn r) (seeds 7733) :=
  moveClause r 7733 (sparseMask 0x11f12e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2441 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed7734 (r : Model) : Yes (asgn r) (seeds 7734) :=
  moveClause r 7734 (sparseMask 0x15e12e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2441 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed7735 (r : Model) : Yes (asgn r) (seeds 7735) :=
  moveClause r 7735 (sparseMask 0xb30120015d12e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq2441 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := neg h (eq91 r) rfl
  let h3 := neg h (eq176 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed7736 (r : Model) : Yes (asgn r) (seeds 7736) :=
  moveClause r 7736 (sparseMask 0xb812e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2442 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7737 (r : Model) : Yes (asgn r) (seeds 7737) :=
  moveClause r 7737 (sparseMask 0xbc12e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2443 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7738 (r : Model) : Yes (asgn r) (seeds 7738) :=
  moveClause r 7738 (sparseMask 0xc012e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2444 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
