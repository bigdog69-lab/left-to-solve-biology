import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1440 (r : Model) : Yes (asgn r) (seeds 1440) :=
  moveClause r 1440 (sparseMask 0x402044f) (by decide +kernel) fun h =>
  let h0 := neg h (eq553 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.2

theorem seed1441 (r : Model) : Yes (asgn r) (seeds 1441) :=
  moveClause r 1441 (sparseMask 0x8b04010450) (by decide +kernel) fun h =>
  let h0 := pos h (eq553 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq514 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1442 (r : Model) : Yes (asgn r) (seeds 1442) :=
  moveClause r 1442 (sparseMask 0x900451) (by decide +kernel) fun h =>
  let h0 := neg h (eq554 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1443 (r : Model) : Yes (asgn r) (seeds 1443) :=
  moveClause r 1443 (sparseMask 0x4080451) (by decide +kernel) fun h =>
  let h0 := neg h (eq554 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.2

theorem seed1444 (r : Model) : Yes (asgn r) (seeds 1444) :=
  moveClause r 1444 (sparseMask 0x8f04070452) (by decide +kernel) fun h =>
  let h0 := pos h (eq554 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq517 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1445 (r : Model) : Yes (asgn r) (seeds 1445) :=
  moveClause r 1445 (sparseMask 0x940453) (by decide +kernel) fun h =>
  let h0 := neg h (eq555 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1446 (r : Model) : Yes (asgn r) (seeds 1446) :=
  moveClause r 1446 (sparseMask 0x40e0453) (by decide +kernel) fun h =>
  let h0 := neg h (eq555 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1447 (r : Model) : Yes (asgn r) (seeds 1447) :=
  moveClause r 1447 (sparseMask 0x93040d0454) (by decide +kernel) fun h =>
  let h0 := pos h (eq555 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1448 (r : Model) : Yes (asgn r) (seeds 1448) :=
  moveClause r 1448 (sparseMask 0x980455) (by decide +kernel) fun h =>
  let h0 := neg h (eq556 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1449 (r : Model) : Yes (asgn r) (seeds 1449) :=
  moveClause r 1449 (sparseMask 0x4140455) (by decide +kernel) fun h =>
  let h0 := neg h (eq556 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1450 (r : Model) : Yes (asgn r) (seeds 1450) :=
  moveClause r 1450 (sparseMask 0x9704130456) (by decide +kernel) fun h =>
  let h0 := pos h (eq556 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1451 (r : Model) : Yes (asgn r) (seeds 1451) :=
  moveClause r 1451 (sparseMask 0x9c0457) (by decide +kernel) fun h =>
  let h0 := neg h (eq557 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1452 (r : Model) : Yes (asgn r) (seeds 1452) :=
  moveClause r 1452 (sparseMask 0x41a0457) (by decide +kernel) fun h =>
  let h0 := neg h (eq557 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1453 (r : Model) : Yes (asgn r) (seeds 1453) :=
  moveClause r 1453 (sparseMask 0x9b04190458) (by decide +kernel) fun h =>
  let h0 := pos h (eq557 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1454 (r : Model) : Yes (asgn r) (seeds 1454) :=
  moveClause r 1454 (sparseMask 0xa00459) (by decide +kernel) fun h =>
  let h0 := neg h (eq558 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1455 (r : Model) : Yes (asgn r) (seeds 1455) :=
  moveClause r 1455 (sparseMask 0x4200459) (by decide +kernel) fun h =>
  let h0 := neg h (eq558 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1456 (r : Model) : Yes (asgn r) (seeds 1456) :=
  moveClause r 1456 (sparseMask 0x9f041f045a) (by decide +kernel) fun h =>
  let h0 := pos h (eq558 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1457 (r : Model) : Yes (asgn r) (seeds 1457) :=
  moveClause r 1457 (sparseMask 0x459045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq558 r) rfl
  h0.1 h1

theorem seed1458 (r : Model) : Yes (asgn r) (seeds 1458) :=
  moveClause r 1458 (sparseMask 0x457045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq557 r) rfl
  h0.2.1 h1

theorem seed1459 (r : Model) : Yes (asgn r) (seeds 1459) :=
  moveClause r 1459 (sparseMask 0x455045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq556 r) rfl
  h0.2.2.1 h1

theorem seed1460 (r : Model) : Yes (asgn r) (seeds 1460) :=
  moveClause r 1460 (sparseMask 0x453045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq555 r) rfl
  h0.2.2.2.1 h1

theorem seed1461 (r : Model) : Yes (asgn r) (seeds 1461) :=
  moveClause r 1461 (sparseMask 0x451045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq554 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1462 (r : Model) : Yes (asgn r) (seeds 1462) :=
  moveClause r 1462 (sparseMask 0x44f045b) (by decide +kernel) fun h =>
  let h0 := neg h (eq559 r) rfl
  let h1 := neg h (eq553 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1463 (r : Model) : Yes (asgn r) (seeds 1463) :=
  moveClause r 1463 (sparseMask 0x4500452045404560458045a045c) (by decide +kernel) fun h =>
  let h0 := pos h (eq559 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq555 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1464 (r : Model) : Yes (asgn r) (seeds 1464) :=
  moveClause r 1464 (sparseMask 0x337045c) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := pos h (eq559 r) rfl
  h1 ⟨(fun x : q558 r => r.q.back 3 2 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q557 r => r.q.back 3 2 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q556 r => r.q.back 3 2 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q555 r => r.q.back 3 2 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩),(fun x : q554 r => r.q.back 3 2 6 h0 x.1 ⟨(swap r 3 6 x.2.2),x.2.1⟩),(fun x : q553 r => r.q.back 3 2 5 h0 x.1 ⟨(swap r 3 5 x.2.2),x.2.1⟩)⟩

theorem seed1465 (r : Model) : Yes (asgn r) (seeds 1465) :=
  moveClause r 1465 (sparseMask 0x45d0460) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 ((r.q.sub 3 4 h0))

theorem seed1466 (r : Model) : Yes (asgn r) (seeds 1466) :=
  moveClause r 1466 (sparseMask 0x45d0461) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := neg h (eq562 r) rfl
  r.q.asymm 3 4 h0 h1

theorem seed1467 (r : Model) : Yes (asgn r) (seeds 1467) :=
  moveClause r 1467 (sparseMask 0xc60463) (by decide +kernel) fun h =>
  let h0 := neg h (eq563 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1468 (r : Model) : Yes (asgn r) (seeds 1468) :=
  moveClause r 1468 (sparseMask 0xe60463) (by decide +kernel) fun h =>
  let h0 := neg h (eq563 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed1469 (r : Model) : Yes (asgn r) (seeds 1469) :=
  moveClause r 1469 (sparseMask 0xc500e50464) (by decide +kernel) fun h =>
  let h0 := pos h (eq563 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1470 (r : Model) : Yes (asgn r) (seeds 1470) :=
  moveClause r 1470 (sparseMask 0xca0465) (by decide +kernel) fun h =>
  let h0 := neg h (eq564 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1471 (r : Model) : Yes (asgn r) (seeds 1471) :=
  moveClause r 1471 (sparseMask 0xea0465) (by decide +kernel) fun h =>
  let h0 := neg h (eq564 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed1472 (r : Model) : Yes (asgn r) (seeds 1472) :=
  moveClause r 1472 (sparseMask 0xc900e90466) (by decide +kernel) fun h =>
  let h0 := pos h (eq564 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1473 (r : Model) : Yes (asgn r) (seeds 1473) :=
  moveClause r 1473 (sparseMask 0xce0467) (by decide +kernel) fun h =>
  let h0 := neg h (eq565 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1474 (r : Model) : Yes (asgn r) (seeds 1474) :=
  moveClause r 1474 (sparseMask 0xee0467) (by decide +kernel) fun h =>
  let h0 := neg h (eq565 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed1475 (r : Model) : Yes (asgn r) (seeds 1475) :=
  moveClause r 1475 (sparseMask 0xcd00ed0468) (by decide +kernel) fun h =>
  let h0 := pos h (eq565 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1476 (r : Model) : Yes (asgn r) (seeds 1476) :=
  moveClause r 1476 (sparseMask 0xd20469) (by decide +kernel) fun h =>
  let h0 := neg h (eq566 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1477 (r : Model) : Yes (asgn r) (seeds 1477) :=
  moveClause r 1477 (sparseMask 0xf20469) (by decide +kernel) fun h =>
  let h0 := neg h (eq566 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed1478 (r : Model) : Yes (asgn r) (seeds 1478) :=
  moveClause r 1478 (sparseMask 0xd100f1046a) (by decide +kernel) fun h =>
  let h0 := pos h (eq566 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1479 (r : Model) : Yes (asgn r) (seeds 1479) :=
  moveClause r 1479 (sparseMask 0xd6046b) (by decide +kernel) fun h =>
  let h0 := neg h (eq567 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1480 (r : Model) : Yes (asgn r) (seeds 1480) :=
  moveClause r 1480 (sparseMask 0xf6046b) (by decide +kernel) fun h =>
  let h0 := neg h (eq567 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed1481 (r : Model) : Yes (asgn r) (seeds 1481) :=
  moveClause r 1481 (sparseMask 0xd500f5046c) (by decide +kernel) fun h =>
  let h0 := pos h (eq567 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1482 (r : Model) : Yes (asgn r) (seeds 1482) :=
  moveClause r 1482 (sparseMask 0xda046d) (by decide +kernel) fun h =>
  let h0 := neg h (eq568 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1483 (r : Model) : Yes (asgn r) (seeds 1483) :=
  moveClause r 1483 (sparseMask 0xfa046d) (by decide +kernel) fun h =>
  let h0 := neg h (eq568 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed1484 (r : Model) : Yes (asgn r) (seeds 1484) :=
  moveClause r 1484 (sparseMask 0xd900f9046e) (by decide +kernel) fun h =>
  let h0 := pos h (eq568 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1485 (r : Model) : Yes (asgn r) (seeds 1485) :=
  moveClause r 1485 (sparseMask 0x46d046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq568 r) rfl
  h0.1 h1

theorem seed1486 (r : Model) : Yes (asgn r) (seeds 1486) :=
  moveClause r 1486 (sparseMask 0x46b046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq567 r) rfl
  h0.2.1 h1

theorem seed1487 (r : Model) : Yes (asgn r) (seeds 1487) :=
  moveClause r 1487 (sparseMask 0x469046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq566 r) rfl
  h0.2.2.1 h1

theorem seed1488 (r : Model) : Yes (asgn r) (seeds 1488) :=
  moveClause r 1488 (sparseMask 0x467046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq565 r) rfl
  h0.2.2.2.1 h1

theorem seed1489 (r : Model) : Yes (asgn r) (seeds 1489) :=
  moveClause r 1489 (sparseMask 0x465046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq564 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1490 (r : Model) : Yes (asgn r) (seeds 1490) :=
  moveClause r 1490 (sparseMask 0x463046f) (by decide +kernel) fun h =>
  let h0 := neg h (eq569 r) rfl
  let h1 := neg h (eq563 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1491 (r : Model) : Yes (asgn r) (seeds 1491) :=
  moveClause r 1491 (sparseMask 0x46404660468046a046c046e0470) (by decide +kernel) fun h =>
  let h0 := pos h (eq569 r) rfl
  let h1 := pos h (eq568 r) rfl
  let h2 := pos h (eq567 r) rfl
  let h3 := pos h (eq566 r) rfl
  let h4 := pos h (eq565 r) rfl
  let h5 := pos h (eq564 r) rfl
  let h6 := pos h (eq563 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1492 (r : Model) : Yes (asgn r) (seeds 1492) :=
  moveClause r 1492 (sparseMask 0x45d0470) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := pos h (eq569 r) rfl
  h1 ⟨(fun x : q568 r => r.q.forward 3 4 10 h0 x.1 (swap r 4 10 x.2)),(fun x : q567 r => r.q.forward 3 4 9 h0 x.1 (swap r 4 9 x.2)),(fun x : q566 r => r.q.forward 3 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q565 r => r.q.forward 3 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q564 r => r.q.forward 3 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q563 r => r.q.forward 3 4 5 h0 x.1 (swap r 4 5 x.2))⟩

theorem seed1493 (r : Model) : Yes (asgn r) (seeds 1493) :=
  moveClause r 1493 (sparseMask 0x1000471) (by decide +kernel) fun h =>
  let h0 := neg h (eq570 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed1494 (r : Model) : Yes (asgn r) (seeds 1494) :=
  moveClause r 1494 (sparseMask 0x4020471) (by decide +kernel) fun h =>
  let h0 := neg h (eq570 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.2

theorem seed1495 (r : Model) : Yes (asgn r) (seeds 1495) :=
  moveClause r 1495 (sparseMask 0xff04010472) (by decide +kernel) fun h =>
  let h0 := pos h (eq570 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq514 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1496 (r : Model) : Yes (asgn r) (seeds 1496) :=
  moveClause r 1496 (sparseMask 0x1040473) (by decide +kernel) fun h =>
  let h0 := neg h (eq571 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed1497 (r : Model) : Yes (asgn r) (seeds 1497) :=
  moveClause r 1497 (sparseMask 0x4080473) (by decide +kernel) fun h =>
  let h0 := neg h (eq571 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.2

theorem seed1498 (r : Model) : Yes (asgn r) (seeds 1498) :=
  moveClause r 1498 (sparseMask 0x10304070474) (by decide +kernel) fun h =>
  let h0 := pos h (eq571 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq517 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1499 (r : Model) : Yes (asgn r) (seeds 1499) :=
  moveClause r 1499 (sparseMask 0x1080475) (by decide +kernel) fun h =>
  let h0 := neg h (eq572 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed1500 (r : Model) : Yes (asgn r) (seeds 1500) :=
  moveClause r 1500 (sparseMask 0x40e0475) (by decide +kernel) fun h =>
  let h0 := neg h (eq572 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1501 (r : Model) : Yes (asgn r) (seeds 1501) :=
  moveClause r 1501 (sparseMask 0x107040d0476) (by decide +kernel) fun h =>
  let h0 := pos h (eq572 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1502 (r : Model) : Yes (asgn r) (seeds 1502) :=
  moveClause r 1502 (sparseMask 0x10c0477) (by decide +kernel) fun h =>
  let h0 := neg h (eq573 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed1503 (r : Model) : Yes (asgn r) (seeds 1503) :=
  moveClause r 1503 (sparseMask 0x4140477) (by decide +kernel) fun h =>
  let h0 := neg h (eq573 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1504 (r : Model) : Yes (asgn r) (seeds 1504) :=
  moveClause r 1504 (sparseMask 0x10b04130478) (by decide +kernel) fun h =>
  let h0 := pos h (eq573 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1505 (r : Model) : Yes (asgn r) (seeds 1505) :=
  moveClause r 1505 (sparseMask 0x1100479) (by decide +kernel) fun h =>
  let h0 := neg h (eq574 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed1506 (r : Model) : Yes (asgn r) (seeds 1506) :=
  moveClause r 1506 (sparseMask 0x41a0479) (by decide +kernel) fun h =>
  let h0 := neg h (eq574 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1507 (r : Model) : Yes (asgn r) (seeds 1507) :=
  moveClause r 1507 (sparseMask 0x10f0419047a) (by decide +kernel) fun h =>
  let h0 := pos h (eq574 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1508 (r : Model) : Yes (asgn r) (seeds 1508) :=
  moveClause r 1508 (sparseMask 0x114047b) (by decide +kernel) fun h =>
  let h0 := neg h (eq575 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed1509 (r : Model) : Yes (asgn r) (seeds 1509) :=
  moveClause r 1509 (sparseMask 0x420047b) (by decide +kernel) fun h =>
  let h0 := neg h (eq575 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1510 (r : Model) : Yes (asgn r) (seeds 1510) :=
  moveClause r 1510 (sparseMask 0x113041f047c) (by decide +kernel) fun h =>
  let h0 := pos h (eq575 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1511 (r : Model) : Yes (asgn r) (seeds 1511) :=
  moveClause r 1511 (sparseMask 0x47b047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq575 r) rfl
  h0.1 h1

theorem seed1512 (r : Model) : Yes (asgn r) (seeds 1512) :=
  moveClause r 1512 (sparseMask 0x479047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq574 r) rfl
  h0.2.1 h1

theorem seed1513 (r : Model) : Yes (asgn r) (seeds 1513) :=
  moveClause r 1513 (sparseMask 0x477047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq573 r) rfl
  h0.2.2.1 h1

theorem seed1514 (r : Model) : Yes (asgn r) (seeds 1514) :=
  moveClause r 1514 (sparseMask 0x475047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq572 r) rfl
  h0.2.2.2.1 h1

theorem seed1515 (r : Model) : Yes (asgn r) (seeds 1515) :=
  moveClause r 1515 (sparseMask 0x473047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq571 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1516 (r : Model) : Yes (asgn r) (seeds 1516) :=
  moveClause r 1516 (sparseMask 0x471047d) (by decide +kernel) fun h =>
  let h0 := neg h (eq576 r) rfl
  let h1 := neg h (eq570 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1517 (r : Model) : Yes (asgn r) (seeds 1517) :=
  moveClause r 1517 (sparseMask 0x472047404760478047a047c047e) (by decide +kernel) fun h =>
  let h0 := pos h (eq576 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq572 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1518 (r : Model) : Yes (asgn r) (seeds 1518) :=
  moveClause r 1518 (sparseMask 0x45d047e) (by decide +kernel) fun h =>
  let h0 := neg h (eq560 r) rfl
  let h1 := pos h (eq576 r) rfl
  h1 ⟨(fun x : q575 r => r.q.back 3 4 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q574 r => r.q.back 3 4 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q573 r => r.q.back 3 4 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q572 r => r.q.back 3 4 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩),(fun x : q571 r => r.q.back 3 4 6 h0 x.1 ⟨(swap r 3 6 x.2.2),x.2.1⟩),(fun x : q570 r => r.q.back 3 4 5 h0 x.1 ⟨(swap r 3 5 x.2.2),x.2.1⟩)⟩

theorem seed1519 (r : Model) : Yes (asgn r) (seeds 1519) :=
  moveClause r 1519 (sparseMask 0xac03ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 ((r.q.sub 3 5 h0))

theorem seed1520 (r : Model) : Yes (asgn r) (seeds 1520) :=
  moveClause r 1520 (sparseMask 0x3ff047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq577 r) rfl
  r.q.asymm 3 5 h0 h1

theorem seed1521 (r : Model) : Yes (asgn r) (seeds 1521) :=
  moveClause r 1521 (sparseMask 0xca0481) (by decide +kernel) fun h =>
  let h0 := neg h (eq578 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1522 (r : Model) : Yes (asgn r) (seeds 1522) :=
  moveClause r 1522 (sparseMask 0x11c0481) (by decide +kernel) fun h =>
  let h0 := neg h (eq578 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed1523 (r : Model) : Yes (asgn r) (seeds 1523) :=
  moveClause r 1523 (sparseMask 0xc9011b0482) (by decide +kernel) fun h =>
  let h0 := pos h (eq578 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1524 (r : Model) : Yes (asgn r) (seeds 1524) :=
  moveClause r 1524 (sparseMask 0xce0483) (by decide +kernel) fun h =>
  let h0 := neg h (eq579 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1525 (r : Model) : Yes (asgn r) (seeds 1525) :=
  moveClause r 1525 (sparseMask 0x1200483) (by decide +kernel) fun h =>
  let h0 := neg h (eq579 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed1526 (r : Model) : Yes (asgn r) (seeds 1526) :=
  moveClause r 1526 (sparseMask 0xcd011f0484) (by decide +kernel) fun h =>
  let h0 := pos h (eq579 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1527 (r : Model) : Yes (asgn r) (seeds 1527) :=
  moveClause r 1527 (sparseMask 0xd20485) (by decide +kernel) fun h =>
  let h0 := neg h (eq580 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1528 (r : Model) : Yes (asgn r) (seeds 1528) :=
  moveClause r 1528 (sparseMask 0x1240485) (by decide +kernel) fun h =>
  let h0 := neg h (eq580 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed1529 (r : Model) : Yes (asgn r) (seeds 1529) :=
  moveClause r 1529 (sparseMask 0xd101230486) (by decide +kernel) fun h =>
  let h0 := pos h (eq580 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1530 (r : Model) : Yes (asgn r) (seeds 1530) :=
  moveClause r 1530 (sparseMask 0xd60487) (by decide +kernel) fun h =>
  let h0 := neg h (eq581 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1531 (r : Model) : Yes (asgn r) (seeds 1531) :=
  moveClause r 1531 (sparseMask 0x1280487) (by decide +kernel) fun h =>
  let h0 := neg h (eq581 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed1532 (r : Model) : Yes (asgn r) (seeds 1532) :=
  moveClause r 1532 (sparseMask 0xd501270488) (by decide +kernel) fun h =>
  let h0 := pos h (eq581 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1533 (r : Model) : Yes (asgn r) (seeds 1533) :=
  moveClause r 1533 (sparseMask 0xda0489) (by decide +kernel) fun h =>
  let h0 := neg h (eq582 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1534 (r : Model) : Yes (asgn r) (seeds 1534) :=
  moveClause r 1534 (sparseMask 0x12c0489) (by decide +kernel) fun h =>
  let h0 := neg h (eq582 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed1535 (r : Model) : Yes (asgn r) (seeds 1535) :=
  moveClause r 1535 (sparseMask 0xd9012b048a) (by decide +kernel) fun h =>
  let h0 := pos h (eq582 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1536 (r : Model) : Yes (asgn r) (seeds 1536) :=
  moveClause r 1536 (sparseMask 0x489048b) (by decide +kernel) fun h =>
  let h0 := neg h (eq583 r) rfl
  let h1 := neg h (eq582 r) rfl
  h0.1 h1

theorem seed1537 (r : Model) : Yes (asgn r) (seeds 1537) :=
  moveClause r 1537 (sparseMask 0x487048b) (by decide +kernel) fun h =>
  let h0 := neg h (eq583 r) rfl
  let h1 := neg h (eq581 r) rfl
  h0.2.1 h1

theorem seed1538 (r : Model) : Yes (asgn r) (seeds 1538) :=
  moveClause r 1538 (sparseMask 0x485048b) (by decide +kernel) fun h =>
  let h0 := neg h (eq583 r) rfl
  let h1 := neg h (eq580 r) rfl
  h0.2.2.1 h1

theorem seed1539 (r : Model) : Yes (asgn r) (seeds 1539) :=
  moveClause r 1539 (sparseMask 0x483048b) (by decide +kernel) fun h =>
  let h0 := neg h (eq583 r) rfl
  let h1 := neg h (eq579 r) rfl
  h0.2.2.2.1 h1

theorem seed1540 (r : Model) : Yes (asgn r) (seeds 1540) :=
  moveClause r 1540 (sparseMask 0x481048b) (by decide +kernel) fun h =>
  let h0 := neg h (eq583 r) rfl
  let h1 := neg h (eq578 r) rfl
  h0.2.2.2.2 h1

theorem seed1541 (r : Model) : Yes (asgn r) (seeds 1541) :=
  moveClause r 1541 (sparseMask 0x482048404860488048a048c) (by decide +kernel) fun h =>
  let h0 := pos h (eq583 r) rfl
  let h1 := pos h (eq582 r) rfl
  let h2 := pos h (eq581 r) rfl
  let h3 := pos h (eq580 r) rfl
  let h4 := pos h (eq579 r) rfl
  let h5 := pos h (eq578 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1542 (r : Model) : Yes (asgn r) (seeds 1542) :=
  moveClause r 1542 (sparseMask 0x3ff048c) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := pos h (eq583 r) rfl
  h1 ⟨(fun x : q582 r => r.q.forward 3 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q581 r => r.q.forward 3 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q580 r => r.q.forward 3 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q579 r => r.q.forward 3 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q578 r => r.q.forward 3 5 6 h0 x.1 (swap r 5 6 x.2))⟩

theorem seed1543 (r : Model) : Yes (asgn r) (seeds 1543) :=
  moveClause r 1543 (sparseMask 0x132048d) (by decide +kernel) fun h =>
  let h0 := neg h (eq584 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed1544 (r : Model) : Yes (asgn r) (seeds 1544) :=
  moveClause r 1544 (sparseMask 0x408048d) (by decide +kernel) fun h =>
  let h0 := neg h (eq584 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.2

theorem seed1545 (r : Model) : Yes (asgn r) (seeds 1545) :=
  moveClause r 1545 (sparseMask 0x1310407048e) (by decide +kernel) fun h =>
  let h0 := pos h (eq584 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq517 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1546 (r : Model) : Yes (asgn r) (seeds 1546) :=
  moveClause r 1546 (sparseMask 0x136048f) (by decide +kernel) fun h =>
  let h0 := neg h (eq585 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed1547 (r : Model) : Yes (asgn r) (seeds 1547) :=
  moveClause r 1547 (sparseMask 0x40e048f) (by decide +kernel) fun h =>
  let h0 := neg h (eq585 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1548 (r : Model) : Yes (asgn r) (seeds 1548) :=
  moveClause r 1548 (sparseMask 0x135040d0490) (by decide +kernel) fun h =>
  let h0 := pos h (eq585 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1549 (r : Model) : Yes (asgn r) (seeds 1549) :=
  moveClause r 1549 (sparseMask 0x13a0491) (by decide +kernel) fun h =>
  let h0 := neg h (eq586 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed1550 (r : Model) : Yes (asgn r) (seeds 1550) :=
  moveClause r 1550 (sparseMask 0x4140491) (by decide +kernel) fun h =>
  let h0 := neg h (eq586 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1551 (r : Model) : Yes (asgn r) (seeds 1551) :=
  moveClause r 1551 (sparseMask 0x13904130492) (by decide +kernel) fun h =>
  let h0 := pos h (eq586 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1552 (r : Model) : Yes (asgn r) (seeds 1552) :=
  moveClause r 1552 (sparseMask 0x13e0493) (by decide +kernel) fun h =>
  let h0 := neg h (eq587 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed1553 (r : Model) : Yes (asgn r) (seeds 1553) :=
  moveClause r 1553 (sparseMask 0x41a0493) (by decide +kernel) fun h =>
  let h0 := neg h (eq587 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1554 (r : Model) : Yes (asgn r) (seeds 1554) :=
  moveClause r 1554 (sparseMask 0x13d04190494) (by decide +kernel) fun h =>
  let h0 := pos h (eq587 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1555 (r : Model) : Yes (asgn r) (seeds 1555) :=
  moveClause r 1555 (sparseMask 0x1420495) (by decide +kernel) fun h =>
  let h0 := neg h (eq588 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed1556 (r : Model) : Yes (asgn r) (seeds 1556) :=
  moveClause r 1556 (sparseMask 0x4200495) (by decide +kernel) fun h =>
  let h0 := neg h (eq588 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1557 (r : Model) : Yes (asgn r) (seeds 1557) :=
  moveClause r 1557 (sparseMask 0x141041f0496) (by decide +kernel) fun h =>
  let h0 := pos h (eq588 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1558 (r : Model) : Yes (asgn r) (seeds 1558) :=
  moveClause r 1558 (sparseMask 0x4950497) (by decide +kernel) fun h =>
  let h0 := neg h (eq589 r) rfl
  let h1 := neg h (eq588 r) rfl
  h0.1 h1

theorem seed1559 (r : Model) : Yes (asgn r) (seeds 1559) :=
  moveClause r 1559 (sparseMask 0x4930497) (by decide +kernel) fun h =>
  let h0 := neg h (eq589 r) rfl
  let h1 := neg h (eq587 r) rfl
  h0.2.1 h1

theorem seed1560 (r : Model) : Yes (asgn r) (seeds 1560) :=
  moveClause r 1560 (sparseMask 0x4910497) (by decide +kernel) fun h =>
  let h0 := neg h (eq589 r) rfl
  let h1 := neg h (eq586 r) rfl
  h0.2.2.1 h1

theorem seed1561 (r : Model) : Yes (asgn r) (seeds 1561) :=
  moveClause r 1561 (sparseMask 0x48f0497) (by decide +kernel) fun h =>
  let h0 := neg h (eq589 r) rfl
  let h1 := neg h (eq585 r) rfl
  h0.2.2.2.1 h1

theorem seed1562 (r : Model) : Yes (asgn r) (seeds 1562) :=
  moveClause r 1562 (sparseMask 0x48d0497) (by decide +kernel) fun h =>
  let h0 := neg h (eq589 r) rfl
  let h1 := neg h (eq584 r) rfl
  h0.2.2.2.2 h1

theorem seed1563 (r : Model) : Yes (asgn r) (seeds 1563) :=
  moveClause r 1563 (sparseMask 0x48e04900492049404960498) (by decide +kernel) fun h =>
  let h0 := pos h (eq589 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq586 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1564 (r : Model) : Yes (asgn r) (seeds 1564) :=
  moveClause r 1564 (sparseMask 0x3ff0498) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := pos h (eq589 r) rfl
  h1 ⟨(fun x : q588 r => r.q.back 3 5 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q587 r => r.q.back 3 5 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q586 r => r.q.back 3 5 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q585 r => r.q.back 3 5 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩),(fun x : q584 r => r.q.back 3 5 6 h0 x.1 ⟨(swap r 3 6 x.2.2),x.2.1⟩)⟩

theorem seed1565 (r : Model) : Yes (asgn r) (seeds 1565) :=
  moveClause r 1565 (sparseMask 0xb00405) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 ((r.q.sub 3 6 h0))

theorem seed1566 (r : Model) : Yes (asgn r) (seeds 1566) :=
  moveClause r 1566 (sparseMask 0x4050499) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq590 r) rfl
  r.q.asymm 3 6 h0 h1

theorem seed1567 (r : Model) : Yes (asgn r) (seeds 1567) :=
  moveClause r 1567 (sparseMask 0xc6049b) (by decide +kernel) fun h =>
  let h0 := neg h (eq591 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1568 (r : Model) : Yes (asgn r) (seeds 1568) :=
  moveClause r 1568 (sparseMask 0x11c049b) (by decide +kernel) fun h =>
  let h0 := neg h (eq591 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed1569 (r : Model) : Yes (asgn r) (seeds 1569) :=
  moveClause r 1569 (sparseMask 0xc5011b049c) (by decide +kernel) fun h =>
  let h0 := pos h (eq591 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1570 (r : Model) : Yes (asgn r) (seeds 1570) :=
  moveClause r 1570 (sparseMask 0xce049d) (by decide +kernel) fun h =>
  let h0 := neg h (eq592 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1571 (r : Model) : Yes (asgn r) (seeds 1571) :=
  moveClause r 1571 (sparseMask 0x14c049d) (by decide +kernel) fun h =>
  let h0 := neg h (eq592 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed1572 (r : Model) : Yes (asgn r) (seeds 1572) :=
  moveClause r 1572 (sparseMask 0xcd014b049e) (by decide +kernel) fun h =>
  let h0 := pos h (eq592 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1573 (r : Model) : Yes (asgn r) (seeds 1573) :=
  moveClause r 1573 (sparseMask 0xd2049f) (by decide +kernel) fun h =>
  let h0 := neg h (eq593 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1574 (r : Model) : Yes (asgn r) (seeds 1574) :=
  moveClause r 1574 (sparseMask 0x150049f) (by decide +kernel) fun h =>
  let h0 := neg h (eq593 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed1575 (r : Model) : Yes (asgn r) (seeds 1575) :=
  moveClause r 1575 (sparseMask 0xd1014f04a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq593 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1576 (r : Model) : Yes (asgn r) (seeds 1576) :=
  moveClause r 1576 (sparseMask 0xd604a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq594 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1577 (r : Model) : Yes (asgn r) (seeds 1577) :=
  moveClause r 1577 (sparseMask 0x15404a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq594 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed1578 (r : Model) : Yes (asgn r) (seeds 1578) :=
  moveClause r 1578 (sparseMask 0xd5015304a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq594 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1579 (r : Model) : Yes (asgn r) (seeds 1579) :=
  moveClause r 1579 (sparseMask 0xda04a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq595 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1580 (r : Model) : Yes (asgn r) (seeds 1580) :=
  moveClause r 1580 (sparseMask 0x15804a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq595 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed1581 (r : Model) : Yes (asgn r) (seeds 1581) :=
  moveClause r 1581 (sparseMask 0xd9015704a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq595 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1582 (r : Model) : Yes (asgn r) (seeds 1582) :=
  moveClause r 1582 (sparseMask 0x4a304a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq596 r) rfl
  let h1 := neg h (eq595 r) rfl
  h0.1 h1

theorem seed1583 (r : Model) : Yes (asgn r) (seeds 1583) :=
  moveClause r 1583 (sparseMask 0x4a104a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq596 r) rfl
  let h1 := neg h (eq594 r) rfl
  h0.2.1 h1

theorem seed1584 (r : Model) : Yes (asgn r) (seeds 1584) :=
  moveClause r 1584 (sparseMask 0x49f04a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq596 r) rfl
  let h1 := neg h (eq593 r) rfl
  h0.2.2.1 h1

theorem seed1585 (r : Model) : Yes (asgn r) (seeds 1585) :=
  moveClause r 1585 (sparseMask 0x49d04a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq596 r) rfl
  let h1 := neg h (eq592 r) rfl
  h0.2.2.2.1 h1

theorem seed1586 (r : Model) : Yes (asgn r) (seeds 1586) :=
  moveClause r 1586 (sparseMask 0x49b04a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq596 r) rfl
  let h1 := neg h (eq591 r) rfl
  h0.2.2.2.2 h1

theorem seed1587 (r : Model) : Yes (asgn r) (seeds 1587) :=
  moveClause r 1587 (sparseMask 0x49c049e04a004a204a404a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq596 r) rfl
  let h1 := pos h (eq595 r) rfl
  let h2 := pos h (eq594 r) rfl
  let h3 := pos h (eq593 r) rfl
  let h4 := pos h (eq592 r) rfl
  let h5 := pos h (eq591 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1588 (r : Model) : Yes (asgn r) (seeds 1588) :=
  moveClause r 1588 (sparseMask 0x40504a6) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := pos h (eq596 r) rfl
  h1 ⟨(fun x : q595 r => r.q.forward 3 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q594 r => r.q.forward 3 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q593 r => r.q.forward 3 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q592 r => r.q.forward 3 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q591 r => r.q.forward 3 6 5 h0 x.1 x.2)⟩

theorem seed1589 (r : Model) : Yes (asgn r) (seeds 1589) :=
  moveClause r 1589 (sparseMask 0x15e04a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq597 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed1590 (r : Model) : Yes (asgn r) (seeds 1590) :=
  moveClause r 1590 (sparseMask 0x40e04a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq597 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1591 (r : Model) : Yes (asgn r) (seeds 1591) :=
  moveClause r 1591 (sparseMask 0x15d040d04a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq597 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1592 (r : Model) : Yes (asgn r) (seeds 1592) :=
  moveClause r 1592 (sparseMask 0x16204a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq598 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed1593 (r : Model) : Yes (asgn r) (seeds 1593) :=
  moveClause r 1593 (sparseMask 0x41404a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq598 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1594 (r : Model) : Yes (asgn r) (seeds 1594) :=
  moveClause r 1594 (sparseMask 0x161041304aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq598 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1595 (r : Model) : Yes (asgn r) (seeds 1595) :=
  moveClause r 1595 (sparseMask 0x16604ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq599 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed1596 (r : Model) : Yes (asgn r) (seeds 1596) :=
  moveClause r 1596 (sparseMask 0x41a04ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq599 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1597 (r : Model) : Yes (asgn r) (seeds 1597) :=
  moveClause r 1597 (sparseMask 0x165041904ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq599 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1598 (r : Model) : Yes (asgn r) (seeds 1598) :=
  moveClause r 1598 (sparseMask 0x16a04ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq600 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed1599 (r : Model) : Yes (asgn r) (seeds 1599) :=
  moveClause r 1599 (sparseMask 0x42004ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq600 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1600 (r : Model) : Yes (asgn r) (seeds 1600) :=
  moveClause r 1600 (sparseMask 0x169041f04ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq600 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1601 (r : Model) : Yes (asgn r) (seeds 1601) :=
  moveClause r 1601 (sparseMask 0x4ad04af) (by decide +kernel) fun h =>
  let h0 := neg h (eq601 r) rfl
  let h1 := neg h (eq600 r) rfl
  h0.1 h1

theorem seed1602 (r : Model) : Yes (asgn r) (seeds 1602) :=
  moveClause r 1602 (sparseMask 0x4ab04af) (by decide +kernel) fun h =>
  let h0 := neg h (eq601 r) rfl
  let h1 := neg h (eq599 r) rfl
  h0.2.1 h1

theorem seed1603 (r : Model) : Yes (asgn r) (seeds 1603) :=
  moveClause r 1603 (sparseMask 0x4a904af) (by decide +kernel) fun h =>
  let h0 := neg h (eq601 r) rfl
  let h1 := neg h (eq598 r) rfl
  h0.2.2.1 h1

theorem seed1604 (r : Model) : Yes (asgn r) (seeds 1604) :=
  moveClause r 1604 (sparseMask 0x4a704af) (by decide +kernel) fun h =>
  let h0 := neg h (eq601 r) rfl
  let h1 := neg h (eq597 r) rfl
  h0.2.2.2 h1

theorem seed1605 (r : Model) : Yes (asgn r) (seeds 1605) :=
  moveClause r 1605 (sparseMask 0x4a804aa04ac04ae04b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq601 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq599 r) rfl
  let h3 := pos h (eq598 r) rfl
  let h4 := pos h (eq597 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed1606 (r : Model) : Yes (asgn r) (seeds 1606) :=
  moveClause r 1606 (sparseMask 0x40504b0) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := pos h (eq601 r) rfl
  h1 ⟨(fun x : q600 r => r.q.back 3 6 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q599 r => r.q.back 3 6 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q598 r => r.q.back 3 6 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q597 r => r.q.back 3 6 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩)⟩

theorem seed1607 (r : Model) : Yes (asgn r) (seeds 1607) :=
  moveClause r 1607 (sparseMask 0xb4040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 ((r.q.sub 3 7 h0))

theorem seed1608 (r : Model) : Yes (asgn r) (seeds 1608) :=
  moveClause r 1608 (sparseMask 0x40b04b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq602 r) rfl
  r.q.asymm 3 7 h0 h1

theorem seed1609 (r : Model) : Yes (asgn r) (seeds 1609) :=
  moveClause r 1609 (sparseMask 0xc604b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq603 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1610 (r : Model) : Yes (asgn r) (seeds 1610) :=
  moveClause r 1610 (sparseMask 0x12004b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq603 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed1611 (r : Model) : Yes (asgn r) (seeds 1611) :=
  moveClause r 1611 (sparseMask 0xc5011f04b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq603 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1612 (r : Model) : Yes (asgn r) (seeds 1612) :=
  moveClause r 1612 (sparseMask 0xca04b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq604 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1613 (r : Model) : Yes (asgn r) (seeds 1613) :=
  moveClause r 1613 (sparseMask 0x14c04b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq604 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed1614 (r : Model) : Yes (asgn r) (seeds 1614) :=
  moveClause r 1614 (sparseMask 0xc9014b04b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq604 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1615 (r : Model) : Yes (asgn r) (seeds 1615) :=
  moveClause r 1615 (sparseMask 0xd204b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq605 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1616 (r : Model) : Yes (asgn r) (seeds 1616) :=
  moveClause r 1616 (sparseMask 0x17604b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq605 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed1617 (r : Model) : Yes (asgn r) (seeds 1617) :=
  moveClause r 1617 (sparseMask 0xd1017504b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq605 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1618 (r : Model) : Yes (asgn r) (seeds 1618) :=
  moveClause r 1618 (sparseMask 0xd604b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq606 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1619 (r : Model) : Yes (asgn r) (seeds 1619) :=
  moveClause r 1619 (sparseMask 0x17a04b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq606 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

end ElevenFiveSAT
