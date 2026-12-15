import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5400 (r : Model) : Yes (asgn r) (seeds 5400) :=
  moveClause r 5400 (sparseMask 0x220d31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1690 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5401 (r : Model) : Yes (asgn r) (seeds 5401) :=
  moveClause r 5401 (sparseMask 0x1660d31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1690 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5402 (r : Model) : Yes (asgn r) (seeds 5402) :=
  moveClause r 5402 (sparseMask 0x21005801650d32) (by decide +kernel) fun h =>
  let h0 := pos h (eq1690 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := neg h (eq180 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5403 (r : Model) : Yes (asgn r) (seeds 5403) :=
  moveClause r 5403 (sparseMask 0x610d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1691 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5404 (r : Model) : Yes (asgn r) (seeds 5404) :=
  moveClause r 5404 (sparseMask 0x280d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1691 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5405 (r : Model) : Yes (asgn r) (seeds 5405) :=
  moveClause r 5405 (sparseMask 0x16a0d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1691 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5406 (r : Model) : Yes (asgn r) (seeds 5406) :=
  moveClause r 5406 (sparseMask 0x27006201690d34) (by decide +kernel) fun h =>
  let h0 := pos h (eq1691 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := neg h (eq182 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5408 (r : Model) : Yes (asgn r) (seeds 5408) :=
  moveClause r 5408 (sparseMask 0x50045029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 0 7 h0 h1 h2

theorem seed5410 (r : Model) : Yes (asgn r) (seeds 5410) :=
  moveClause r 5410 (sparseMask 0x4d0d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1692 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed5411 (r : Model) : Yes (asgn r) (seeds 5411) :=
  moveClause r 5411 (sparseMask 0x1c0d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1692 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5412 (r : Model) : Yes (asgn r) (seeds 5412) :=
  moveClause r 5412 (sparseMask 0x1840d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1692 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5413 (r : Model) : Yes (asgn r) (seeds 5413) :=
  moveClause r 5413 (sparseMask 0x570d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1693 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed5414 (r : Model) : Yes (asgn r) (seeds 5414) :=
  moveClause r 5414 (sparseMask 0x220d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1693 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5415 (r : Model) : Yes (asgn r) (seeds 5415) :=
  moveClause r 5415 (sparseMask 0x1880d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1693 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5416 (r : Model) : Yes (asgn r) (seeds 5416) :=
  moveClause r 5416 (sparseMask 0x280d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1694 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5417 (r : Model) : Yes (asgn r) (seeds 5417) :=
  moveClause r 5417 (sparseMask 0x18c0d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1694 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5419 (r : Model) : Yes (asgn r) (seeds 5419) :=
  moveClause r 5419 (sparseMask 0x5004f02b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 0 8 h0 h1 h2

theorem seed5421 (r : Model) : Yes (asgn r) (seeds 5421) :=
  moveClause r 5421 (sparseMask 0x570d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1695 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed5422 (r : Model) : Yes (asgn r) (seeds 5422) :=
  moveClause r 5422 (sparseMask 0x220d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1695 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5423 (r : Model) : Yes (asgn r) (seeds 5423) :=
  moveClause r 5423 (sparseMask 0x1a40d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1695 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5424 (r : Model) : Yes (asgn r) (seeds 5424) :=
  moveClause r 5424 (sparseMask 0x610d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1696 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5425 (r : Model) : Yes (asgn r) (seeds 5425) :=
  moveClause r 5425 (sparseMask 0x280d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1696 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5426 (r : Model) : Yes (asgn r) (seeds 5426) :=
  moveClause r 5426 (sparseMask 0x1a80d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1696 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed5428 (r : Model) : Yes (asgn r) (seeds 5428) :=
  moveClause r 5428 (sparseMask 0x5005902c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.triangle 1 0 9 h0 h1 h2

theorem seed5430 (r : Model) : Yes (asgn r) (seeds 5430) :=
  moveClause r 5430 (sparseMask 0x610d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1697 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed5431 (r : Model) : Yes (asgn r) (seeds 5431) :=
  moveClause r 5431 (sparseMask 0x280d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1697 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5432 (r : Model) : Yes (asgn r) (seeds 5432) :=
  moveClause r 5432 (sparseMask 0x1be0d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1697 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5434 (r : Model) : Yes (asgn r) (seeds 5434) :=
  moveClause r 5434 (sparseMask 0x5006302d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4 r) rfl
  let h1 := neg h (eq51 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 0 10 h0 h1 h2

theorem seed5437 (r : Model) : Yes (asgn r) (seeds 5437) :=
  moveClause r 5437 (sparseMask 0x1006f0203) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq57 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.triangle 1 2 0 h0 h1 h2

theorem seed5439 (r : Model) : Yes (asgn r) (seeds 5439) :=
  moveClause r 5439 (sparseMask 0x710d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1698 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed5440 (r : Model) : Yes (asgn r) (seeds 5440) :=
  moveClause r 5440 (sparseMask 0x80d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1698 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed5441 (r : Model) : Yes (asgn r) (seeds 5441) :=
  moveClause r 5441 (sparseMask 0xe0d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1699 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed5442 (r : Model) : Yes (asgn r) (seeds 5442) :=
  moveClause r 5442 (sparseMask 0x100d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1699 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.2

theorem seed5443 (r : Model) : Yes (asgn r) (seeds 5443) :=
  moveClause r 5443 (sparseMask 0x140d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1700 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed5444 (r : Model) : Yes (asgn r) (seeds 5444) :=
  moveClause r 5444 (sparseMask 0x160d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1700 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.2

theorem seed5445 (r : Model) : Yes (asgn r) (seeds 5445) :=
  moveClause r 5445 (sparseMask 0x7d0d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1701 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5446 (r : Model) : Yes (asgn r) (seeds 5446) :=
  moveClause r 5446 (sparseMask 0x1a0d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1701 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5447 (r : Model) : Yes (asgn r) (seeds 5447) :=
  moveClause r 5447 (sparseMask 0x1c0d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1701 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5448 (r : Model) : Yes (asgn r) (seeds 5448) :=
  moveClause r 5448 (sparseMask 0x810d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1702 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5449 (r : Model) : Yes (asgn r) (seeds 5449) :=
  moveClause r 5449 (sparseMask 0x200d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1702 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5450 (r : Model) : Yes (asgn r) (seeds 5450) :=
  moveClause r 5450 (sparseMask 0x220d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1702 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5451 (r : Model) : Yes (asgn r) (seeds 5451) :=
  moveClause r 5451 (sparseMask 0x1f002100820d4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1702 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq18 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5452 (r : Model) : Yes (asgn r) (seeds 5452) :=
  moveClause r 5452 (sparseMask 0x850d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1703 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5453 (r : Model) : Yes (asgn r) (seeds 5453) :=
  moveClause r 5453 (sparseMask 0x260d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1703 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed5454 (r : Model) : Yes (asgn r) (seeds 5454) :=
  moveClause r 5454 (sparseMask 0x280d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1703 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed5456 (r : Model) : Yes (asgn r) (seeds 5456) :=
  moveClause r 5456 (sparseMask 0x20302290333) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 2 3 h0 h1 h2

theorem seed5458 (r : Model) : Yes (asgn r) (seeds 5458) :=
  moveClause r 5458 (sparseMask 0x710d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1704 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed5459 (r : Model) : Yes (asgn r) (seeds 5459) :=
  moveClause r 5459 (sparseMask 0xa0d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1704 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5460 (r : Model) : Yes (asgn r) (seeds 5460) :=
  moveClause r 5460 (sparseMask 0xc60d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1704 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5461 (r : Model) : Yes (asgn r) (seeds 5461) :=
  moveClause r 5461 (sparseMask 0x750d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1705 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed5462 (r : Model) : Yes (asgn r) (seeds 5462) :=
  moveClause r 5462 (sparseMask 0x100d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1705 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5463 (r : Model) : Yes (asgn r) (seeds 5463) :=
  moveClause r 5463 (sparseMask 0xca0d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1705 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5464 (r : Model) : Yes (asgn r) (seeds 5464) :=
  moveClause r 5464 (sparseMask 0x790d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1706 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed5465 (r : Model) : Yes (asgn r) (seeds 5465) :=
  moveClause r 5465 (sparseMask 0x160d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1706 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5466 (r : Model) : Yes (asgn r) (seeds 5466) :=
  moveClause r 5466 (sparseMask 0xce0d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1706 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5467 (r : Model) : Yes (asgn r) (seeds 5467) :=
  moveClause r 5467 (sparseMask 0x7d0d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1707 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5468 (r : Model) : Yes (asgn r) (seeds 5468) :=
  moveClause r 5468 (sparseMask 0x1c0d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1707 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5469 (r : Model) : Yes (asgn r) (seeds 5469) :=
  moveClause r 5469 (sparseMask 0xd20d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1707 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5470 (r : Model) : Yes (asgn r) (seeds 5470) :=
  moveClause r 5470 (sparseMask 0x810d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1708 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5471 (r : Model) : Yes (asgn r) (seeds 5471) :=
  moveClause r 5471 (sparseMask 0x220d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1708 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5472 (r : Model) : Yes (asgn r) (seeds 5472) :=
  moveClause r 5472 (sparseMask 0xd60d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1708 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5473 (r : Model) : Yes (asgn r) (seeds 5473) :=
  moveClause r 5473 (sparseMask 0x850d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1709 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5474 (r : Model) : Yes (asgn r) (seeds 5474) :=
  moveClause r 5474 (sparseMask 0x280d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1709 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5475 (r : Model) : Yes (asgn r) (seeds 5475) :=
  moveClause r 5475 (sparseMask 0xda0d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1709 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5478 (r : Model) : Yes (asgn r) (seeds 5478) :=
  moveClause r 5478 (sparseMask 0x203024b0355) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq428 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 2 4 h0 h1 h2

theorem seed5480 (r : Model) : Yes (asgn r) (seeds 5480) :=
  moveClause r 5480 (sparseMask 0x710d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1710 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed5481 (r : Model) : Yes (asgn r) (seeds 5481) :=
  moveClause r 5481 (sparseMask 0xa0d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1710 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5482 (r : Model) : Yes (asgn r) (seeds 5482) :=
  moveClause r 5482 (sparseMask 0x1000d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1710 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5483 (r : Model) : Yes (asgn r) (seeds 5483) :=
  moveClause r 5483 (sparseMask 0x750d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1711 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed5484 (r : Model) : Yes (asgn r) (seeds 5484) :=
  moveClause r 5484 (sparseMask 0x100d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1711 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5485 (r : Model) : Yes (asgn r) (seeds 5485) :=
  moveClause r 5485 (sparseMask 0x1040d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1711 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5486 (r : Model) : Yes (asgn r) (seeds 5486) :=
  moveClause r 5486 (sparseMask 0x790d5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1712 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed5487 (r : Model) : Yes (asgn r) (seeds 5487) :=
  moveClause r 5487 (sparseMask 0x160d5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1712 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5488 (r : Model) : Yes (asgn r) (seeds 5488) :=
  moveClause r 5488 (sparseMask 0x1080d5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1712 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5489 (r : Model) : Yes (asgn r) (seeds 5489) :=
  moveClause r 5489 (sparseMask 0x7d0d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1713 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5490 (r : Model) : Yes (asgn r) (seeds 5490) :=
  moveClause r 5490 (sparseMask 0x1c0d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1713 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5491 (r : Model) : Yes (asgn r) (seeds 5491) :=
  moveClause r 5491 (sparseMask 0x10c0d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1713 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5492 (r : Model) : Yes (asgn r) (seeds 5492) :=
  moveClause r 5492 (sparseMask 0x810d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1714 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5493 (r : Model) : Yes (asgn r) (seeds 5493) :=
  moveClause r 5493 (sparseMask 0x220d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1714 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5494 (r : Model) : Yes (asgn r) (seeds 5494) :=
  moveClause r 5494 (sparseMask 0x1100d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1714 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5495 (r : Model) : Yes (asgn r) (seeds 5495) :=
  moveClause r 5495 (sparseMask 0x850d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1715 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5496 (r : Model) : Yes (asgn r) (seeds 5496) :=
  moveClause r 5496 (sparseMask 0x280d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1715 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5497 (r : Model) : Yes (asgn r) (seeds 5497) :=
  moveClause r 5497 (sparseMask 0x1140d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1715 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5500 (r : Model) : Yes (asgn r) (seeds 5500) :=
  moveClause r 5500 (sparseMask 0x203026902f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 2 5 h0 h1 h2

theorem seed5502 (r : Model) : Yes (asgn r) (seeds 5502) :=
  moveClause r 5502 (sparseMask 0x750d65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1716 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed5503 (r : Model) : Yes (asgn r) (seeds 5503) :=
  moveClause r 5503 (sparseMask 0x100d65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1716 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5504 (r : Model) : Yes (asgn r) (seeds 5504) :=
  moveClause r 5504 (sparseMask 0x1320d65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1716 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5505 (r : Model) : Yes (asgn r) (seeds 5505) :=
  moveClause r 5505 (sparseMask 0x790d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1717 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed5506 (r : Model) : Yes (asgn r) (seeds 5506) :=
  moveClause r 5506 (sparseMask 0x160d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1717 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5507 (r : Model) : Yes (asgn r) (seeds 5507) :=
  moveClause r 5507 (sparseMask 0x1360d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1717 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5508 (r : Model) : Yes (asgn r) (seeds 5508) :=
  moveClause r 5508 (sparseMask 0x7d0d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1718 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5509 (r : Model) : Yes (asgn r) (seeds 5509) :=
  moveClause r 5509 (sparseMask 0x1c0d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1718 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5510 (r : Model) : Yes (asgn r) (seeds 5510) :=
  moveClause r 5510 (sparseMask 0x13a0d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1718 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed5511 (r : Model) : Yes (asgn r) (seeds 5511) :=
  moveClause r 5511 (sparseMask 0x810d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1719 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5512 (r : Model) : Yes (asgn r) (seeds 5512) :=
  moveClause r 5512 (sparseMask 0x220d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1719 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5513 (r : Model) : Yes (asgn r) (seeds 5513) :=
  moveClause r 5513 (sparseMask 0x13e0d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1719 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5514 (r : Model) : Yes (asgn r) (seeds 5514) :=
  moveClause r 5514 (sparseMask 0x850d6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1720 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5515 (r : Model) : Yes (asgn r) (seeds 5515) :=
  moveClause r 5515 (sparseMask 0x280d6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1720 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5516 (r : Model) : Yes (asgn r) (seeds 5516) :=
  moveClause r 5516 (sparseMask 0x1420d6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1720 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5520 (r : Model) : Yes (asgn r) (seeds 5520) :=
  moveClause r 5520 (sparseMask 0x790d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1721 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed5521 (r : Model) : Yes (asgn r) (seeds 5521) :=
  moveClause r 5521 (sparseMask 0x160d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1721 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5522 (r : Model) : Yes (asgn r) (seeds 5522) :=
  moveClause r 5522 (sparseMask 0x15e0d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1721 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5523 (r : Model) : Yes (asgn r) (seeds 5523) :=
  moveClause r 5523 (sparseMask 0x7d0d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1722 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5524 (r : Model) : Yes (asgn r) (seeds 5524) :=
  moveClause r 5524 (sparseMask 0x1c0d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1722 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5525 (r : Model) : Yes (asgn r) (seeds 5525) :=
  moveClause r 5525 (sparseMask 0x1620d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1722 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5526 (r : Model) : Yes (asgn r) (seeds 5526) :=
  moveClause r 5526 (sparseMask 0x810d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1723 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5527 (r : Model) : Yes (asgn r) (seeds 5527) :=
  moveClause r 5527 (sparseMask 0x220d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1723 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5528 (r : Model) : Yes (asgn r) (seeds 5528) :=
  moveClause r 5528 (sparseMask 0x1660d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1723 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5529 (r : Model) : Yes (asgn r) (seeds 5529) :=
  moveClause r 5529 (sparseMask 0x850d75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1724 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5530 (r : Model) : Yes (asgn r) (seeds 5530) :=
  moveClause r 5530 (sparseMask 0x280d75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1724 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5531 (r : Model) : Yes (asgn r) (seeds 5531) :=
  moveClause r 5531 (sparseMask 0x16a0d75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1724 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5532 (r : Model) : Yes (asgn r) (seeds 5532) :=
  moveClause r 5532 (sparseMask 0x27008601690d76) (by decide +kernel) fun h =>
  let h0 := pos h (eq1724 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := neg h (eq182 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5535 (r : Model) : Yes (asgn r) (seeds 5535) :=
  moveClause r 5535 (sparseMask 0x203029b02fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 2 7 h0 h1 h2

theorem seed5537 (r : Model) : Yes (asgn r) (seeds 5537) :=
  moveClause r 5537 (sparseMask 0x7d0d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1725 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed5538 (r : Model) : Yes (asgn r) (seeds 5538) :=
  moveClause r 5538 (sparseMask 0x1c0d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1725 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5539 (r : Model) : Yes (asgn r) (seeds 5539) :=
  moveClause r 5539 (sparseMask 0x1840d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1725 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5540 (r : Model) : Yes (asgn r) (seeds 5540) :=
  moveClause r 5540 (sparseMask 0x220d79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1726 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5541 (r : Model) : Yes (asgn r) (seeds 5541) :=
  moveClause r 5541 (sparseMask 0x1880d79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1726 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5542 (r : Model) : Yes (asgn r) (seeds 5542) :=
  moveClause r 5542 (sparseMask 0x850d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1727 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5543 (r : Model) : Yes (asgn r) (seeds 5543) :=
  moveClause r 5543 (sparseMask 0x280d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1727 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5544 (r : Model) : Yes (asgn r) (seeds 5544) :=
  moveClause r 5544 (sparseMask 0x18c0d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1727 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5547 (r : Model) : Yes (asgn r) (seeds 5547) :=
  moveClause r 5547 (sparseMask 0x20302b10303) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 2 8 h0 h1 h2

theorem seed5549 (r : Model) : Yes (asgn r) (seeds 5549) :=
  moveClause r 5549 (sparseMask 0x810d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1728 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed5550 (r : Model) : Yes (asgn r) (seeds 5550) :=
  moveClause r 5550 (sparseMask 0x220d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1728 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5551 (r : Model) : Yes (asgn r) (seeds 5551) :=
  moveClause r 5551 (sparseMask 0x1a40d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1728 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5552 (r : Model) : Yes (asgn r) (seeds 5552) :=
  moveClause r 5552 (sparseMask 0x850d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1729 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5553 (r : Model) : Yes (asgn r) (seeds 5553) :=
  moveClause r 5553 (sparseMask 0x280d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1729 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5554 (r : Model) : Yes (asgn r) (seeds 5554) :=
  moveClause r 5554 (sparseMask 0x1a80d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1729 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed5558 (r : Model) : Yes (asgn r) (seeds 5558) :=
  moveClause r 5558 (sparseMask 0x850d81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1730 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed5559 (r : Model) : Yes (asgn r) (seeds 5559) :=
  moveClause r 5559 (sparseMask 0x280d81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1730 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5560 (r : Model) : Yes (asgn r) (seeds 5560) :=
  moveClause r 5560 (sparseMask 0x1be0d81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1730 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5563 (r : Model) : Yes (asgn r) (seeds 5563) :=
  moveClause r 5563 (sparseMask 0x20302d5030f) (by decide +kernel) fun h =>
  let h0 := neg h (eq259 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 2 10 h0 h1 h2

theorem seed5567 (r : Model) : Yes (asgn r) (seeds 5567) :=
  moveClause r 5567 (sparseMask 0x100a90225) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.triangle 1 3 0 h0 h1 h2

theorem seed5569 (r : Model) : Yes (asgn r) (seeds 5569) :=
  moveClause r 5569 (sparseMask 0x80d83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1731 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed5570 (r : Model) : Yes (asgn r) (seeds 5570) :=
  moveClause r 5570 (sparseMask 0xe0d85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1732 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed5571 (r : Model) : Yes (asgn r) (seeds 5571) :=
  moveClause r 5571 (sparseMask 0x140d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1733 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed5572 (r : Model) : Yes (asgn r) (seeds 5572) :=
  moveClause r 5572 (sparseMask 0x160d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1733 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.2

theorem seed5573 (r : Model) : Yes (asgn r) (seeds 5573) :=
  moveClause r 5573 (sparseMask 0xb70d89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1734 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5574 (r : Model) : Yes (asgn r) (seeds 5574) :=
  moveClause r 5574 (sparseMask 0x1a0d89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1734 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5575 (r : Model) : Yes (asgn r) (seeds 5575) :=
  moveClause r 5575 (sparseMask 0x1c0d89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1734 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5576 (r : Model) : Yes (asgn r) (seeds 5576) :=
  moveClause r 5576 (sparseMask 0xbb0d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1735 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5577 (r : Model) : Yes (asgn r) (seeds 5577) :=
  moveClause r 5577 (sparseMask 0x200d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1735 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5578 (r : Model) : Yes (asgn r) (seeds 5578) :=
  moveClause r 5578 (sparseMask 0x220d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1735 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5579 (r : Model) : Yes (asgn r) (seeds 5579) :=
  moveClause r 5579 (sparseMask 0xbf0d8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1736 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

end ElevenFiveSAT
