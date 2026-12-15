import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6480 (r : Model) : Yes (asgn r) (seeds 6480) :=
  moveClause r 6480 (sparseMask 0x1b0fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2025 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6481 (r : Model) : Yes (asgn r) (seeds 6481) :=
  moveClause r 6481 (sparseMask 0x7e0fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2025 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6482 (r : Model) : Yes (asgn r) (seeds 6482) :=
  moveClause r 6482 (sparseMask 0x10c0fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2025 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6483 (r : Model) : Yes (asgn r) (seeds 6483) :=
  moveClause r 6483 (sparseMask 0x210fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2026 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6484 (r : Model) : Yes (asgn r) (seeds 6484) :=
  moveClause r 6484 (sparseMask 0x820fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2026 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6485 (r : Model) : Yes (asgn r) (seeds 6485) :=
  moveClause r 6485 (sparseMask 0x1100fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2026 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6486 (r : Model) : Yes (asgn r) (seeds 6486) :=
  moveClause r 6486 (sparseMask 0x270fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2027 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6487 (r : Model) : Yes (asgn r) (seeds 6487) :=
  moveClause r 6487 (sparseMask 0x860fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2027 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6488 (r : Model) : Yes (asgn r) (seeds 6488) :=
  moveClause r 6488 (sparseMask 0x1140fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2027 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6491 (r : Model) : Yes (asgn r) (seeds 6491) :=
  moveClause r 6491 (sparseMask 0xf0fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2028 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed6492 (r : Model) : Yes (asgn r) (seeds 6492) :=
  moveClause r 6492 (sparseMask 0x760fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2028 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6493 (r : Model) : Yes (asgn r) (seeds 6493) :=
  moveClause r 6493 (sparseMask 0x1320fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2028 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6494 (r : Model) : Yes (asgn r) (seeds 6494) :=
  moveClause r 6494 (sparseMask 0x150fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2029 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed6495 (r : Model) : Yes (asgn r) (seeds 6495) :=
  moveClause r 6495 (sparseMask 0x7a0fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2029 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6496 (r : Model) : Yes (asgn r) (seeds 6496) :=
  moveClause r 6496 (sparseMask 0x1360fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2029 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed6497 (r : Model) : Yes (asgn r) (seeds 6497) :=
  moveClause r 6497 (sparseMask 0x1b0fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2030 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6498 (r : Model) : Yes (asgn r) (seeds 6498) :=
  moveClause r 6498 (sparseMask 0x7e0fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2030 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6499 (r : Model) : Yes (asgn r) (seeds 6499) :=
  moveClause r 6499 (sparseMask 0x13a0fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2030 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed6500 (r : Model) : Yes (asgn r) (seeds 6500) :=
  moveClause r 6500 (sparseMask 0x210fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2031 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6501 (r : Model) : Yes (asgn r) (seeds 6501) :=
  moveClause r 6501 (sparseMask 0x820fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2031 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6502 (r : Model) : Yes (asgn r) (seeds 6502) :=
  moveClause r 6502 (sparseMask 0x13e0fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2031 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed6503 (r : Model) : Yes (asgn r) (seeds 6503) :=
  moveClause r 6503 (sparseMask 0x270fd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2032 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6504 (r : Model) : Yes (asgn r) (seeds 6504) :=
  moveClause r 6504 (sparseMask 0x860fd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2032 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6505 (r : Model) : Yes (asgn r) (seeds 6505) :=
  moveClause r 6505 (sparseMask 0x1420fd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2032 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6507 (r : Model) : Yes (asgn r) (seeds 6507) :=
  moveClause r 6507 (sparseMask 0x1e302070391) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 1 6 h0 h1 h2

theorem seed6509 (r : Model) : Yes (asgn r) (seeds 6509) :=
  moveClause r 6509 (sparseMask 0x150fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2033 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed6510 (r : Model) : Yes (asgn r) (seeds 6510) :=
  moveClause r 6510 (sparseMask 0x7a0fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2033 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6511 (r : Model) : Yes (asgn r) (seeds 6511) :=
  moveClause r 6511 (sparseMask 0x15e0fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2033 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6512 (r : Model) : Yes (asgn r) (seeds 6512) :=
  moveClause r 6512 (sparseMask 0x1b0fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2034 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6513 (r : Model) : Yes (asgn r) (seeds 6513) :=
  moveClause r 6513 (sparseMask 0x7e0fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2034 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6514 (r : Model) : Yes (asgn r) (seeds 6514) :=
  moveClause r 6514 (sparseMask 0x1620fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2034 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6515 (r : Model) : Yes (asgn r) (seeds 6515) :=
  moveClause r 6515 (sparseMask 0x210fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2035 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6516 (r : Model) : Yes (asgn r) (seeds 6516) :=
  moveClause r 6516 (sparseMask 0x820fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2035 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6517 (r : Model) : Yes (asgn r) (seeds 6517) :=
  moveClause r 6517 (sparseMask 0x1660fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2035 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6518 (r : Model) : Yes (asgn r) (seeds 6518) :=
  moveClause r 6518 (sparseMask 0x270fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2036 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6519 (r : Model) : Yes (asgn r) (seeds 6519) :=
  moveClause r 6519 (sparseMask 0x860fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2036 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6520 (r : Model) : Yes (asgn r) (seeds 6520) :=
  moveClause r 6520 (sparseMask 0x16a0fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2036 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6522 (r : Model) : Yes (asgn r) (seeds 6522) :=
  moveClause r 6522 (sparseMask 0x1e9020703a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 1 7 h0 h1 h2

theorem seed6524 (r : Model) : Yes (asgn r) (seeds 6524) :=
  moveClause r 6524 (sparseMask 0x1b0fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2037 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6525 (r : Model) : Yes (asgn r) (seeds 6525) :=
  moveClause r 6525 (sparseMask 0x7e0fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2037 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6526 (r : Model) : Yes (asgn r) (seeds 6526) :=
  moveClause r 6526 (sparseMask 0x1840fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2037 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6527 (r : Model) : Yes (asgn r) (seeds 6527) :=
  moveClause r 6527 (sparseMask 0x210fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2038 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6528 (r : Model) : Yes (asgn r) (seeds 6528) :=
  moveClause r 6528 (sparseMask 0x820fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2038 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6529 (r : Model) : Yes (asgn r) (seeds 6529) :=
  moveClause r 6529 (sparseMask 0x1880fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2038 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6530 (r : Model) : Yes (asgn r) (seeds 6530) :=
  moveClause r 6530 (sparseMask 0x270fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2039 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6531 (r : Model) : Yes (asgn r) (seeds 6531) :=
  moveClause r 6531 (sparseMask 0x860fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2039 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6532 (r : Model) : Yes (asgn r) (seeds 6532) :=
  moveClause r 6532 (sparseMask 0x18c0fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2039 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6534 (r : Model) : Yes (asgn r) (seeds 6534) :=
  moveClause r 6534 (sparseMask 0x1ef020703bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq249 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 1 8 h0 h1 h2

theorem seed6536 (r : Model) : Yes (asgn r) (seeds 6536) :=
  moveClause r 6536 (sparseMask 0x210fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2040 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6537 (r : Model) : Yes (asgn r) (seeds 6537) :=
  moveClause r 6537 (sparseMask 0x820fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2040 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6538 (r : Model) : Yes (asgn r) (seeds 6538) :=
  moveClause r 6538 (sparseMask 0x1a40fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2040 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6539 (r : Model) : Yes (asgn r) (seeds 6539) :=
  moveClause r 6539 (sparseMask 0x270fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2041 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6540 (r : Model) : Yes (asgn r) (seeds 6540) :=
  moveClause r 6540 (sparseMask 0x860fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2041 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6541 (r : Model) : Yes (asgn r) (seeds 6541) :=
  moveClause r 6541 (sparseMask 0x1a80fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2041 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6543 (r : Model) : Yes (asgn r) (seeds 6543) :=
  moveClause r 6543 (sparseMask 0x1f5020703d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 1 9 h0 h1 h2

theorem seed6545 (r : Model) : Yes (asgn r) (seeds 6545) :=
  moveClause r 6545 (sparseMask 0x270fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2042 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6546 (r : Model) : Yes (asgn r) (seeds 6546) :=
  moveClause r 6546 (sparseMask 0x860fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2042 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6547 (r : Model) : Yes (asgn r) (seeds 6547) :=
  moveClause r 6547 (sparseMask 0x1be0fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2042 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6548 (r : Model) : Yes (asgn r) (seeds 6548) :=
  moveClause r 6548 (sparseMask 0x28008501bd0fe8) (by decide +kernel) fun h =>
  let h0 := pos h (eq2042 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := neg h (eq224 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed6550 (r : Model) : Yes (asgn r) (seeds 6550) :=
  moveClause r 6550 (sparseMask 0x1fb020703e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 1 10 h0 h1 h2

theorem seed6553 (r : Model) : Yes (asgn r) (seeds 6553) :=
  moveClause r 6553 (sparseMask 0x6b00a90333) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 3 0 h0 h1 h2

theorem seed6555 (r : Model) : Yes (asgn r) (seeds 6555) :=
  moveClause r 6555 (sparseMask 0x80fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2043 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6556 (r : Model) : Yes (asgn r) (seeds 6556) :=
  moveClause r 6556 (sparseMask 0x720fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2043 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed6557 (r : Model) : Yes (asgn r) (seeds 6557) :=
  moveClause r 6557 (sparseMask 0xe0feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2044 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6558 (r : Model) : Yes (asgn r) (seeds 6558) :=
  moveClause r 6558 (sparseMask 0x760feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2044 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6559 (r : Model) : Yes (asgn r) (seeds 6559) :=
  moveClause r 6559 (sparseMask 0x140fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2045 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6560 (r : Model) : Yes (asgn r) (seeds 6560) :=
  moveClause r 6560 (sparseMask 0x7a0fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2045 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6561 (r : Model) : Yes (asgn r) (seeds 6561) :=
  moveClause r 6561 (sparseMask 0x1a0fef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2046 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6562 (r : Model) : Yes (asgn r) (seeds 6562) :=
  moveClause r 6562 (sparseMask 0x7e0fef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2046 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6563 (r : Model) : Yes (asgn r) (seeds 6563) :=
  moveClause r 6563 (sparseMask 0xbb0ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2047 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6564 (r : Model) : Yes (asgn r) (seeds 6564) :=
  moveClause r 6564 (sparseMask 0x200ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2047 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6565 (r : Model) : Yes (asgn r) (seeds 6565) :=
  moveClause r 6565 (sparseMask 0x820ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2047 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6566 (r : Model) : Yes (asgn r) (seeds 6566) :=
  moveClause r 6566 (sparseMask 0xbf0ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2048 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6567 (r : Model) : Yes (asgn r) (seeds 6567) :=
  moveClause r 6567 (sparseMask 0x260ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2048 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6568 (r : Model) : Yes (asgn r) (seeds 6568) :=
  moveClause r 6568 (sparseMask 0x860ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2048 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6571 (r : Model) : Yes (asgn r) (seeds 6571) :=
  moveClause r 6571 (sparseMask 0x2e0ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2049 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed6572 (r : Model) : Yes (asgn r) (seeds 6572) :=
  moveClause r 6572 (sparseMask 0x720ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2049 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed6573 (r : Model) : Yes (asgn r) (seeds 6573) :=
  moveClause r 6573 (sparseMask 0x380ff7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2050 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed6574 (r : Model) : Yes (asgn r) (seeds 6574) :=
  moveClause r 6574 (sparseMask 0x760ff7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2050 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6575 (r : Model) : Yes (asgn r) (seeds 6575) :=
  moveClause r 6575 (sparseMask 0xb30ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2051 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed6576 (r : Model) : Yes (asgn r) (seeds 6576) :=
  moveClause r 6576 (sparseMask 0x420ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2051 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed6577 (r : Model) : Yes (asgn r) (seeds 6577) :=
  moveClause r 6577 (sparseMask 0x7a0ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2051 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6578 (r : Model) : Yes (asgn r) (seeds 6578) :=
  moveClause r 6578 (sparseMask 0xb70ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2052 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed6579 (r : Model) : Yes (asgn r) (seeds 6579) :=
  moveClause r 6579 (sparseMask 0x4c0ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2052 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed6580 (r : Model) : Yes (asgn r) (seeds 6580) :=
  moveClause r 6580 (sparseMask 0x7e0ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2052 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6581 (r : Model) : Yes (asgn r) (seeds 6581) :=
  moveClause r 6581 (sparseMask 0xbb0ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2053 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6582 (r : Model) : Yes (asgn r) (seeds 6582) :=
  moveClause r 6582 (sparseMask 0x560ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2053 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed6583 (r : Model) : Yes (asgn r) (seeds 6583) :=
  moveClause r 6583 (sparseMask 0x820ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2053 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6584 (r : Model) : Yes (asgn r) (seeds 6584) :=
  moveClause r 6584 (sparseMask 0xbf0fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2054 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6585 (r : Model) : Yes (asgn r) (seeds 6585) :=
  moveClause r 6585 (sparseMask 0x600fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2054 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6586 (r : Model) : Yes (asgn r) (seeds 6586) :=
  moveClause r 6586 (sparseMask 0x860fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2054 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6588 (r : Model) : Yes (asgn r) (seeds 6588) :=
  moveClause r 6588 (sparseMask 0x3330359045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 3 4 h0 h1 h2

theorem seed6590 (r : Model) : Yes (asgn r) (seeds 6590) :=
  moveClause r 6590 (sparseMask 0xab1001) (by decide +kernel) fun h =>
  let h0 := neg h (eq2055 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed6591 (r : Model) : Yes (asgn r) (seeds 6591) :=
  moveClause r 6591 (sparseMask 0x721001) (by decide +kernel) fun h =>
  let h0 := neg h (eq2055 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6592 (r : Model) : Yes (asgn r) (seeds 6592) :=
  moveClause r 6592 (sparseMask 0xaf1003) (by decide +kernel) fun h =>
  let h0 := neg h (eq2056 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed6593 (r : Model) : Yes (asgn r) (seeds 6593) :=
  moveClause r 6593 (sparseMask 0x761003) (by decide +kernel) fun h =>
  let h0 := neg h (eq2056 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6594 (r : Model) : Yes (asgn r) (seeds 6594) :=
  moveClause r 6594 (sparseMask 0x1041003) (by decide +kernel) fun h =>
  let h0 := neg h (eq2056 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed6595 (r : Model) : Yes (asgn r) (seeds 6595) :=
  moveClause r 6595 (sparseMask 0xb31005) (by decide +kernel) fun h =>
  let h0 := neg h (eq2057 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed6596 (r : Model) : Yes (asgn r) (seeds 6596) :=
  moveClause r 6596 (sparseMask 0x7a1005) (by decide +kernel) fun h =>
  let h0 := neg h (eq2057 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6597 (r : Model) : Yes (asgn r) (seeds 6597) :=
  moveClause r 6597 (sparseMask 0x1081005) (by decide +kernel) fun h =>
  let h0 := neg h (eq2057 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6598 (r : Model) : Yes (asgn r) (seeds 6598) :=
  moveClause r 6598 (sparseMask 0xb71007) (by decide +kernel) fun h =>
  let h0 := neg h (eq2058 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed6599 (r : Model) : Yes (asgn r) (seeds 6599) :=
  moveClause r 6599 (sparseMask 0x7e1007) (by decide +kernel) fun h =>
  let h0 := neg h (eq2058 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6600 (r : Model) : Yes (asgn r) (seeds 6600) :=
  moveClause r 6600 (sparseMask 0x10c1007) (by decide +kernel) fun h =>
  let h0 := neg h (eq2058 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6601 (r : Model) : Yes (asgn r) (seeds 6601) :=
  moveClause r 6601 (sparseMask 0xbb1009) (by decide +kernel) fun h =>
  let h0 := neg h (eq2059 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6602 (r : Model) : Yes (asgn r) (seeds 6602) :=
  moveClause r 6602 (sparseMask 0x821009) (by decide +kernel) fun h =>
  let h0 := neg h (eq2059 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6603 (r : Model) : Yes (asgn r) (seeds 6603) :=
  moveClause r 6603 (sparseMask 0x1101009) (by decide +kernel) fun h =>
  let h0 := neg h (eq2059 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6604 (r : Model) : Yes (asgn r) (seeds 6604) :=
  moveClause r 6604 (sparseMask 0xbf100b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2060 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6605 (r : Model) : Yes (asgn r) (seeds 6605) :=
  moveClause r 6605 (sparseMask 0x86100b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2060 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6606 (r : Model) : Yes (asgn r) (seeds 6606) :=
  moveClause r 6606 (sparseMask 0x114100b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2060 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6609 (r : Model) : Yes (asgn r) (seeds 6609) :=
  moveClause r 6609 (sparseMask 0x333037703ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 3 5 h0 h1 h2

theorem seed6611 (r : Model) : Yes (asgn r) (seeds 6611) :=
  moveClause r 6611 (sparseMask 0xaf100d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2061 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed6612 (r : Model) : Yes (asgn r) (seeds 6612) :=
  moveClause r 6612 (sparseMask 0x76100d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2061 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6613 (r : Model) : Yes (asgn r) (seeds 6613) :=
  moveClause r 6613 (sparseMask 0x132100d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2061 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6614 (r : Model) : Yes (asgn r) (seeds 6614) :=
  moveClause r 6614 (sparseMask 0xb3100f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2062 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed6615 (r : Model) : Yes (asgn r) (seeds 6615) :=
  moveClause r 6615 (sparseMask 0x7a100f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2062 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6616 (r : Model) : Yes (asgn r) (seeds 6616) :=
  moveClause r 6616 (sparseMask 0x136100f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2062 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed6617 (r : Model) : Yes (asgn r) (seeds 6617) :=
  moveClause r 6617 (sparseMask 0xb71011) (by decide +kernel) fun h =>
  let h0 := neg h (eq2063 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed6618 (r : Model) : Yes (asgn r) (seeds 6618) :=
  moveClause r 6618 (sparseMask 0x7e1011) (by decide +kernel) fun h =>
  let h0 := neg h (eq2063 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6619 (r : Model) : Yes (asgn r) (seeds 6619) :=
  moveClause r 6619 (sparseMask 0x13a1011) (by decide +kernel) fun h =>
  let h0 := neg h (eq2063 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed6620 (r : Model) : Yes (asgn r) (seeds 6620) :=
  moveClause r 6620 (sparseMask 0xbb1013) (by decide +kernel) fun h =>
  let h0 := neg h (eq2064 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6621 (r : Model) : Yes (asgn r) (seeds 6621) :=
  moveClause r 6621 (sparseMask 0x821013) (by decide +kernel) fun h =>
  let h0 := neg h (eq2064 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6622 (r : Model) : Yes (asgn r) (seeds 6622) :=
  moveClause r 6622 (sparseMask 0x13e1013) (by decide +kernel) fun h =>
  let h0 := neg h (eq2064 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed6623 (r : Model) : Yes (asgn r) (seeds 6623) :=
  moveClause r 6623 (sparseMask 0xbf1015) (by decide +kernel) fun h =>
  let h0 := neg h (eq2065 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6624 (r : Model) : Yes (asgn r) (seeds 6624) :=
  moveClause r 6624 (sparseMask 0x861015) (by decide +kernel) fun h =>
  let h0 := neg h (eq2065 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6625 (r : Model) : Yes (asgn r) (seeds 6625) :=
  moveClause r 6625 (sparseMask 0x1421015) (by decide +kernel) fun h =>
  let h0 := neg h (eq2065 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6628 (r : Model) : Yes (asgn r) (seeds 6628) :=
  moveClause r 6628 (sparseMask 0x33303910405) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 3 6 h0 h1 h2

theorem seed6630 (r : Model) : Yes (asgn r) (seeds 6630) :=
  moveClause r 6630 (sparseMask 0xb31017) (by decide +kernel) fun h =>
  let h0 := neg h (eq2066 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed6631 (r : Model) : Yes (asgn r) (seeds 6631) :=
  moveClause r 6631 (sparseMask 0x7a1017) (by decide +kernel) fun h =>
  let h0 := neg h (eq2066 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6632 (r : Model) : Yes (asgn r) (seeds 6632) :=
  moveClause r 6632 (sparseMask 0x15e1017) (by decide +kernel) fun h =>
  let h0 := neg h (eq2066 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6633 (r : Model) : Yes (asgn r) (seeds 6633) :=
  moveClause r 6633 (sparseMask 0xb71019) (by decide +kernel) fun h =>
  let h0 := neg h (eq2067 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed6634 (r : Model) : Yes (asgn r) (seeds 6634) :=
  moveClause r 6634 (sparseMask 0x7e1019) (by decide +kernel) fun h =>
  let h0 := neg h (eq2067 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6635 (r : Model) : Yes (asgn r) (seeds 6635) :=
  moveClause r 6635 (sparseMask 0x1621019) (by decide +kernel) fun h =>
  let h0 := neg h (eq2067 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6636 (r : Model) : Yes (asgn r) (seeds 6636) :=
  moveClause r 6636 (sparseMask 0xbb101b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2068 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6637 (r : Model) : Yes (asgn r) (seeds 6637) :=
  moveClause r 6637 (sparseMask 0x82101b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2068 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6638 (r : Model) : Yes (asgn r) (seeds 6638) :=
  moveClause r 6638 (sparseMask 0x166101b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2068 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6639 (r : Model) : Yes (asgn r) (seeds 6639) :=
  moveClause r 6639 (sparseMask 0xbf101d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2069 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6640 (r : Model) : Yes (asgn r) (seeds 6640) :=
  moveClause r 6640 (sparseMask 0x86101d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2069 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6641 (r : Model) : Yes (asgn r) (seeds 6641) :=
  moveClause r 6641 (sparseMask 0x16a101d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2069 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6644 (r : Model) : Yes (asgn r) (seeds 6644) :=
  moveClause r 6644 (sparseMask 0x33303a9040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 3 7 h0 h1 h2

theorem seed6646 (r : Model) : Yes (asgn r) (seeds 6646) :=
  moveClause r 6646 (sparseMask 0xb7101f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2070 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed6647 (r : Model) : Yes (asgn r) (seeds 6647) :=
  moveClause r 6647 (sparseMask 0x7e101f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2070 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6648 (r : Model) : Yes (asgn r) (seeds 6648) :=
  moveClause r 6648 (sparseMask 0x184101f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2070 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6649 (r : Model) : Yes (asgn r) (seeds 6649) :=
  moveClause r 6649 (sparseMask 0xbb1021) (by decide +kernel) fun h =>
  let h0 := neg h (eq2071 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6650 (r : Model) : Yes (asgn r) (seeds 6650) :=
  moveClause r 6650 (sparseMask 0x821021) (by decide +kernel) fun h =>
  let h0 := neg h (eq2071 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6651 (r : Model) : Yes (asgn r) (seeds 6651) :=
  moveClause r 6651 (sparseMask 0x1881021) (by decide +kernel) fun h =>
  let h0 := neg h (eq2071 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6652 (r : Model) : Yes (asgn r) (seeds 6652) :=
  moveClause r 6652 (sparseMask 0x8100bc01871022) (by decide +kernel) fun h =>
  let h0 := pos h (eq2071 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := neg h (eq197 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed6653 (r : Model) : Yes (asgn r) (seeds 6653) :=
  moveClause r 6653 (sparseMask 0xbf1023) (by decide +kernel) fun h =>
  let h0 := neg h (eq2072 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6654 (r : Model) : Yes (asgn r) (seeds 6654) :=
  moveClause r 6654 (sparseMask 0x861023) (by decide +kernel) fun h =>
  let h0 := neg h (eq2072 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6655 (r : Model) : Yes (asgn r) (seeds 6655) :=
  moveClause r 6655 (sparseMask 0x18c1023) (by decide +kernel) fun h =>
  let h0 := neg h (eq2072 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6658 (r : Model) : Yes (asgn r) (seeds 6658) :=
  moveClause r 6658 (sparseMask 0x33303bf0411) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 3 8 h0 h1 h2

end ElevenFiveSAT
