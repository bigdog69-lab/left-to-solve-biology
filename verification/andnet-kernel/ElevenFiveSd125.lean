import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22500 (r : Model) : Yes (asgn r) (seeds 22500) :=
  moveClause r 22500 (sparseMask 0x5740578057a057c057e3242) (by decide +kernel) fun h =>
  let h0 := pos h (eq6732 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq701 r) rfl
  let h5 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22501 (r : Model) : Yes (asgn r) (seeds 22501) :=
  moveClause r 22501 (sparseMask 0x47204760478047a047c3244) (by decide +kernel) fun h =>
  let h0 := pos h (eq6733 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq572 r) rfl
  let h5 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22502 (r : Model) : Yes (asgn r) (seeds 22502) :=
  moveClause r 22502 (sparseMask 0x6660668066a066c3246) (by decide +kernel) fun h =>
  let h0 := pos h (eq6734 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq821 r) rfl
  let h4 := pos h (eq820 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22503 (r : Model) : Yes (asgn r) (seeds 22503) :=
  moveClause r 22503 (sparseMask 0x4900492049404963248) (by decide +kernel) fun h =>
  let h0 := pos h (eq6735 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq586 r) rfl
  let h4 := pos h (eq585 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22505 (r : Model) : Yes (asgn r) (seeds 22505) :=
  moveClause r 22505 (sparseMask 0x7fe080208040806324a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6736 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1026 r) rfl
  let h4 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22506 (r : Model) : Yes (asgn r) (seeds 22506) :=
  moveClause r 22506 (sparseMask 0x8aa08ae08b008b2324c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6737 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1112 r) rfl
  let h4 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22507 (r : Model) : Yes (asgn r) (seeds 22507) :=
  moveClause r 22507 (sparseMask 0x9340938093a093c324e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6738 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1181 r) rfl
  let h4 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22509 (r : Model) : Yes (asgn r) (seeds 22509) :=
  moveClause r 22509 (sparseMask 0x9a009a409a609a83250) (by decide +kernel) fun h =>
  let h0 := pos h (eq6739 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1235 r) rfl
  let h4 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22511 (r : Model) : Yes (asgn r) (seeds 22511) :=
  moveClause r 22511 (sparseMask 0x32d3251) (by decide +kernel) fun h =>
  let h0 := neg h (eq6740 r) rfl
  let h1 := neg h (eq408 r) rfl
  h0.2.1 h1

theorem seed22512 (r : Model) : Yes (asgn r) (seeds 22512) :=
  moveClause r 22512 (sparseMask 0x32b3251) (by decide +kernel) fun h =>
  let h0 := neg h (eq6740 r) rfl
  let h1 := neg h (eq407 r) rfl
  h0.2.2.1 h1

theorem seed22513 (r : Model) : Yes (asgn r) (seeds 22513) :=
  moveClause r 22513 (sparseMask 0x3260328032c032e03303252) (by decide +kernel) fun h =>
  let h0 := pos h (eq6740 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22514 (r : Model) : Yes (asgn r) (seeds 22514) :=
  moveClause r 22514 (sparseMask 0x218021a021e022002223254) (by decide +kernel) fun h =>
  let h0 := pos h (eq6741 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22516 (r : Model) : Yes (asgn r) (seeds 22516) :=
  moveClause r 22516 (sparseMask 0x5740576057a057c057e3256) (by decide +kernel) fun h =>
  let h0 := pos h (eq6742 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22517 (r : Model) : Yes (asgn r) (seeds 22517) :=
  moveClause r 22517 (sparseMask 0x4733257) (by decide +kernel) fun h =>
  let h0 := neg h (eq6743 r) rfl
  let h1 := neg h (eq571 r) rfl
  h0.2.2.2.1 h1

theorem seed22518 (r : Model) : Yes (asgn r) (seeds 22518) :=
  moveClause r 22518 (sparseMask 0x4713257) (by decide +kernel) fun h =>
  let h0 := neg h (eq6743 r) rfl
  let h1 := neg h (eq570 r) rfl
  h0.2.2.2.2 h1

theorem seed22519 (r : Model) : Yes (asgn r) (seeds 22519) :=
  moveClause r 22519 (sparseMask 0x47204740478047a047c3258) (by decide +kernel) fun h =>
  let h0 := pos h (eq6743 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22520 (r : Model) : Yes (asgn r) (seeds 22520) :=
  moveClause r 22520 (sparseMask 0x6640668066a066c325a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6744 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq821 r) rfl
  let h4 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22521 (r : Model) : Yes (asgn r) (seeds 22521) :=
  moveClause r 22521 (sparseMask 0x48e049204940496325c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6745 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq586 r) rfl
  let h4 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22523 (r : Model) : Yes (asgn r) (seeds 22523) :=
  moveClause r 22523 (sparseMask 0x73c074007420744325e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6746 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq929 r) rfl
  let h4 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22524 (r : Model) : Yes (asgn r) (seeds 22524) :=
  moveClause r 22524 (sparseMask 0x4aa04ac04ae3260) (by decide +kernel) fun h =>
  let h0 := pos h (eq6747 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq599 r) rfl
  let h3 := pos h (eq598 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22526 (r : Model) : Yes (asgn r) (seeds 22526) :=
  moveClause r 22526 (sparseMask 0x8aa08ac08b008b23262) (by decide +kernel) fun h =>
  let h0 := pos h (eq6748 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1111 r) rfl
  let h4 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22527 (r : Model) : Yes (asgn r) (seeds 22527) :=
  moveClause r 22527 (sparseMask 0x9340936093a093c3264) (by decide +kernel) fun h =>
  let h0 := pos h (eq6749 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1180 r) rfl
  let h4 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22529 (r : Model) : Yes (asgn r) (seeds 22529) :=
  moveClause r 22529 (sparseMask 0x9a009a209a609a83266) (by decide +kernel) fun h =>
  let h0 := pos h (eq6750 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1234 r) rfl
  let h4 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22530 (r : Model) : Yes (asgn r) (seeds 22530) :=
  moveClause r 22530 (sparseMask 0x3260328032a032e03303268) (by decide +kernel) fun h =>
  let h0 := pos h (eq6751 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22531 (r : Model) : Yes (asgn r) (seeds 22531) :=
  moveClause r 22531 (sparseMask 0x218021a021c02200222326a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6752 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22532 (r : Model) : Yes (asgn r) (seeds 22532) :=
  moveClause r 22532 (sparseMask 0x57d326b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6753 r) rfl
  let h1 := neg h (eq704 r) rfl
  h0.1 h1

theorem seed22533 (r : Model) : Yes (asgn r) (seeds 22533) :=
  moveClause r 22533 (sparseMask 0x57405760578057c057e326c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6753 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22534 (r : Model) : Yes (asgn r) (seeds 22534) :=
  moveClause r 22534 (sparseMask 0x47204740476047a047c326e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6754 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22535 (r : Model) : Yes (asgn r) (seeds 22535) :=
  moveClause r 22535 (sparseMask 0x6640666066a066c3270) (by decide +kernel) fun h =>
  let h0 := pos h (eq6755 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq820 r) rfl
  let h4 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22536 (r : Model) : Yes (asgn r) (seeds 22536) :=
  moveClause r 22536 (sparseMask 0x48e0490049404963272) (by decide +kernel) fun h =>
  let h0 := pos h (eq6756 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq585 r) rfl
  let h4 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22538 (r : Model) : Yes (asgn r) (seeds 22538) :=
  moveClause r 22538 (sparseMask 0x73c073e074207443274) (by decide +kernel) fun h =>
  let h0 := pos h (eq6757 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq928 r) rfl
  let h4 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22539 (r : Model) : Yes (asgn r) (seeds 22539) :=
  moveClause r 22539 (sparseMask 0x4a804ac04ae3276) (by decide +kernel) fun h =>
  let h0 := pos h (eq6758 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq599 r) rfl
  let h3 := pos h (eq597 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22541 (r : Model) : Yes (asgn r) (seeds 22541) :=
  moveClause r 22541 (sparseMask 0x7fe0800080408063278) (by decide +kernel) fun h =>
  let h0 := pos h (eq6759 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1025 r) rfl
  let h4 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22542 (r : Model) : Yes (asgn r) (seeds 22542) :=
  moveClause r 22542 (sparseMask 0x4c204c4327a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6760 r) rfl
  let h1 := pos h (eq611 r) rfl
  let h2 := pos h (eq610 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22544 (r : Model) : Yes (asgn r) (seeds 22544) :=
  moveClause r 22544 (sparseMask 0x93409360938093c327c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6761 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1180 r) rfl
  let h4 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22545 (r : Model) : Yes (asgn r) (seeds 22545) :=
  moveClause r 22545 (sparseMask 0x9a009a209a409a8327e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6762 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1234 r) rfl
  let h4 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22546 (r : Model) : Yes (asgn r) (seeds 22546) :=
  moveClause r 22546 (sparseMask 0x3260328032a032c03303280) (by decide +kernel) fun h =>
  let h0 := pos h (eq6763 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22547 (r : Model) : Yes (asgn r) (seeds 22547) :=
  moveClause r 22547 (sparseMask 0x218021a021c021e02223282) (by decide +kernel) fun h =>
  let h0 := pos h (eq6764 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22548 (r : Model) : Yes (asgn r) (seeds 22548) :=
  moveClause r 22548 (sparseMask 0x57d3283) (by decide +kernel) fun h =>
  let h0 := neg h (eq6765 r) rfl
  let h1 := neg h (eq704 r) rfl
  h0.1 h1

theorem seed22549 (r : Model) : Yes (asgn r) (seeds 22549) :=
  moveClause r 22549 (sparseMask 0x57405760578057a057e3284) (by decide +kernel) fun h =>
  let h0 := pos h (eq6765 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22550 (r : Model) : Yes (asgn r) (seeds 22550) :=
  moveClause r 22550 (sparseMask 0x47b3285) (by decide +kernel) fun h =>
  let h0 := neg h (eq6766 r) rfl
  let h1 := neg h (eq575 r) rfl
  h0.1 h1

theorem seed22551 (r : Model) : Yes (asgn r) (seeds 22551) :=
  moveClause r 22551 (sparseMask 0x4733285) (by decide +kernel) fun h =>
  let h0 := neg h (eq6766 r) rfl
  let h1 := neg h (eq571 r) rfl
  h0.2.2.2.1 h1

theorem seed22552 (r : Model) : Yes (asgn r) (seeds 22552) :=
  moveClause r 22552 (sparseMask 0x4713285) (by decide +kernel) fun h =>
  let h0 := neg h (eq6766 r) rfl
  let h1 := neg h (eq570 r) rfl
  h0.2.2.2.2 h1

theorem seed22553 (r : Model) : Yes (asgn r) (seeds 22553) :=
  moveClause r 22553 (sparseMask 0x472047404760478047c3286) (by decide +kernel) fun h =>
  let h0 := pos h (eq6766 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22555 (r : Model) : Yes (asgn r) (seeds 22555) :=
  moveClause r 22555 (sparseMask 0x66406660668066c3288) (by decide +kernel) fun h =>
  let h0 := pos h (eq6767 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq820 r) rfl
  let h4 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22556 (r : Model) : Yes (asgn r) (seeds 22556) :=
  moveClause r 22556 (sparseMask 0x48e049004920496328a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6768 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq585 r) rfl
  let h4 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22558 (r : Model) : Yes (asgn r) (seeds 22558) :=
  moveClause r 22558 (sparseMask 0x73c073e07400744328c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6769 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq928 r) rfl
  let h4 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22559 (r : Model) : Yes (asgn r) (seeds 22559) :=
  moveClause r 22559 (sparseMask 0x4a804aa04ae328e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6770 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq598 r) rfl
  let h3 := pos h (eq597 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22560 (r : Model) : Yes (asgn r) (seeds 22560) :=
  moveClause r 22560 (sparseMask 0x7fe0800080208063290) (by decide +kernel) fun h =>
  let h0 := pos h (eq6771 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1025 r) rfl
  let h4 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22561 (r : Model) : Yes (asgn r) (seeds 22561) :=
  moveClause r 22561 (sparseMask 0x4c004c43292) (by decide +kernel) fun h =>
  let h0 := pos h (eq6772 r) rfl
  let h1 := pos h (eq611 r) rfl
  let h2 := pos h (eq609 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22562 (r : Model) : Yes (asgn r) (seeds 22562) :=
  moveClause r 22562 (sparseMask 0x8ad3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq6773 r) rfl
  let h1 := neg h (eq1112 r) rfl
  h0.2.1 h1

theorem seed22563 (r : Model) : Yes (asgn r) (seeds 22563) :=
  moveClause r 22563 (sparseMask 0x8a93293) (by decide +kernel) fun h =>
  let h0 := neg h (eq6773 r) rfl
  let h1 := neg h (eq1110 r) rfl
  h0.2.2.2 h1

theorem seed22564 (r : Model) : Yes (asgn r) (seeds 22564) :=
  moveClause r 22564 (sparseMask 0x8aa08ac08ae08b23294) (by decide +kernel) fun h =>
  let h0 := pos h (eq6773 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1111 r) rfl
  let h4 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22565 (r : Model) : Yes (asgn r) (seeds 22565) :=
  moveClause r 22565 (sparseMask 0x9a53295) (by decide +kernel) fun h =>
  let h0 := neg h (eq6774 r) rfl
  let h1 := neg h (eq1236 r) rfl
  h0.1 h1

theorem seed22566 (r : Model) : Yes (asgn r) (seeds 22566) :=
  moveClause r 22566 (sparseMask 0x9a33295) (by decide +kernel) fun h =>
  let h0 := neg h (eq6774 r) rfl
  let h1 := neg h (eq1235 r) rfl
  h0.2.1 h1

theorem seed22567 (r : Model) : Yes (asgn r) (seeds 22567) :=
  moveClause r 22567 (sparseMask 0x99f3295) (by decide +kernel) fun h =>
  let h0 := neg h (eq6774 r) rfl
  let h1 := neg h (eq1233 r) rfl
  h0.2.2.2 h1

theorem seed22568 (r : Model) : Yes (asgn r) (seeds 22568) :=
  moveClause r 22568 (sparseMask 0x9a009a209a409a63296) (by decide +kernel) fun h =>
  let h0 := pos h (eq6774 r) rfl
  let h1 := pos h (eq1236 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1234 r) rfl
  let h4 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22569 (r : Model) : Yes (asgn r) (seeds 22569) :=
  moveClause r 22569 (sparseMask 0x3260328032a032c032e3298) (by decide +kernel) fun h =>
  let h0 := pos h (eq6775 r) rfl
  let h1 := pos h (eq408 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22570 (r : Model) : Yes (asgn r) (seeds 22570) :=
  moveClause r 22570 (sparseMask 0x218021a021c021e0220329a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6776 r) rfl
  let h1 := pos h (eq273 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22571 (r : Model) : Yes (asgn r) (seeds 22571) :=
  moveClause r 22571 (sparseMask 0x57b329b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6777 r) rfl
  let h1 := neg h (eq703 r) rfl
  h0.1 h1

theorem seed22572 (r : Model) : Yes (asgn r) (seeds 22572) :=
  moveClause r 22572 (sparseMask 0x579329b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6777 r) rfl
  let h1 := neg h (eq702 r) rfl
  h0.2.1 h1

theorem seed22573 (r : Model) : Yes (asgn r) (seeds 22573) :=
  moveClause r 22573 (sparseMask 0x577329b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6777 r) rfl
  let h1 := neg h (eq701 r) rfl
  h0.2.2.1 h1

theorem seed22574 (r : Model) : Yes (asgn r) (seeds 22574) :=
  moveClause r 22574 (sparseMask 0x575329b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6777 r) rfl
  let h1 := neg h (eq700 r) rfl
  h0.2.2.2.1 h1

theorem seed22575 (r : Model) : Yes (asgn r) (seeds 22575) :=
  moveClause r 22575 (sparseMask 0x57405760578057a057c329c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6777 r) rfl
  let h1 := pos h (eq703 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22576 (r : Model) : Yes (asgn r) (seeds 22576) :=
  moveClause r 22576 (sparseMask 0x472047404760478047a329e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6778 r) rfl
  let h1 := pos h (eq574 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22577 (r : Model) : Yes (asgn r) (seeds 22577) :=
  moveClause r 22577 (sparseMask 0x667329f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6779 r) rfl
  let h1 := neg h (eq821 r) rfl
  h0.2.1 h1

theorem seed22578 (r : Model) : Yes (asgn r) (seeds 22578) :=
  moveClause r 22578 (sparseMask 0x665329f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6779 r) rfl
  let h1 := neg h (eq820 r) rfl
  h0.2.2.1 h1

theorem seed22579 (r : Model) : Yes (asgn r) (seeds 22579) :=
  moveClause r 22579 (sparseMask 0x663329f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6779 r) rfl
  let h1 := neg h (eq819 r) rfl
  h0.2.2.2 h1

theorem seed22580 (r : Model) : Yes (asgn r) (seeds 22580) :=
  moveClause r 22580 (sparseMask 0x66406660668066a32a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6779 r) rfl
  let h1 := pos h (eq822 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq820 r) rfl
  let h4 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22581 (r : Model) : Yes (asgn r) (seeds 22581) :=
  moveClause r 22581 (sparseMask 0x49332a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6780 r) rfl
  let h1 := neg h (eq587 r) rfl
  h0.1 h1

theorem seed22582 (r : Model) : Yes (asgn r) (seeds 22582) :=
  moveClause r 22582 (sparseMask 0x49132a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6780 r) rfl
  let h1 := neg h (eq586 r) rfl
  h0.2.1 h1

theorem seed22583 (r : Model) : Yes (asgn r) (seeds 22583) :=
  moveClause r 22583 (sparseMask 0x48f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6780 r) rfl
  let h1 := neg h (eq585 r) rfl
  h0.2.2.1 h1

theorem seed22584 (r : Model) : Yes (asgn r) (seeds 22584) :=
  moveClause r 22584 (sparseMask 0x48d32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6780 r) rfl
  let h1 := neg h (eq584 r) rfl
  h0.2.2.2 h1

theorem seed22585 (r : Model) : Yes (asgn r) (seeds 22585) :=
  moveClause r 22585 (sparseMask 0x48e04900492049432a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6780 r) rfl
  let h1 := pos h (eq587 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq585 r) rfl
  let h4 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22587 (r : Model) : Yes (asgn r) (seeds 22587) :=
  moveClause r 22587 (sparseMask 0x74132a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6781 r) rfl
  let h1 := neg h (eq930 r) rfl
  h0.1 h1

theorem seed22588 (r : Model) : Yes (asgn r) (seeds 22588) :=
  moveClause r 22588 (sparseMask 0x73b32a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6781 r) rfl
  let h1 := neg h (eq927 r) rfl
  h0.2.2.2 h1

theorem seed22589 (r : Model) : Yes (asgn r) (seeds 22589) :=
  moveClause r 22589 (sparseMask 0x73c073e0740074232a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6781 r) rfl
  let h1 := pos h (eq930 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq928 r) rfl
  let h4 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22590 (r : Model) : Yes (asgn r) (seeds 22590) :=
  moveClause r 22590 (sparseMask 0x4ab32a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6782 r) rfl
  let h1 := neg h (eq599 r) rfl
  h0.1 h1

theorem seed22591 (r : Model) : Yes (asgn r) (seeds 22591) :=
  moveClause r 22591 (sparseMask 0x4a932a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6782 r) rfl
  let h1 := neg h (eq598 r) rfl
  h0.2.1 h1

theorem seed22592 (r : Model) : Yes (asgn r) (seeds 22592) :=
  moveClause r 22592 (sparseMask 0x4a732a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6782 r) rfl
  let h1 := neg h (eq597 r) rfl
  h0.2.2 h1

theorem seed22593 (r : Model) : Yes (asgn r) (seeds 22593) :=
  moveClause r 22593 (sparseMask 0x4a804aa04ac32a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6782 r) rfl
  let h1 := pos h (eq599 r) rfl
  let h2 := pos h (eq598 r) rfl
  let h3 := pos h (eq597 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22595 (r : Model) : Yes (asgn r) (seeds 22595) :=
  moveClause r 22595 (sparseMask 0x7fe08000802080432a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6783 r) rfl
  let h1 := pos h (eq1027 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1025 r) rfl
  let h4 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22596 (r : Model) : Yes (asgn r) (seeds 22596) :=
  moveClause r 22596 (sparseMask 0x4c004c232aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6784 r) rfl
  let h1 := pos h (eq610 r) rfl
  let h2 := pos h (eq609 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22598 (r : Model) : Yes (asgn r) (seeds 22598) :=
  moveClause r 22598 (sparseMask 0x8aa08ac08ae08b032ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6785 r) rfl
  let h1 := pos h (eq1113 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1111 r) rfl
  let h4 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22599 (r : Model) : Yes (asgn r) (seeds 22599) :=
  moveClause r 22599 (sparseMask 0x93409360938093a32ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6786 r) rfl
  let h1 := pos h (eq1182 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1180 r) rfl
  let h4 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22603 (r : Model) : Yes (asgn r) (seeds 22603) :=
  moveClause r 22603 (sparseMask 0x75407560758075a32b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6787 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq940 r) rfl
  let h4 := pos h (eq939 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22604 (r : Model) : Yes (asgn r) (seeds 22604) :=
  moveClause r 22604 (sparseMask 0x81408160818081a32b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6788 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1036 r) rfl
  let h4 := pos h (eq1035 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22605 (r : Model) : Yes (asgn r) (seeds 22605) :=
  moveClause r 22605 (sparseMask 0x8be08c008c208c432b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6789 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1121 r) rfl
  let h4 := pos h (eq1120 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22606 (r : Model) : Yes (asgn r) (seeds 22606) :=
  moveClause r 22606 (sparseMask 0x94409460948094a32b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6790 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1188 r) rfl
  let h4 := pos h (eq1187 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22607 (r : Model) : Yes (asgn r) (seeds 22607) :=
  moveClause r 22607 (sparseMask 0x9ae09b009b209b432b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6791 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1241 r) rfl
  let h4 := pos h (eq1240 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22610 (r : Model) : Yes (asgn r) (seeds 22610) :=
  moveClause r 22610 (sparseMask 0x67e06800682068432ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6792 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq833 r) rfl
  let h4 := pos h (eq832 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22611 (r : Model) : Yes (asgn r) (seeds 22611) :=
  moveClause r 22611 (sparseMask 0x59205940596059832bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6793 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq715 r) rfl
  let h4 := pos h (eq714 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22613 (r : Model) : Yes (asgn r) (seeds 22613) :=
  moveClause r 22613 (sparseMask 0x81208160818081a32be) (by decide +kernel) fun h =>
  let h0 := pos h (eq6794 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1036 r) rfl
  let h4 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22614 (r : Model) : Yes (asgn r) (seeds 22614) :=
  moveClause r 22614 (sparseMask 0x8bc08c008c208c432c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6795 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1121 r) rfl
  let h4 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22615 (r : Model) : Yes (asgn r) (seeds 22615) :=
  moveClause r 22615 (sparseMask 0x94209460948094a32c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6796 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1188 r) rfl
  let h4 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22616 (r : Model) : Yes (asgn r) (seeds 22616) :=
  moveClause r 22616 (sparseMask 0x9ac09b009b209b432c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6797 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1241 r) rfl
  let h4 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22618 (r : Model) : Yes (asgn r) (seeds 22618) :=
  moveClause r 22618 (sparseMask 0x68132c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6798 r) rfl
  let h1 := neg h (eq834 r) rfl
  h0.2.1 h1

theorem seed22619 (r : Model) : Yes (asgn r) (seeds 22619) :=
  moveClause r 22619 (sparseMask 0x67c06800682068432c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6798 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq833 r) rfl
  let h4 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22620 (r : Model) : Yes (asgn r) (seeds 22620) :=
  moveClause r 22620 (sparseMask 0x59005940596059832c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6799 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq715 r) rfl
  let h4 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22622 (r : Model) : Yes (asgn r) (seeds 22622) :=
  moveClause r 22622 (sparseMask 0x75207560758075a32ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6800 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq940 r) rfl
  let h4 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22623 (r : Model) : Yes (asgn r) (seeds 22623) :=
  moveClause r 22623 (sparseMask 0x5ac05ae05b032cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6801 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq728 r) rfl
  let h3 := pos h (eq727 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22625 (r : Model) : Yes (asgn r) (seeds 22625) :=
  moveClause r 22625 (sparseMask 0x8bc08be08c208c432ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6802 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1120 r) rfl
  let h4 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22627 (r : Model) : Yes (asgn r) (seeds 22627) :=
  moveClause r 22627 (sparseMask 0x94209440948094a32d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6803 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1187 r) rfl
  let h4 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22629 (r : Model) : Yes (asgn r) (seeds 22629) :=
  moveClause r 22629 (sparseMask 0x9ac09ae09b209b432d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6804 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1240 r) rfl
  let h4 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22632 (r : Model) : Yes (asgn r) (seeds 22632) :=
  moveClause r 22632 (sparseMask 0x67c067e0682068432d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6805 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq832 r) rfl
  let h4 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22633 (r : Model) : Yes (asgn r) (seeds 22633) :=
  moveClause r 22633 (sparseMask 0x59005920596059832d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6806 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq714 r) rfl
  let h4 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22635 (r : Model) : Yes (asgn r) (seeds 22635) :=
  moveClause r 22635 (sparseMask 0x75207540758075a32d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6807 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq939 r) rfl
  let h4 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22636 (r : Model) : Yes (asgn r) (seeds 22636) :=
  moveClause r 22636 (sparseMask 0x5aa05ae05b032da) (by decide +kernel) fun h =>
  let h0 := pos h (eq6808 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq728 r) rfl
  let h3 := pos h (eq726 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22638 (r : Model) : Yes (asgn r) (seeds 22638) :=
  moveClause r 22638 (sparseMask 0x81332db) (by decide +kernel) fun h =>
  let h0 := neg h (eq6809 r) rfl
  let h1 := neg h (eq1035 r) rfl
  h0.2.2.1 h1

theorem seed22639 (r : Model) : Yes (asgn r) (seeds 22639) :=
  moveClause r 22639 (sparseMask 0x81132db) (by decide +kernel) fun h =>
  let h0 := neg h (eq6809 r) rfl
  let h1 := neg h (eq1034 r) rfl
  h0.2.2.2 h1

theorem seed22640 (r : Model) : Yes (asgn r) (seeds 22640) :=
  moveClause r 22640 (sparseMask 0x81208140818081a32dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6809 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1035 r) rfl
  let h4 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22641 (r : Model) : Yes (asgn r) (seeds 22641) :=
  moveClause r 22641 (sparseMask 0x5c405c632de) (by decide +kernel) fun h =>
  let h0 := pos h (eq6810 r) rfl
  let h1 := pos h (eq740 r) rfl
  let h2 := pos h (eq739 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22643 (r : Model) : Yes (asgn r) (seeds 22643) :=
  moveClause r 22643 (sparseMask 0x94532df) (by decide +kernel) fun h =>
  let h0 := neg h (eq6811 r) rfl
  let h1 := neg h (eq1188 r) rfl
  h0.2.1 h1

theorem seed22644 (r : Model) : Yes (asgn r) (seeds 22644) :=
  moveClause r 22644 (sparseMask 0x94332df) (by decide +kernel) fun h =>
  let h0 := neg h (eq6811 r) rfl
  let h1 := neg h (eq1187 r) rfl
  h0.2.2.1 h1

theorem seed22645 (r : Model) : Yes (asgn r) (seeds 22645) :=
  moveClause r 22645 (sparseMask 0x94132df) (by decide +kernel) fun h =>
  let h0 := neg h (eq6811 r) rfl
  let h1 := neg h (eq1186 r) rfl
  h0.2.2.2 h1

theorem seed22646 (r : Model) : Yes (asgn r) (seeds 22646) :=
  moveClause r 22646 (sparseMask 0x94209440946094a32e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6811 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1187 r) rfl
  let h4 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22648 (r : Model) : Yes (asgn r) (seeds 22648) :=
  moveClause r 22648 (sparseMask 0x9ac09ae09b009b432e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6812 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1240 r) rfl
  let h4 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22651 (r : Model) : Yes (asgn r) (seeds 22651) :=
  moveClause r 22651 (sparseMask 0x67c067e0680068432e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6813 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq832 r) rfl
  let h4 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22652 (r : Model) : Yes (asgn r) (seeds 22652) :=
  moveClause r 22652 (sparseMask 0x59005920594059832e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6814 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq714 r) rfl
  let h4 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22654 (r : Model) : Yes (asgn r) (seeds 22654) :=
  moveClause r 22654 (sparseMask 0x75207540756075a32e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6815 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq939 r) rfl
  let h4 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22655 (r : Model) : Yes (asgn r) (seeds 22655) :=
  moveClause r 22655 (sparseMask 0x5aa05ac05b032ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6816 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq727 r) rfl
  let h3 := pos h (eq726 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22657 (r : Model) : Yes (asgn r) (seeds 22657) :=
  moveClause r 22657 (sparseMask 0x81208140816081a32ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6817 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1035 r) rfl
  let h4 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22658 (r : Model) : Yes (asgn r) (seeds 22658) :=
  moveClause r 22658 (sparseMask 0x5c205c632ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6818 r) rfl
  let h1 := pos h (eq740 r) rfl
  let h2 := pos h (eq738 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22660 (r : Model) : Yes (asgn r) (seeds 22660) :=
  moveClause r 22660 (sparseMask 0x8bd32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6819 r) rfl
  let h1 := neg h (eq1120 r) rfl
  h0.2.2.1 h1

theorem seed22661 (r : Model) : Yes (asgn r) (seeds 22661) :=
  moveClause r 22661 (sparseMask 0x8bb32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6819 r) rfl
  let h1 := neg h (eq1119 r) rfl
  h0.2.2.2 h1

theorem seed22662 (r : Model) : Yes (asgn r) (seeds 22662) :=
  moveClause r 22662 (sparseMask 0x8bc08be08c008c432f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6819 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1120 r) rfl
  let h4 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22663 (r : Model) : Yes (asgn r) (seeds 22663) :=
  moveClause r 22663 (sparseMask 0x9b132f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6820 r) rfl
  let h1 := neg h (eq1242 r) rfl
  h0.1 h1

theorem seed22664 (r : Model) : Yes (asgn r) (seeds 22664) :=
  moveClause r 22664 (sparseMask 0x9ac09ae09b009b232f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6820 r) rfl
  let h1 := pos h (eq1242 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1240 r) rfl
  let h4 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22667 (r : Model) : Yes (asgn r) (seeds 22667) :=
  moveClause r 22667 (sparseMask 0x67c067e0680068232f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6821 r) rfl
  let h1 := pos h (eq834 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq832 r) rfl
  let h4 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22668 (r : Model) : Yes (asgn r) (seeds 22668) :=
  moveClause r 22668 (sparseMask 0x59005920594059632f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6822 r) rfl
  let h1 := pos h (eq716 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq714 r) rfl
  let h4 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22670 (r : Model) : Yes (asgn r) (seeds 22670) :=
  moveClause r 22670 (sparseMask 0x75207540756075832f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6823 r) rfl
  let h1 := pos h (eq941 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq939 r) rfl
  let h4 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22671 (r : Model) : Yes (asgn r) (seeds 22671) :=
  moveClause r 22671 (sparseMask 0x5aa05ac05ae32fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6824 r) rfl
  let h1 := pos h (eq728 r) rfl
  let h2 := pos h (eq727 r) rfl
  let h3 := pos h (eq726 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22673 (r : Model) : Yes (asgn r) (seeds 22673) :=
  moveClause r 22673 (sparseMask 0x81332fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6825 r) rfl
  let h1 := neg h (eq1035 r) rfl
  h0.2.2.1 h1

theorem seed22674 (r : Model) : Yes (asgn r) (seeds 22674) :=
  moveClause r 22674 (sparseMask 0x81132fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6825 r) rfl
  let h1 := neg h (eq1034 r) rfl
  h0.2.2.2 h1

theorem seed22675 (r : Model) : Yes (asgn r) (seeds 22675) :=
  moveClause r 22675 (sparseMask 0x81208140816081832fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6825 r) rfl
  let h1 := pos h (eq1037 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1035 r) rfl
  let h4 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22676 (r : Model) : Yes (asgn r) (seeds 22676) :=
  moveClause r 22676 (sparseMask 0x5c132fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6826 r) rfl
  let h1 := neg h (eq738 r) rfl
  h0.2 h1

theorem seed22677 (r : Model) : Yes (asgn r) (seeds 22677) :=
  moveClause r 22677 (sparseMask 0x5c205c432fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6826 r) rfl
  let h1 := pos h (eq739 r) rfl
  let h2 := pos h (eq738 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22679 (r : Model) : Yes (asgn r) (seeds 22679) :=
  moveClause r 22679 (sparseMask 0x8bd32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6827 r) rfl
  let h1 := neg h (eq1120 r) rfl
  h0.2.2.1 h1

end ElevenFiveSAT
