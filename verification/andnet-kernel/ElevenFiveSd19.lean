import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3420 (r : Model) : Yes (asgn r) (seeds 3420) :=
  moveClause r 3420 (sparseMask 0x87408c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1122 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3421 (r : Model) : Yes (asgn r) (seeds 3421) :=
  moveClause r 3421 (sparseMask 0x10f087308c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1122 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3422 (r : Model) : Yes (asgn r) (seeds 3422) :=
  moveClause r 3422 (sparseMask 0x11408c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1123 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed3423 (r : Model) : Yes (asgn r) (seeds 3423) :=
  moveClause r 3423 (sparseMask 0x87a08c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1123 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3424 (r : Model) : Yes (asgn r) (seeds 3424) :=
  moveClause r 3424 (sparseMask 0x113087908c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1123 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3425 (r : Model) : Yes (asgn r) (seeds 3425) :=
  moveClause r 3425 (sparseMask 0x8c308c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1124 r) rfl
  let h1 := neg h (eq1123 r) rfl
  h0.1 h1

theorem seed3426 (r : Model) : Yes (asgn r) (seeds 3426) :=
  moveClause r 3426 (sparseMask 0x8c108c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1124 r) rfl
  let h1 := neg h (eq1122 r) rfl
  h0.2.1 h1

theorem seed3427 (r : Model) : Yes (asgn r) (seeds 3427) :=
  moveClause r 3427 (sparseMask 0x8bf08c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1124 r) rfl
  let h1 := neg h (eq1121 r) rfl
  h0.2.2.1 h1

theorem seed3428 (r : Model) : Yes (asgn r) (seeds 3428) :=
  moveClause r 3428 (sparseMask 0x8bd08c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1124 r) rfl
  let h1 := neg h (eq1120 r) rfl
  h0.2.2.2.1 h1

theorem seed3429 (r : Model) : Yes (asgn r) (seeds 3429) :=
  moveClause r 3429 (sparseMask 0x8bb08c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1124 r) rfl
  let h1 := neg h (eq1119 r) rfl
  h0.2.2.2.2 h1

theorem seed3430 (r : Model) : Yes (asgn r) (seeds 3430) :=
  moveClause r 3430 (sparseMask 0x8bc08be08c008c208c408c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1124 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1121 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3431 (r : Model) : Yes (asgn r) (seeds 3431) :=
  moveClause r 3431 (sparseMask 0x5c908c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := pos h (eq1124 r) rfl
  h1 ⟨(fun x : q1123 r => r.q.back 8 4 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1122 r => r.q.back 8 4 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1121 r => r.q.back 8 4 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1120 r => r.q.back 8 4 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1119 r => r.q.back 8 4 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3432 (r : Model) : Yes (asgn r) (seeds 3432) :=
  moveClause r 3432 (sparseMask 0x12406b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 (swap r 8 5 (r.q.sub 8 5 h0))

theorem seed3433 (r : Model) : Yes (asgn r) (seeds 3433) :=
  moveClause r 3433 (sparseMask 0x61306b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := neg h (eq779 r) rfl
  r.q.asymm 8 5 h0 h1

theorem seed3434 (r : Model) : Yes (asgn r) (seeds 3434) :=
  moveClause r 3434 (sparseMask 0x1230139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq147 r) rfl
  r.q.gap 8 5 h0 (swap r 5 8 h1)

theorem seed3435 (r : Model) : Yes (asgn r) (seeds 3435) :=
  moveClause r 3435 (sparseMask 0x12808c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1125 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.1

theorem seed3436 (r : Model) : Yes (asgn r) (seeds 3436) :=
  moveClause r 3436 (sparseMask 0x1a408c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1125 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3437 (r : Model) : Yes (asgn r) (seeds 3437) :=
  moveClause r 3437 (sparseMask 0x12701a308c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1125 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3438 (r : Model) : Yes (asgn r) (seeds 3438) :=
  moveClause r 3438 (sparseMask 0x12c08c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1126 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.1

theorem seed3439 (r : Model) : Yes (asgn r) (seeds 3439) :=
  moveClause r 3439 (sparseMask 0x1a808c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1126 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3440 (r : Model) : Yes (asgn r) (seeds 3440) :=
  moveClause r 3440 (sparseMask 0x12b01a708ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq1126 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3441 (r : Model) : Yes (asgn r) (seeds 3441) :=
  moveClause r 3441 (sparseMask 0x8c908cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1127 r) rfl
  let h1 := neg h (eq1126 r) rfl
  h0.1 h1

theorem seed3442 (r : Model) : Yes (asgn r) (seeds 3442) :=
  moveClause r 3442 (sparseMask 0x8c708cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1127 r) rfl
  let h1 := neg h (eq1125 r) rfl
  h0.2 h1

theorem seed3443 (r : Model) : Yes (asgn r) (seeds 3443) :=
  moveClause r 3443 (sparseMask 0x8c808ca08cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1127 r) rfl
  let h1 := pos h (eq1126 r) rfl
  let h2 := pos h (eq1125 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3444 (r : Model) : Yes (asgn r) (seeds 3444) :=
  moveClause r 3444 (sparseMask 0x6b108cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := pos h (eq1127 r) rfl
  h1 ⟨(fun x : q1126 r => r.q.forward 8 5 10 h0 x.2 (swap r 5 10 x.1)),(fun x : q1125 r => r.q.forward 8 5 9 h0 x.2 (swap r 5 9 x.1))⟩

theorem seed3445 (r : Model) : Yes (asgn r) (seeds 3445) :=
  moveClause r 3445 (sparseMask 0x13208cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1128 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed3446 (r : Model) : Yes (asgn r) (seeds 3446) :=
  moveClause r 3446 (sparseMask 0x86a08cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1128 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3447 (r : Model) : Yes (asgn r) (seeds 3447) :=
  moveClause r 3447 (sparseMask 0x131086908ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq1128 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq1078 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3448 (r : Model) : Yes (asgn r) (seeds 3448) :=
  moveClause r 3448 (sparseMask 0x13608cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1129 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed3449 (r : Model) : Yes (asgn r) (seeds 3449) :=
  moveClause r 3449 (sparseMask 0x86e08cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1129 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3450 (r : Model) : Yes (asgn r) (seeds 3450) :=
  moveClause r 3450 (sparseMask 0x135086d08d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1129 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3451 (r : Model) : Yes (asgn r) (seeds 3451) :=
  moveClause r 3451 (sparseMask 0x13e08d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1130 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed3452 (r : Model) : Yes (asgn r) (seeds 3452) :=
  moveClause r 3452 (sparseMask 0x87408d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1130 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3453 (r : Model) : Yes (asgn r) (seeds 3453) :=
  moveClause r 3453 (sparseMask 0x13d087308d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1130 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3454 (r : Model) : Yes (asgn r) (seeds 3454) :=
  moveClause r 3454 (sparseMask 0x14208d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1131 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed3455 (r : Model) : Yes (asgn r) (seeds 3455) :=
  moveClause r 3455 (sparseMask 0x87a08d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1131 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3456 (r : Model) : Yes (asgn r) (seeds 3456) :=
  moveClause r 3456 (sparseMask 0x141087908d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1131 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3457 (r : Model) : Yes (asgn r) (seeds 3457) :=
  moveClause r 3457 (sparseMask 0x8d308d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1132 r) rfl
  let h1 := neg h (eq1131 r) rfl
  h0.1 h1

theorem seed3458 (r : Model) : Yes (asgn r) (seeds 3458) :=
  moveClause r 3458 (sparseMask 0x8d108d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1132 r) rfl
  let h1 := neg h (eq1130 r) rfl
  h0.2.1 h1

theorem seed3459 (r : Model) : Yes (asgn r) (seeds 3459) :=
  moveClause r 3459 (sparseMask 0x8cf08d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1132 r) rfl
  let h1 := neg h (eq1129 r) rfl
  h0.2.2.1 h1

theorem seed3460 (r : Model) : Yes (asgn r) (seeds 3460) :=
  moveClause r 3460 (sparseMask 0x8cd08d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1132 r) rfl
  let h1 := neg h (eq1128 r) rfl
  h0.2.2.2 h1

theorem seed3461 (r : Model) : Yes (asgn r) (seeds 3461) :=
  moveClause r 3461 (sparseMask 0x8ce08d008d208d408d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1132 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1130 r) rfl
  let h3 := pos h (eq1129 r) rfl
  let h4 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed3462 (r : Model) : Yes (asgn r) (seeds 3462) :=
  moveClause r 3462 (sparseMask 0x6b108d6) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := pos h (eq1132 r) rfl
  h1 ⟨(fun x : q1131 r => r.q.back 8 5 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1130 r => r.q.back 8 5 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1129 r => r.q.back 8 5 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1128 r => r.q.back 8 5 6 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3463 (r : Model) : Yes (asgn r) (seeds 3463) :=
  moveClause r 3463 (sparseMask 0x1500783) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 (swap r 8 6 (r.q.sub 8 6 h0))

theorem seed3464 (r : Model) : Yes (asgn r) (seeds 3464) :=
  moveClause r 3464 (sparseMask 0x6f10783) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq890 r) rfl
  r.q.asymm 8 6 h0 h1

theorem seed3465 (r : Model) : Yes (asgn r) (seeds 3465) :=
  moveClause r 3465 (sparseMask 0x14f0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq169 r) rfl
  r.q.gap 8 6 h0 (swap r 6 8 h1)

theorem seed3466 (r : Model) : Yes (asgn r) (seeds 3466) :=
  moveClause r 3466 (sparseMask 0x15408d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1133 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.1

theorem seed3467 (r : Model) : Yes (asgn r) (seeds 3467) :=
  moveClause r 3467 (sparseMask 0x1a408d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1133 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3468 (r : Model) : Yes (asgn r) (seeds 3468) :=
  moveClause r 3468 (sparseMask 0x15301a308d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1133 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3469 (r : Model) : Yes (asgn r) (seeds 3469) :=
  moveClause r 3469 (sparseMask 0x15808d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1134 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.1

theorem seed3470 (r : Model) : Yes (asgn r) (seeds 3470) :=
  moveClause r 3470 (sparseMask 0x1a808d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1134 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3471 (r : Model) : Yes (asgn r) (seeds 3471) :=
  moveClause r 3471 (sparseMask 0x15701a708da) (by decide +kernel) fun h =>
  let h0 := pos h (eq1134 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3472 (r : Model) : Yes (asgn r) (seeds 3472) :=
  moveClause r 3472 (sparseMask 0x8d908db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1135 r) rfl
  let h1 := neg h (eq1134 r) rfl
  h0.1 h1

theorem seed3473 (r : Model) : Yes (asgn r) (seeds 3473) :=
  moveClause r 3473 (sparseMask 0x8d708db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1135 r) rfl
  let h1 := neg h (eq1133 r) rfl
  h0.2 h1

theorem seed3474 (r : Model) : Yes (asgn r) (seeds 3474) :=
  moveClause r 3474 (sparseMask 0x8d808da08dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1135 r) rfl
  let h1 := pos h (eq1134 r) rfl
  let h2 := pos h (eq1133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3475 (r : Model) : Yes (asgn r) (seeds 3475) :=
  moveClause r 3475 (sparseMask 0x78308dc) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := pos h (eq1135 r) rfl
  h1 ⟨(fun x : q1134 r => r.q.forward 8 6 10 h0 x.2 (swap r 6 10 x.1)),(fun x : q1133 r => r.q.forward 8 6 9 h0 x.2 (swap r 6 9 x.1))⟩

theorem seed3476 (r : Model) : Yes (asgn r) (seeds 3476) :=
  moveClause r 3476 (sparseMask 0x15e08dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1136 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed3477 (r : Model) : Yes (asgn r) (seeds 3477) :=
  moveClause r 3477 (sparseMask 0x86e08dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1136 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3478 (r : Model) : Yes (asgn r) (seeds 3478) :=
  moveClause r 3478 (sparseMask 0x15d086d08de) (by decide +kernel) fun h =>
  let h0 := pos h (eq1136 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3479 (r : Model) : Yes (asgn r) (seeds 3479) :=
  moveClause r 3479 (sparseMask 0x16608df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1137 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed3480 (r : Model) : Yes (asgn r) (seeds 3480) :=
  moveClause r 3480 (sparseMask 0x87408df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1137 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3481 (r : Model) : Yes (asgn r) (seeds 3481) :=
  moveClause r 3481 (sparseMask 0x165087308e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1137 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3482 (r : Model) : Yes (asgn r) (seeds 3482) :=
  moveClause r 3482 (sparseMask 0x16a08e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1138 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed3483 (r : Model) : Yes (asgn r) (seeds 3483) :=
  moveClause r 3483 (sparseMask 0x87a08e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1138 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3484 (r : Model) : Yes (asgn r) (seeds 3484) :=
  moveClause r 3484 (sparseMask 0x169087908e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1138 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3485 (r : Model) : Yes (asgn r) (seeds 3485) :=
  moveClause r 3485 (sparseMask 0x8e108e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1139 r) rfl
  let h1 := neg h (eq1138 r) rfl
  h0.1 h1

theorem seed3486 (r : Model) : Yes (asgn r) (seeds 3486) :=
  moveClause r 3486 (sparseMask 0x8df08e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1139 r) rfl
  let h1 := neg h (eq1137 r) rfl
  h0.2.1 h1

theorem seed3487 (r : Model) : Yes (asgn r) (seeds 3487) :=
  moveClause r 3487 (sparseMask 0x8dd08e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1139 r) rfl
  let h1 := neg h (eq1136 r) rfl
  h0.2.2 h1

theorem seed3488 (r : Model) : Yes (asgn r) (seeds 3488) :=
  moveClause r 3488 (sparseMask 0x8de08e008e208e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1139 r) rfl
  let h1 := pos h (eq1138 r) rfl
  let h2 := pos h (eq1137 r) rfl
  let h3 := pos h (eq1136 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3489 (r : Model) : Yes (asgn r) (seeds 3489) :=
  moveClause r 3489 (sparseMask 0x78308e4) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := pos h (eq1139 r) rfl
  h1 ⟨(fun x : q1138 r => r.q.back 8 6 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1137 r => r.q.back 8 6 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1136 r => r.q.back 8 6 7 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3490 (r : Model) : Yes (asgn r) (seeds 3490) :=
  moveClause r 3490 (sparseMask 0x176083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 (swap r 8 7 (r.q.sub 8 7 h0))

theorem seed3491 (r : Model) : Yes (asgn r) (seeds 3491) :=
  moveClause r 3491 (sparseMask 0x7b9083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq990 r) rfl
  r.q.asymm 8 7 h0 h1

theorem seed3492 (r : Model) : Yes (asgn r) (seeds 3492) :=
  moveClause r 3492 (sparseMask 0x1750183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq188 r) rfl
  r.q.gap 8 7 h0 (swap r 7 8 h1)

theorem seed3493 (r : Model) : Yes (asgn r) (seeds 3493) :=
  moveClause r 3493 (sparseMask 0x17a08e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1140 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.1

theorem seed3494 (r : Model) : Yes (asgn r) (seeds 3494) :=
  moveClause r 3494 (sparseMask 0x1a408e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1140 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3495 (r : Model) : Yes (asgn r) (seeds 3495) :=
  moveClause r 3495 (sparseMask 0x17901a308e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1140 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3496 (r : Model) : Yes (asgn r) (seeds 3496) :=
  moveClause r 3496 (sparseMask 0x17e08e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1141 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.1

theorem seed3497 (r : Model) : Yes (asgn r) (seeds 3497) :=
  moveClause r 3497 (sparseMask 0x1a808e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1141 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3498 (r : Model) : Yes (asgn r) (seeds 3498) :=
  moveClause r 3498 (sparseMask 0x17d01a708e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1141 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3499 (r : Model) : Yes (asgn r) (seeds 3499) :=
  moveClause r 3499 (sparseMask 0x8e708e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1142 r) rfl
  let h1 := neg h (eq1141 r) rfl
  h0.1 h1

theorem seed3500 (r : Model) : Yes (asgn r) (seeds 3500) :=
  moveClause r 3500 (sparseMask 0x8e508e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1142 r) rfl
  let h1 := neg h (eq1140 r) rfl
  h0.2 h1

theorem seed3501 (r : Model) : Yes (asgn r) (seeds 3501) :=
  moveClause r 3501 (sparseMask 0x8e608e808ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq1142 r) rfl
  let h1 := pos h (eq1141 r) rfl
  let h2 := pos h (eq1140 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3502 (r : Model) : Yes (asgn r) (seeds 3502) :=
  moveClause r 3502 (sparseMask 0x83f08ea) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := pos h (eq1142 r) rfl
  h1 ⟨(fun x : q1141 r => r.q.forward 8 7 10 h0 x.2 (swap r 7 10 x.1)),(fun x : q1140 r => r.q.forward 8 7 9 h0 x.2 (swap r 7 9 x.1))⟩

theorem seed3503 (r : Model) : Yes (asgn r) (seeds 3503) :=
  moveClause r 3503 (sparseMask 0x18808eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1143 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed3504 (r : Model) : Yes (asgn r) (seeds 3504) :=
  moveClause r 3504 (sparseMask 0x87408eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1143 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3505 (r : Model) : Yes (asgn r) (seeds 3505) :=
  moveClause r 3505 (sparseMask 0x187087308ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq1143 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3506 (r : Model) : Yes (asgn r) (seeds 3506) :=
  moveClause r 3506 (sparseMask 0x18c08ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1144 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed3507 (r : Model) : Yes (asgn r) (seeds 3507) :=
  moveClause r 3507 (sparseMask 0x87a08ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1144 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3508 (r : Model) : Yes (asgn r) (seeds 3508) :=
  moveClause r 3508 (sparseMask 0x18b087908ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq1144 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3509 (r : Model) : Yes (asgn r) (seeds 3509) :=
  moveClause r 3509 (sparseMask 0x8ed08ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1145 r) rfl
  let h1 := neg h (eq1144 r) rfl
  h0.1 h1

theorem seed3510 (r : Model) : Yes (asgn r) (seeds 3510) :=
  moveClause r 3510 (sparseMask 0x8eb08ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1145 r) rfl
  let h1 := neg h (eq1143 r) rfl
  h0.2 h1

theorem seed3511 (r : Model) : Yes (asgn r) (seeds 3511) :=
  moveClause r 3511 (sparseMask 0x8ec08ee08f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1145 r) rfl
  let h1 := pos h (eq1144 r) rfl
  let h2 := pos h (eq1143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3512 (r : Model) : Yes (asgn r) (seeds 3512) :=
  moveClause r 3512 (sparseMask 0x83f08f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := pos h (eq1145 r) rfl
  h1 ⟨(fun x : q1144 r => r.q.back 8 7 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1143 r => r.q.back 8 7 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩)⟩

theorem seed3513 (r : Model) : Yes (asgn r) (seeds 3513) :=
  moveClause r 3513 (sparseMask 0x19a0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 ((r.q.sub 8 9 h0))

theorem seed3514 (r : Model) : Yes (asgn r) (seeds 3514) :=
  moveClause r 3514 (sparseMask 0x87108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1146 r) rfl
  r.q.asymm 8 9 h0 h1

theorem seed3515 (r : Model) : Yes (asgn r) (seeds 3515) :=
  moveClause r 3515 (sparseMask 0x1a808f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1147 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed3516 (r : Model) : Yes (asgn r) (seeds 3516) :=
  moveClause r 3516 (sparseMask 0x1b808f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1147 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3517 (r : Model) : Yes (asgn r) (seeds 3517) :=
  moveClause r 3517 (sparseMask 0x1a701b708f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1147 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3518 (r : Model) : Yes (asgn r) (seeds 3518) :=
  moveClause r 3518 (sparseMask 0x87108f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1147 r) rfl
  (fun x : q1147 r => r.q.forward 8 9 10 h0 x.1 (swap r 9 10 x.2)) h1

theorem seed3519 (r : Model) : Yes (asgn r) (seeds 3519) :=
  moveClause r 3519 (sparseMask 0x1be08f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1148 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed3520 (r : Model) : Yes (asgn r) (seeds 3520) :=
  moveClause r 3520 (sparseMask 0x87a08f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1148 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3521 (r : Model) : Yes (asgn r) (seeds 3521) :=
  moveClause r 3521 (sparseMask 0x1bd087908f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1148 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3522 (r : Model) : Yes (asgn r) (seeds 3522) :=
  moveClause r 3522 (sparseMask 0x87108f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1148 r) rfl
  (fun x : q1148 r => r.q.back 8 9 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩) h1

theorem seed3523 (r : Model) : Yes (asgn r) (seeds 3523) :=
  moveClause r 3523 (sparseMask 0x19e0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 ((r.q.sub 8 10 h0))

theorem seed3524 (r : Model) : Yes (asgn r) (seeds 3524) :=
  moveClause r 3524 (sparseMask 0x87708f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq1149 r) rfl
  r.q.asymm 8 10 h0 h1

theorem seed3525 (r : Model) : Yes (asgn r) (seeds 3525) :=
  moveClause r 3525 (sparseMask 0x1a408f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1150 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed3526 (r : Model) : Yes (asgn r) (seeds 3526) :=
  moveClause r 3526 (sparseMask 0x1b808f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1150 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3527 (r : Model) : Yes (asgn r) (seeds 3527) :=
  moveClause r 3527 (sparseMask 0x1a301b708fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1150 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3528 (r : Model) : Yes (asgn r) (seeds 3528) :=
  moveClause r 3528 (sparseMask 0x87708f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq1150 r) rfl
  (fun x : q1150 r => r.q.forward 8 10 9 h0 x.1 x.2) h1

theorem seed3529 (r : Model) : Yes (asgn r) (seeds 3529) :=
  moveClause r 3529 (sparseMask 0x5801ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 (swap r 9 0 (r.q.sub 9 0 h0))

theorem seed3530 (r : Model) : Yes (asgn r) (seeds 3530) :=
  moveClause r 3530 0x4000000000000040000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq45 r) rfl
  r.q.gap 9 0 h0 (swap r 0 9 h1)

theorem seed3531 (r : Model) : Yes (asgn r) (seeds 3531) :=
  moveClause r 3531 (sparseMask 0x6208fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1151 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed3532 (r : Model) : Yes (asgn r) (seeds 3532) :=
  moveClause r 3532 (sparseMask 0x1be08fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1151 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3533 (r : Model) : Yes (asgn r) (seeds 3533) :=
  moveClause r 3533 (sparseMask 0x6101bd08fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1151 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3534 (r : Model) : Yes (asgn r) (seeds 3534) :=
  moveClause r 3534 (sparseMask 0x1ad08fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := neg h (eq1151 r) rfl
  (fun x : q1151 r => r.q.forward 9 0 10 h0 x.2 (swap r 0 10 x.1)) h1

theorem seed3535 (r : Model) : Yes (asgn r) (seeds 3535) :=
  moveClause r 3535 (sparseMask 0x6c308fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1152 r) rfl
  let h1 := neg h (eq867 r) rfl
  h0.1 h1

theorem seed3536 (r : Model) : Yes (asgn r) (seeds 3536) :=
  moveClause r 3536 (sparseMask 0x12808fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1152 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed3537 (r : Model) : Yes (asgn r) (seeds 3537) :=
  moveClause r 3537 (sparseMask 0x12706c408fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq1152 r) rfl
  let h1 := pos h (eq867 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3538 (r : Model) : Yes (asgn r) (seeds 3538) :=
  moveClause r 3538 (sparseMask 0x808ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1153 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed3539 (r : Model) : Yes (asgn r) (seeds 3539) :=
  moveClause r 3539 (sparseMask 0x7930901) (by decide +kernel) fun h =>
  let h0 := neg h (eq1154 r) rfl
  let h1 := neg h (eq971 r) rfl
  h0.1 h1

theorem seed3540 (r : Model) : Yes (asgn r) (seeds 3540) :=
  moveClause r 3540 (sparseMask 0x1540901) (by decide +kernel) fun h =>
  let h0 := neg h (eq1154 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed3541 (r : Model) : Yes (asgn r) (seeds 3541) :=
  moveClause r 3541 (sparseMask 0x15307940902) (by decide +kernel) fun h =>
  let h0 := pos h (eq1154 r) rfl
  let h1 := pos h (eq971 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3542 (r : Model) : Yes (asgn r) (seeds 3542) :=
  moveClause r 3542 (sparseMask 0xe0903) (by decide +kernel) fun h =>
  let h0 := neg h (eq1155 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed3543 (r : Model) : Yes (asgn r) (seeds 3543) :=
  moveClause r 3543 (sparseMask 0x9020903) (by decide +kernel) fun h =>
  let h0 := neg h (eq1155 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3544 (r : Model) : Yes (asgn r) (seeds 3544) :=
  moveClause r 3544 (sparseMask 0x84d0905) (by decide +kernel) fun h =>
  let h0 := neg h (eq1156 r) rfl
  let h1 := neg h (eq1064 r) rfl
  h0.1 h1

theorem seed3545 (r : Model) : Yes (asgn r) (seeds 3545) :=
  moveClause r 3545 (sparseMask 0x17a0905) (by decide +kernel) fun h =>
  let h0 := neg h (eq1156 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed3546 (r : Model) : Yes (asgn r) (seeds 3546) :=
  moveClause r 3546 (sparseMask 0x179084e0906) (by decide +kernel) fun h =>
  let h0 := pos h (eq1156 r) rfl
  let h1 := pos h (eq1064 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3547 (r : Model) : Yes (asgn r) (seeds 3547) :=
  moveClause r 3547 (sparseMask 0x140907) (by decide +kernel) fun h =>
  let h0 := neg h (eq1157 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed3548 (r : Model) : Yes (asgn r) (seeds 3548) :=
  moveClause r 3548 (sparseMask 0x9060907) (by decide +kernel) fun h =>
  let h0 := neg h (eq1157 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3549 (r : Model) : Yes (asgn r) (seeds 3549) :=
  moveClause r 3549 (sparseMask 0x8f10909) (by decide +kernel) fun h =>
  let h0 := neg h (eq1158 r) rfl
  let h1 := neg h (eq1146 r) rfl
  h0.1 h1

theorem seed3550 (r : Model) : Yes (asgn r) (seeds 3550) :=
  moveClause r 3550 (sparseMask 0x19a0909) (by decide +kernel) fun h =>
  let h0 := neg h (eq1158 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed3551 (r : Model) : Yes (asgn r) (seeds 3551) :=
  moveClause r 3551 (sparseMask 0x19908f2090a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1158 r) rfl
  let h1 := pos h (eq1146 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3552 (r : Model) : Yes (asgn r) (seeds 3552) :=
  moveClause r 3552 (sparseMask 0x1a090b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1159 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed3553 (r : Model) : Yes (asgn r) (seeds 3553) :=
  moveClause r 3553 (sparseMask 0x90a090b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1159 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3554 (r : Model) : Yes (asgn r) (seeds 3554) :=
  moveClause r 3554 (sparseMask 0x190909090c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1159 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3555 (r : Model) : Yes (asgn r) (seeds 3555) :=
  moveClause r 3555 (sparseMask 0x90d090f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1161 r) rfl
  let h1 := neg h (eq1160 r) rfl
  h0.1 h1

theorem seed3556 (r : Model) : Yes (asgn r) (seeds 3556) :=
  moveClause r 3556 (sparseMask 0x1b8090f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1161 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3557 (r : Model) : Yes (asgn r) (seeds 3557) :=
  moveClause r 3557 (sparseMask 0x1b7090e0910) (by decide +kernel) fun h =>
  let h0 := pos h (eq1161 r) rfl
  let h1 := pos h (eq1160 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3558 (r : Model) : Yes (asgn r) (seeds 3558) :=
  moveClause r 3558 (sparseMask 0x260911) (by decide +kernel) fun h =>
  let h0 := neg h (eq1162 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed3559 (r : Model) : Yes (asgn r) (seeds 3559) :=
  moveClause r 3559 (sparseMask 0x9100911) (by decide +kernel) fun h =>
  let h0 := neg h (eq1162 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3560 (r : Model) : Yes (asgn r) (seeds 3560) :=
  moveClause r 3560 (sparseMask 0x25090f0912) (by decide +kernel) fun h =>
  let h0 := pos h (eq1162 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3561 (r : Model) : Yes (asgn r) (seeds 3561) :=
  moveClause r 3561 (sparseMask 0x9110913) (by decide +kernel) fun h =>
  let h0 := neg h (eq1163 r) rfl
  let h1 := neg h (eq1162 r) rfl
  h0.1 h1

theorem seed3562 (r : Model) : Yes (asgn r) (seeds 3562) :=
  moveClause r 3562 (sparseMask 0x90009040908090c09120914) (by decide +kernel) fun h =>
  let h0 := pos h (eq1163 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1157 r) rfl
  let h4 := pos h (eq1155 r) rfl
  let h5 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3563 (r : Model) : Yes (asgn r) (seeds 3563) :=
  moveClause r 3563 (sparseMask 0x1ad0914) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := pos h (eq1163 r) rfl
  h1 ⟨(fun x : q1162 r => r.q.back 9 0 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1159 r => r.q.back 9 0 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1157 r => r.q.back 9 0 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1155 r => r.q.back 9 0 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1153 r => r.q.back 9 0 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3564 (r : Model) : Yes (asgn r) (seeds 3564) :=
  moveClause r 3564 (sparseMask 0x2202c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq356 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 (swap r 9 1 (r.q.sub 9 1 h0))

theorem seed3565 (r : Model) : Yes (asgn r) (seeds 3565) :=
  moveClause r 3565 (sparseMask 0x1f502c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq356 r) rfl
  let h1 := neg h (eq252 r) rfl
  r.q.asymm 9 1 h0 h1

theorem seed3566 (r : Model) : Yes (asgn r) (seeds 3566) :=
  moveClause r 3566 0x1000000000000100000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq18 r) rfl
  r.q.gap 9 1 h0 (swap r 1 9 h1)

theorem seed3567 (r : Model) : Yes (asgn r) (seeds 3567) :=
  moveClause r 3567 (sparseMask 0x280915) (by decide +kernel) fun h =>
  let h0 := neg h (eq1164 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed3568 (r : Model) : Yes (asgn r) (seeds 3568) :=
  moveClause r 3568 (sparseMask 0x1be0915) (by decide +kernel) fun h =>
  let h0 := neg h (eq1164 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3569 (r : Model) : Yes (asgn r) (seeds 3569) :=
  moveClause r 3569 (sparseMask 0x2701bd0916) (by decide +kernel) fun h =>
  let h0 := pos h (eq1164 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3570 (r : Model) : Yes (asgn r) (seeds 3570) :=
  moveClause r 3570 (sparseMask 0x2c50915) (by decide +kernel) fun h =>
  let h0 := neg h (eq356 r) rfl
  let h1 := neg h (eq1164 r) rfl
  (fun x : q1164 r => r.q.forward 9 1 10 h0 x.2 (swap r 1 10 x.1)) h1

theorem seed3571 (r : Model) : Yes (asgn r) (seeds 3571) :=
  moveClause r 3571 (sparseMask 0x2e0917) (by decide +kernel) fun h =>
  let h0 := neg h (eq1165 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed3572 (r : Model) : Yes (asgn r) (seeds 3572) :=
  moveClause r 3572 (sparseMask 0x8fe0917) (by decide +kernel) fun h =>
  let h0 := neg h (eq1165 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.2

theorem seed3573 (r : Model) : Yes (asgn r) (seeds 3573) :=
  moveClause r 3573 (sparseMask 0x2d08fd0918) (by decide +kernel) fun h =>
  let h0 := pos h (eq1165 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq1152 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3574 (r : Model) : Yes (asgn r) (seeds 3574) :=
  moveClause r 3574 (sparseMask 0x380919) (by decide +kernel) fun h =>
  let h0 := neg h (eq1166 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed3575 (r : Model) : Yes (asgn r) (seeds 3575) :=
  moveClause r 3575 (sparseMask 0x9020919) (by decide +kernel) fun h =>
  let h0 := neg h (eq1166 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3576 (r : Model) : Yes (asgn r) (seeds 3576) :=
  moveClause r 3576 (sparseMask 0x370901091a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1166 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3577 (r : Model) : Yes (asgn r) (seeds 3577) :=
  moveClause r 3577 (sparseMask 0x42091b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1167 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed3578 (r : Model) : Yes (asgn r) (seeds 3578) :=
  moveClause r 3578 (sparseMask 0x906091b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1167 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3579 (r : Model) : Yes (asgn r) (seeds 3579) :=
  moveClause r 3579 (sparseMask 0x410905091c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1167 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3580 (r : Model) : Yes (asgn r) (seeds 3580) :=
  moveClause r 3580 (sparseMask 0x4c091d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1168 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed3581 (r : Model) : Yes (asgn r) (seeds 3581) :=
  moveClause r 3581 (sparseMask 0x90a091d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1168 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3582 (r : Model) : Yes (asgn r) (seeds 3582) :=
  moveClause r 3582 (sparseMask 0x4b0909091e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1168 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3583 (r : Model) : Yes (asgn r) (seeds 3583) :=
  moveClause r 3583 (sparseMask 0x60091f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1169 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed3584 (r : Model) : Yes (asgn r) (seeds 3584) :=
  moveClause r 3584 (sparseMask 0x910091f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1169 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3585 (r : Model) : Yes (asgn r) (seeds 3585) :=
  moveClause r 3585 (sparseMask 0x5f090f0920) (by decide +kernel) fun h =>
  let h0 := pos h (eq1169 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3586 (r : Model) : Yes (asgn r) (seeds 3586) :=
  moveClause r 3586 (sparseMask 0x91f0921) (by decide +kernel) fun h =>
  let h0 := neg h (eq1170 r) rfl
  let h1 := neg h (eq1169 r) rfl
  h0.1 h1

theorem seed3587 (r : Model) : Yes (asgn r) (seeds 3587) :=
  moveClause r 3587 (sparseMask 0x91d0921) (by decide +kernel) fun h =>
  let h0 := neg h (eq1170 r) rfl
  let h1 := neg h (eq1168 r) rfl
  h0.2.1 h1

theorem seed3588 (r : Model) : Yes (asgn r) (seeds 3588) :=
  moveClause r 3588 (sparseMask 0x91b0921) (by decide +kernel) fun h =>
  let h0 := neg h (eq1170 r) rfl
  let h1 := neg h (eq1167 r) rfl
  h0.2.2.1 h1

theorem seed3589 (r : Model) : Yes (asgn r) (seeds 3589) :=
  moveClause r 3589 (sparseMask 0x9190921) (by decide +kernel) fun h =>
  let h0 := neg h (eq1170 r) rfl
  let h1 := neg h (eq1166 r) rfl
  h0.2.2.2.1 h1

theorem seed3590 (r : Model) : Yes (asgn r) (seeds 3590) :=
  moveClause r 3590 (sparseMask 0x9170921) (by decide +kernel) fun h =>
  let h0 := neg h (eq1170 r) rfl
  let h1 := neg h (eq1165 r) rfl
  h0.2.2.2.2 h1

theorem seed3591 (r : Model) : Yes (asgn r) (seeds 3591) :=
  moveClause r 3591 (sparseMask 0x918091a091c091e09200922) (by decide +kernel) fun h =>
  let h0 := pos h (eq1170 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1167 r) rfl
  let h4 := pos h (eq1166 r) rfl
  let h5 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3592 (r : Model) : Yes (asgn r) (seeds 3592) :=
  moveClause r 3592 (sparseMask 0x2c50922) (by decide +kernel) fun h =>
  let h0 := neg h (eq356 r) rfl
  let h1 := pos h (eq1170 r) rfl
  h1 ⟨(fun x : q1169 r => r.q.back 9 1 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1168 r => r.q.back 9 1 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1167 r => r.q.back 9 1 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1166 r => r.q.back 9 1 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1165 r => r.q.back 9 1 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3593 (r : Model) : Yes (asgn r) (seeds 3593) :=
  moveClause r 3593 (sparseMask 0x8203d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 (swap r 9 2 (r.q.sub 9 2 h0))

theorem seed3594 (r : Model) : Yes (asgn r) (seeds 3594) :=
  moveClause r 3594 (sparseMask 0x30903d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq390 r) rfl
  r.q.asymm 9 2 h0 h1

theorem seed3595 (r : Model) : Yes (asgn r) (seeds 3595) :=
  moveClause r 3595 (sparseMask 0x81009b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq66 r) rfl
  r.q.gap 9 2 h0 (swap r 2 9 h1)

theorem seed3596 (r : Model) : Yes (asgn r) (seeds 3596) :=
  moveClause r 3596 (sparseMask 0x860923) (by decide +kernel) fun h =>
  let h0 := neg h (eq1171 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed3597 (r : Model) : Yes (asgn r) (seeds 3597) :=
  moveClause r 3597 (sparseMask 0x1be0923) (by decide +kernel) fun h =>
  let h0 := neg h (eq1171 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3598 (r : Model) : Yes (asgn r) (seeds 3598) :=
  moveClause r 3598 (sparseMask 0x8501bd0924) (by decide +kernel) fun h =>
  let h0 := pos h (eq1171 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3599 (r : Model) : Yes (asgn r) (seeds 3599) :=
  moveClause r 3599 (sparseMask 0x3d30923) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq1171 r) rfl
  (fun x : q1171 r => r.q.forward 9 2 10 h0 x.2 (swap r 2 10 x.1)) h1

end ElevenFiveSAT
