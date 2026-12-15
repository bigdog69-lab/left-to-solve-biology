import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9544 (r : Model) : Yes (asgn r) (seeds 9544) :=
  moveClause r 9544 (sparseMask 0x60d06d107c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.triangle 5 7 10 h0 h1 h2

theorem seed9549 (r : Model) : Yes (asgn r) (seeds 9549) :=
  moveClause r 9549 (sparseMask 0xe1773) (by decide +kernel) fun h =>
  let h0 := neg h (eq3115 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9550 (r : Model) : Yes (asgn r) (seeds 9550) :=
  moveClause r 9550 (sparseMask 0x141775) (by decide +kernel) fun h =>
  let h0 := neg h (eq3116 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9551 (r : Model) : Yes (asgn r) (seeds 9551) :=
  moveClause r 9551 (sparseMask 0x201777) (by decide +kernel) fun h =>
  let h0 := neg h (eq3117 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9552 (r : Model) : Yes (asgn r) (seeds 9552) :=
  moveClause r 9552 (sparseMask 0x1281777) (by decide +kernel) fun h =>
  let h0 := neg h (eq3117 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9553 (r : Model) : Yes (asgn r) (seeds 9553) :=
  moveClause r 9553 (sparseMask 0x19d1779) (by decide +kernel) fun h =>
  let h0 := neg h (eq3118 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed9554 (r : Model) : Yes (asgn r) (seeds 9554) :=
  moveClause r 9554 (sparseMask 0x12c1779) (by decide +kernel) fun h =>
  let h0 := neg h (eq3118 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9557 (r : Model) : Yes (asgn r) (seeds 9557) :=
  moveClause r 9557 (sparseMask 0x2f103bf0613) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.triangle 5 8 2 h0 h1 h2

theorem seed9559 (r : Model) : Yes (asgn r) (seeds 9559) :=
  moveClause r 9559 (sparseMask 0x90177b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3123 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9560 (r : Model) : Yes (asgn r) (seeds 9560) :=
  moveClause r 9560 (sparseMask 0x11c177b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3123 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9561 (r : Model) : Yes (asgn r) (seeds 9561) :=
  moveClause r 9561 (sparseMask 0x175177d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3124 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed9562 (r : Model) : Yes (asgn r) (seeds 9562) :=
  moveClause r 9562 (sparseMask 0x120177d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3124 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9563 (r : Model) : Yes (asgn r) (seeds 9563) :=
  moveClause r 9563 (sparseMask 0x9c177f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3125 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9564 (r : Model) : Yes (asgn r) (seeds 9564) :=
  moveClause r 9564 (sparseMask 0x128177f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3125 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9565 (r : Model) : Yes (asgn r) (seeds 9565) :=
  moveClause r 9565 (sparseMask 0xa01781) (by decide +kernel) fun h =>
  let h0 := neg h (eq3126 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9566 (r : Model) : Yes (asgn r) (seeds 9566) :=
  moveClause r 9566 (sparseMask 0x12c1781) (by decide +kernel) fun h =>
  let h0 := neg h (eq3126 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9568 (r : Model) : Yes (asgn r) (seeds 9568) :=
  moveClause r 9568 (sparseMask 0x3ff04c70613) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.triangle 5 8 3 h0 h1 h2

theorem seed9570 (r : Model) : Yes (asgn r) (seeds 9570) :=
  moveClause r 9570 (sparseMask 0x14f1783) (by decide +kernel) fun h =>
  let h0 := neg h (eq3127 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed9571 (r : Model) : Yes (asgn r) (seeds 9571) :=
  moveClause r 9571 (sparseMask 0x11c1783) (by decide +kernel) fun h =>
  let h0 := neg h (eq3127 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9572 (r : Model) : Yes (asgn r) (seeds 9572) :=
  moveClause r 9572 (sparseMask 0x1751785) (by decide +kernel) fun h =>
  let h0 := neg h (eq3128 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed9573 (r : Model) : Yes (asgn r) (seeds 9573) :=
  moveClause r 9573 (sparseMask 0x1201785) (by decide +kernel) fun h =>
  let h0 := neg h (eq3128 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9574 (r : Model) : Yes (asgn r) (seeds 9574) :=
  moveClause r 9574 (sparseMask 0x1991787) (by decide +kernel) fun h =>
  let h0 := neg h (eq3129 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed9575 (r : Model) : Yes (asgn r) (seeds 9575) :=
  moveClause r 9575 (sparseMask 0xda1789) (by decide +kernel) fun h =>
  let h0 := neg h (eq3130 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9577 (r : Model) : Yes (asgn r) (seeds 9577) :=
  moveClause r 9577 (sparseMask 0x50705c90613) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.triangle 5 8 4 h0 h1 h2

theorem seed9579 (r : Model) : Yes (asgn r) (seeds 9579) :=
  moveClause r 9579 (sparseMask 0x61306870783) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 8 6 h0 h1 h2

theorem seed9581 (r : Model) : Yes (asgn r) (seeds 9581) :=
  moveClause r 9581 (sparseMask 0x175178b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3135 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed9582 (r : Model) : Yes (asgn r) (seeds 9582) :=
  moveClause r 9582 (sparseMask 0x120178b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3135 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed9583 (r : Model) : Yes (asgn r) (seeds 9583) :=
  moveClause r 9583 (sparseMask 0x15e178b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3135 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9584 (r : Model) : Yes (asgn r) (seeds 9584) :=
  moveClause r 9584 (sparseMask 0x128178d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3136 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9585 (r : Model) : Yes (asgn r) (seeds 9585) :=
  moveClause r 9585 (sparseMask 0x12c178f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3137 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9588 (r : Model) : Yes (asgn r) (seeds 9588) :=
  moveClause r 9588 (sparseMask 0x613069d083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 8 7 h0 h1 h2

theorem seed9590 (r : Model) : Yes (asgn r) (seeds 9590) :=
  moveClause r 9590 (sparseMask 0x1281791) (by decide +kernel) fun h =>
  let h0 := neg h (eq3138 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9591 (r : Model) : Yes (asgn r) (seeds 9591) :=
  moveClause r 9591 (sparseMask 0x19d1793) (by decide +kernel) fun h =>
  let h0 := neg h (eq3139 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed9596 (r : Model) : Yes (asgn r) (seeds 9596) :=
  moveClause r 9596 (sparseMask 0x61306d10877) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.triangle 5 8 10 h0 h1 h2

theorem seed9600 (r : Model) : Yes (asgn r) (seeds 9600) :=
  moveClause r 9600 (sparseMask 0x3101ad0619) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.triangle 5 9 0 h0 h1 h2

theorem seed9601 (r : Model) : Yes (asgn r) (seeds 9601) :=
  moveClause r 9601 (sparseMask 0xe1795) (by decide +kernel) fun h =>
  let h0 := neg h (eq3141 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9602 (r : Model) : Yes (asgn r) (seeds 9602) :=
  moveClause r 9602 (sparseMask 0x141797) (by decide +kernel) fun h =>
  let h0 := neg h (eq3142 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9603 (r : Model) : Yes (asgn r) (seeds 9603) :=
  moveClause r 9603 (sparseMask 0x1a1799) (by decide +kernel) fun h =>
  let h0 := neg h (eq3143 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9604 (r : Model) : Yes (asgn r) (seeds 9604) :=
  moveClause r 9604 (sparseMask 0x12c179b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3144 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9606 (r : Model) : Yes (asgn r) (seeds 9606) :=
  moveClause r 9606 (sparseMask 0x1dd02c50619) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.triangle 5 9 1 h0 h1 h2

theorem seed9608 (r : Model) : Yes (asgn r) (seeds 9608) :=
  moveClause r 9608 (sparseMask 0x38179d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3145 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9609 (r : Model) : Yes (asgn r) (seeds 9609) :=
  moveClause r 9609 (sparseMask 0x120179f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3146 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9610 (r : Model) : Yes (asgn r) (seeds 9610) :=
  moveClause r 9610 (sparseMask 0x12417a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3147 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9611 (r : Model) : Yes (asgn r) (seeds 9611) :=
  moveClause r 9611 (sparseMask 0x6017a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3148 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9614 (r : Model) : Yes (asgn r) (seeds 9614) :=
  moveClause r 9614 (sparseMask 0x9017a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3149 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9615 (r : Model) : Yes (asgn r) (seeds 9615) :=
  moveClause r 9615 (sparseMask 0x11c17a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3149 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9616 (r : Model) : Yes (asgn r) (seeds 9616) :=
  moveClause r 9616 (sparseMask 0x12017a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3150 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9617 (r : Model) : Yes (asgn r) (seeds 9617) :=
  moveClause r 9617 (sparseMask 0x9817a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3151 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9618 (r : Model) : Yes (asgn r) (seeds 9618) :=
  moveClause r 9618 (sparseMask 0x12417a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3151 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9619 (r : Model) : Yes (asgn r) (seeds 9619) :=
  moveClause r 9619 (sparseMask 0x1b717ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3152 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed9620 (r : Model) : Yes (asgn r) (seeds 9620) :=
  moveClause r 9620 (sparseMask 0xa017ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3152 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9622 (r : Model) : Yes (asgn r) (seeds 9622) :=
  moveClause r 9622 (sparseMask 0x3ff04db0619) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.triangle 5 9 3 h0 h1 h2

theorem seed9624 (r : Model) : Yes (asgn r) (seeds 9624) :=
  moveClause r 9624 (sparseMask 0xca17ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3153 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed9625 (r : Model) : Yes (asgn r) (seeds 9625) :=
  moveClause r 9625 (sparseMask 0x11c17ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3153 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9626 (r : Model) : Yes (asgn r) (seeds 9626) :=
  moveClause r 9626 (sparseMask 0x12017af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3154 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9627 (r : Model) : Yes (asgn r) (seeds 9627) :=
  moveClause r 9627 (sparseMask 0x19917b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3155 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed9628 (r : Model) : Yes (asgn r) (seeds 9628) :=
  moveClause r 9628 (sparseMask 0xd217b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3155 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9629 (r : Model) : Yes (asgn r) (seeds 9629) :=
  moveClause r 9629 (sparseMask 0x12417b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3155 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9630 (r : Model) : Yes (asgn r) (seeds 9630) :=
  moveClause r 9630 (sparseMask 0xda17b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3156 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9631 (r : Model) : Yes (asgn r) (seeds 9631) :=
  moveClause r 9631 (sparseMask 0x12c17b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3156 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9633 (r : Model) : Yes (asgn r) (seeds 9633) :=
  moveClause r 9633 (sparseMask 0x50705dd0619) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.triangle 5 9 4 h0 h1 h2

theorem seed9635 (r : Model) : Yes (asgn r) (seeds 9635) :=
  moveClause r 9635 (sparseMask 0x10417b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3157 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed9636 (r : Model) : Yes (asgn r) (seeds 9636) :=
  moveClause r 9636 (sparseMask 0x12017b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3158 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9637 (r : Model) : Yes (asgn r) (seeds 9637) :=
  moveClause r 9637 (sparseMask 0x10c17b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3159 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed9638 (r : Model) : Yes (asgn r) (seeds 9638) :=
  moveClause r 9638 (sparseMask 0x11417bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3160 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed9640 (r : Model) : Yes (asgn r) (seeds 9640) :=
  moveClause r 9640 (sparseMask 0x61906870793) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 9 6 h0 h1 h2

theorem seed9642 (r : Model) : Yes (asgn r) (seeds 9642) :=
  moveClause r 9642 (sparseMask 0x15e17bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3161 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9643 (r : Model) : Yes (asgn r) (seeds 9643) :=
  moveClause r 9643 (sparseMask 0x16217bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3162 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed9644 (r : Model) : Yes (asgn r) (seeds 9644) :=
  moveClause r 9644 (sparseMask 0x12c17c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3163 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9649 (r : Model) : Yes (asgn r) (seeds 9649) :=
  moveClause r 9649 (sparseMask 0x61906b108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 9 8 h0 h1 h2

theorem seed9651 (r : Model) : Yes (asgn r) (seeds 9651) :=
  moveClause r 9651 (sparseMask 0x1a817c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3166 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9658 (r : Model) : Yes (asgn r) (seeds 9658) :=
  moveClause r 9658 (sparseMask 0x3817c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3171 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9659 (r : Model) : Yes (asgn r) (seeds 9659) :=
  moveClause r 9659 (sparseMask 0x11c17c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3171 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9660 (r : Model) : Yes (asgn r) (seeds 9660) :=
  moveClause r 9660 (sparseMask 0x4217c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3172 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9661 (r : Model) : Yes (asgn r) (seeds 9661) :=
  moveClause r 9661 (sparseMask 0x12017c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3172 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9662 (r : Model) : Yes (asgn r) (seeds 9662) :=
  moveClause r 9662 (sparseMask 0x4c17c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3173 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9663 (r : Model) : Yes (asgn r) (seeds 9663) :=
  moveClause r 9663 (sparseMask 0x12417c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3173 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9664 (r : Model) : Yes (asgn r) (seeds 9664) :=
  moveClause r 9664 (sparseMask 0x1b717cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3174 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed9665 (r : Model) : Yes (asgn r) (seeds 9665) :=
  moveClause r 9665 (sparseMask 0x5617cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3174 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed9666 (r : Model) : Yes (asgn r) (seeds 9666) :=
  moveClause r 9666 (sparseMask 0x12817cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3174 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9669 (r : Model) : Yes (asgn r) (seeds 9669) :=
  moveClause r 9669 (sparseMask 0x9017cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3175 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9670 (r : Model) : Yes (asgn r) (seeds 9670) :=
  moveClause r 9670 (sparseMask 0x11c17cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3175 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9671 (r : Model) : Yes (asgn r) (seeds 9671) :=
  moveClause r 9671 (sparseMask 0x12017cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3176 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9672 (r : Model) : Yes (asgn r) (seeds 9672) :=
  moveClause r 9672 (sparseMask 0x12417d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3177 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9673 (r : Model) : Yes (asgn r) (seeds 9673) :=
  moveClause r 9673 (sparseMask 0x9c17d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3178 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9674 (r : Model) : Yes (asgn r) (seeds 9674) :=
  moveClause r 9674 (sparseMask 0x12817d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3178 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9676 (r : Model) : Yes (asgn r) (seeds 9676) :=
  moveClause r 9676 (sparseMask 0x3ff04eb061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.triangle 5 10 3 h0 h1 h2

theorem seed9678 (r : Model) : Yes (asgn r) (seeds 9678) :=
  moveClause r 9678 (sparseMask 0x15717d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3179 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed9679 (r : Model) : Yes (asgn r) (seeds 9679) :=
  moveClause r 9679 (sparseMask 0x11c17d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3179 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9680 (r : Model) : Yes (asgn r) (seeds 9680) :=
  moveClause r 9680 (sparseMask 0x17d17d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3180 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed9681 (r : Model) : Yes (asgn r) (seeds 9681) :=
  moveClause r 9681 (sparseMask 0xce17d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3180 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9682 (r : Model) : Yes (asgn r) (seeds 9682) :=
  moveClause r 9682 (sparseMask 0x12017d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3180 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9683 (r : Model) : Yes (asgn r) (seeds 9683) :=
  moveClause r 9683 (sparseMask 0x19d17d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3181 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed9684 (r : Model) : Yes (asgn r) (seeds 9684) :=
  moveClause r 9684 (sparseMask 0xd217d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3181 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9685 (r : Model) : Yes (asgn r) (seeds 9685) :=
  moveClause r 9685 (sparseMask 0x12417d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3181 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9686 (r : Model) : Yes (asgn r) (seeds 9686) :=
  moveClause r 9686 (sparseMask 0x1b717db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3182 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed9687 (r : Model) : Yes (asgn r) (seeds 9687) :=
  moveClause r 9687 (sparseMask 0xd617db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3182 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9688 (r : Model) : Yes (asgn r) (seeds 9688) :=
  moveClause r 9688 (sparseMask 0x12817db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3182 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9690 (r : Model) : Yes (asgn r) (seeds 9690) :=
  moveClause r 9690 (sparseMask 0x50705ed061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.triangle 5 10 4 h0 h1 h2

theorem seed9692 (r : Model) : Yes (asgn r) (seeds 9692) :=
  moveClause r 9692 (sparseMask 0x61f0687079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 10 6 h0 h1 h2

theorem seed9696 (r : Model) : Yes (asgn r) (seeds 9696) :=
  moveClause r 9696 (sparseMask 0x19d17dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3190 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed9697 (r : Model) : Yes (asgn r) (seeds 9697) :=
  moveClause r 9697 (sparseMask 0x12817df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3191 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9700 (r : Model) : Yes (asgn r) (seeds 9700) :=
  moveClause r 9700 (sparseMask 0x61f06b108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 10 8 h0 h1 h2

theorem seed9703 (r : Model) : Yes (asgn r) (seeds 9703) :=
  moveClause r 9703 (sparseMask 0x61f06c3096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 10 9 h0 h1 h2

theorem seed9707 (r : Model) : Yes (asgn r) (seeds 9707) :=
  moveClause r 9707 (sparseMask 0x5000d0283) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 6 0 1 h0 h1 h2

theorem seed9708 (r : Model) : Yes (asgn r) (seeds 9708) :=
  moveClause r 9708 (sparseMask 0x1014701e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.triangle 6 0 1 h0 h1 h2

theorem seed9710 (r : Model) : Yes (asgn r) (seeds 9710) :=
  moveClause r 9710 (sparseMask 0x2e17e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3193 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed9711 (r : Model) : Yes (asgn r) (seeds 9711) :=
  moveClause r 9711 (sparseMask 0x4317e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3194 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed9712 (r : Model) : Yes (asgn r) (seeds 9712) :=
  moveClause r 9712 (sparseMask 0x4217e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3194 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9713 (r : Model) : Yes (asgn r) (seeds 9713) :=
  moveClause r 9713 (sparseMask 0x14c17e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3194 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9714 (r : Model) : Yes (asgn r) (seeds 9714) :=
  moveClause r 9714 (sparseMask 0x4d17e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3195 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9715 (r : Model) : Yes (asgn r) (seeds 9715) :=
  moveClause r 9715 (sparseMask 0x15017e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3195 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9716 (r : Model) : Yes (asgn r) (seeds 9716) :=
  moveClause r 9716 (sparseMask 0x5717e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3196 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9717 (r : Model) : Yes (asgn r) (seeds 9717) :=
  moveClause r 9717 (sparseMask 0x5617e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3196 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed9718 (r : Model) : Yes (asgn r) (seeds 9718) :=
  moveClause r 9718 (sparseMask 0x15417e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3196 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9719 (r : Model) : Yes (asgn r) (seeds 9719) :=
  moveClause r 9719 (sparseMask 0x6017e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3197 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
