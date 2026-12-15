import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16560 (r : Model) : Yes (asgn r) (seeds 16560) :=
  moveClause r 16560 (sparseMask 0x22082295) (by decide +kernel) fun h =>
  let h0 := neg h (eq4670 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16561 (r : Model) : Yes (asgn r) (seeds 16561) :=
  moveClause r 16561 (sparseMask 0x7b522072296) (by decide +kernel) fun h =>
  let h0 := pos h (eq4670 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16562 (r : Model) : Yes (asgn r) (seeds 16562) :=
  moveClause r 16562 (sparseMask 0x7bc2297) (by decide +kernel) fun h =>
  let h0 := neg h (eq4671 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.1

theorem seed16563 (r : Model) : Yes (asgn r) (seeds 16563) :=
  moveClause r 16563 (sparseMask 0x220c2297) (by decide +kernel) fun h =>
  let h0 := neg h (eq4671 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16564 (r : Model) : Yes (asgn r) (seeds 16564) :=
  moveClause r 16564 (sparseMask 0x7bb220b2298) (by decide +kernel) fun h =>
  let h0 := pos h (eq4671 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16565 (r : Model) : Yes (asgn r) (seeds 16565) :=
  moveClause r 16565 (sparseMask 0x7c22299) (by decide +kernel) fun h =>
  let h0 := neg h (eq4672 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.1

theorem seed16566 (r : Model) : Yes (asgn r) (seeds 16566) :=
  moveClause r 16566 (sparseMask 0x220e2299) (by decide +kernel) fun h =>
  let h0 := neg h (eq4672 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16567 (r : Model) : Yes (asgn r) (seeds 16567) :=
  moveClause r 16567 (sparseMask 0x7c1220d229a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4672 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16568 (r : Model) : Yes (asgn r) (seeds 16568) :=
  moveClause r 16568 (sparseMask 0x7c8229b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4673 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.1

theorem seed16569 (r : Model) : Yes (asgn r) (seeds 16569) :=
  moveClause r 16569 (sparseMask 0x2210229b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4673 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16570 (r : Model) : Yes (asgn r) (seeds 16570) :=
  moveClause r 16570 (sparseMask 0x7c7220f229c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4673 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16571 (r : Model) : Yes (asgn r) (seeds 16571) :=
  moveClause r 16571 (sparseMask 0x220a228a228c228e22902292229422962298229a229c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4600 r) rfl
  let h1 := pos h (eq4664 r) rfl
  let h2 := pos h (eq4665 r) rfl
  let h3 := pos h (eq4666 r) rfl
  let h4 := pos h (eq4667 r) rfl
  let h5 := pos h (eq4668 r) rfl
  let h6 := pos h (eq4669 r) rfl
  let h7 := pos h (eq4670 r) rfl
  let h8 := pos h (eq4671 r) rfl
  let h9 := pos h (eq4672 r) rfl
  let h10 := pos h (eq4673 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 7 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 7 b.1
    · exact h8 ⟨⟨b.2,(swap r 8 7 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 7 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 7 b.1)⟩,t⟩

theorem seed16572 (r : Model) : Yes (asgn r) (seeds 16572) :=
  moveClause r 16572 (sparseMask 0x1521fd2209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq12 r) rfl
  (r.wit 0 (by decide)).1 7 1 h0 h1 (swap r 1 7 h2)

theorem seed16573 (r : Model) : Yes (asgn r) (seeds 16573) :=
  moveClause r 16573 (sparseMask 0x7921ff2209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq62 r) rfl
  (r.wit 0 (by decide)).1 7 2 h0 h1 (swap r 2 7 h2)

theorem seed16574 (r : Model) : Yes (asgn r) (seeds 16574) :=
  moveClause r 16574 (sparseMask 0xb322012209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq91 r) rfl
  (r.wit 0 (by decide)).1 7 3 h0 h1 (swap r 3 7 h2)

theorem seed16575 (r : Model) : Yes (asgn r) (seeds 16575) :=
  moveClause r 16575 (sparseMask 0xed22032209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq120 r) rfl
  (r.wit 0 (by decide)).1 7 4 h0 h1 (swap r 4 7 h2)

theorem seed16576 (r : Model) : Yes (asgn r) (seeds 16576) :=
  moveClause r 16576 (sparseMask 0x11f22052209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4598 r) rfl
  let h2 := neg h (eq145 r) rfl
  (r.wit 0 (by decide)).1 7 5 h0 h1 (swap r 5 7 h2)

theorem seed16577 (r : Model) : Yes (asgn r) (seeds 16577) :=
  moveClause r 16577 (sparseMask 0x14b22072209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq4599 r) rfl
  let h2 := neg h (eq167 r) rfl
  (r.wit 0 (by decide)).1 7 6 h0 h1 (swap r 6 7 h2)

theorem seed16578 (r : Model) : Yes (asgn r) (seeds 16578) :=
  moveClause r 16578 (sparseMask 0x51220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq42 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 8 h0 ⟨(swap r 0 8 h1.2),h1.1⟩

theorem seed16579 (r : Model) : Yes (asgn r) (seeds 16579) :=
  moveClause r 16579 (sparseMask 0x19220c) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 8 h0)

theorem seed16580 (r : Model) : Yes (asgn r) (seeds 16580) :=
  moveClause r 16580 (sparseMask 0x21fc229d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4674 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16581 (r : Model) : Yes (asgn r) (seeds 16581) :=
  moveClause r 16581 (sparseMask 0xa42229f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4675 r) rfl
  let h1 := pos h (eq1314 r) rfl
  h1 h0.1

theorem seed16582 (r : Model) : Yes (asgn r) (seeds 16582) :=
  moveClause r 16582 (sparseMask 0x21fe229f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4675 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16583 (r : Model) : Yes (asgn r) (seeds 16583) :=
  moveClause r 16583 (sparseMask 0xa4121fd22a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4675 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16584 (r : Model) : Yes (asgn r) (seeds 16584) :=
  moveClause r 16584 (sparseMask 0xaaa22a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4676 r) rfl
  let h1 := pos h (eq1366 r) rfl
  h1 h0.1

theorem seed16585 (r : Model) : Yes (asgn r) (seeds 16585) :=
  moveClause r 16585 (sparseMask 0x220022a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4676 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16586 (r : Model) : Yes (asgn r) (seeds 16586) :=
  moveClause r 16586 (sparseMask 0xaa921ff22a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4676 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16587 (r : Model) : Yes (asgn r) (seeds 16587) :=
  moveClause r 16587 (sparseMask 0xb0c22a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4677 r) rfl
  let h1 := pos h (eq1415 r) rfl
  h1 h0.1

theorem seed16588 (r : Model) : Yes (asgn r) (seeds 16588) :=
  moveClause r 16588 (sparseMask 0x220222a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4677 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16589 (r : Model) : Yes (asgn r) (seeds 16589) :=
  moveClause r 16589 (sparseMask 0xb0b220122a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4677 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16590 (r : Model) : Yes (asgn r) (seeds 16590) :=
  moveClause r 16590 (sparseMask 0xb6c22a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4678 r) rfl
  let h1 := pos h (eq1463 r) rfl
  h1 h0.1

theorem seed16591 (r : Model) : Yes (asgn r) (seeds 16591) :=
  moveClause r 16591 (sparseMask 0x220422a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4678 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16592 (r : Model) : Yes (asgn r) (seeds 16592) :=
  moveClause r 16592 (sparseMask 0xb6b220322a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4678 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16593 (r : Model) : Yes (asgn r) (seeds 16593) :=
  moveClause r 16593 (sparseMask 0x86622a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4679 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.1

theorem seed16594 (r : Model) : Yes (asgn r) (seeds 16594) :=
  moveClause r 16594 (sparseMask 0x220622a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4679 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16595 (r : Model) : Yes (asgn r) (seeds 16595) :=
  moveClause r 16595 (sparseMask 0x865220522a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4679 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16596 (r : Model) : Yes (asgn r) (seeds 16596) :=
  moveClause r 16596 (sparseMask 0x86a22a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4680 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.1

theorem seed16597 (r : Model) : Yes (asgn r) (seeds 16597) :=
  moveClause r 16597 (sparseMask 0x220822a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4680 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16598 (r : Model) : Yes (asgn r) (seeds 16598) :=
  moveClause r 16598 (sparseMask 0x869220722aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq4680 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16599 (r : Model) : Yes (asgn r) (seeds 16599) :=
  moveClause r 16599 (sparseMask 0x86e22ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4681 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.1

theorem seed16600 (r : Model) : Yes (asgn r) (seeds 16600) :=
  moveClause r 16600 (sparseMask 0x220a22ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4681 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16601 (r : Model) : Yes (asgn r) (seeds 16601) :=
  moveClause r 16601 (sparseMask 0x86d220922ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq4681 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16602 (r : Model) : Yes (asgn r) (seeds 16602) :=
  moveClause r 16602 (sparseMask 0x87422ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4682 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.1

theorem seed16603 (r : Model) : Yes (asgn r) (seeds 16603) :=
  moveClause r 16603 (sparseMask 0x220e22ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4682 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16604 (r : Model) : Yes (asgn r) (seeds 16604) :=
  moveClause r 16604 (sparseMask 0x873220d22ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq4682 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16605 (r : Model) : Yes (asgn r) (seeds 16605) :=
  moveClause r 16605 (sparseMask 0x87a22af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4683 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.1

theorem seed16606 (r : Model) : Yes (asgn r) (seeds 16606) :=
  moveClause r 16606 (sparseMask 0x221022af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4683 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16607 (r : Model) : Yes (asgn r) (seeds 16607) :=
  moveClause r 16607 (sparseMask 0x879220f22b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4683 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16608 (r : Model) : Yes (asgn r) (seeds 16608) :=
  moveClause r 16608 (sparseMask 0x220c229e22a022a222a422a622a822aa22ac22ae22b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4601 r) rfl
  let h1 := pos h (eq4674 r) rfl
  let h2 := pos h (eq4675 r) rfl
  let h3 := pos h (eq4676 r) rfl
  let h4 := pos h (eq4677 r) rfl
  let h5 := pos h (eq4678 r) rfl
  let h6 := pos h (eq4679 r) rfl
  let h7 := pos h (eq4680 r) rfl
  let h8 := pos h (eq4681 r) rfl
  let h9 := pos h (eq4682 r) rfl
  let h10 := pos h (eq4683 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 8 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 8 b.1
    · exact h9 ⟨⟨b.2,(swap r 9 8 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 8 b.1)⟩,t⟩

theorem seed16609 (r : Model) : Yes (asgn r) (seeds 16609) :=
  moveClause r 16609 (sparseMask 0x1b21fd220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq15 r) rfl
  (r.wit 0 (by decide)).1 8 1 h0 h1 (swap r 1 8 h2)

theorem seed16610 (r : Model) : Yes (asgn r) (seeds 16610) :=
  moveClause r 16610 (sparseMask 0x7d21ff220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq64 r) rfl
  (r.wit 0 (by decide)).1 8 2 h0 h1 (swap r 2 8 h2)

theorem seed16611 (r : Model) : Yes (asgn r) (seeds 16611) :=
  moveClause r 16611 (sparseMask 0xb72201220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq93 r) rfl
  (r.wit 0 (by decide)).1 8 3 h0 h1 (swap r 3 8 h2)

theorem seed16612 (r : Model) : Yes (asgn r) (seeds 16612) :=
  moveClause r 16612 (sparseMask 0xf12203220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq122 r) rfl
  (r.wit 0 (by decide)).1 8 4 h0 h1 (swap r 4 8 h2)

theorem seed16613 (r : Model) : Yes (asgn r) (seeds 16613) :=
  moveClause r 16613 (sparseMask 0x1232205220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4598 r) rfl
  let h2 := neg h (eq147 r) rfl
  (r.wit 0 (by decide)).1 8 5 h0 h1 (swap r 5 8 h2)

theorem seed16614 (r : Model) : Yes (asgn r) (seeds 16614) :=
  moveClause r 16614 (sparseMask 0x14f2207220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4599 r) rfl
  let h2 := neg h (eq169 r) rfl
  (r.wit 0 (by decide)).1 8 6 h0 h1 (swap r 6 8 h2)

theorem seed16615 (r : Model) : Yes (asgn r) (seeds 16615) :=
  moveClause r 16615 (sparseMask 0x1752209220b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4601 r) rfl
  let h1 := neg h (eq4600 r) rfl
  let h2 := neg h (eq188 r) rfl
  (r.wit 0 (by decide)).1 8 7 h0 h1 (swap r 7 8 h2)

theorem seed16616 (r : Model) : Yes (asgn r) (seeds 16616) :=
  moveClause r 16616 (sparseMask 0x5b220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq47 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 9 h0 ⟨(swap r 0 9 h1.2),h1.1⟩

theorem seed16617 (r : Model) : Yes (asgn r) (seeds 16617) :=
  moveClause r 16617 (sparseMask 0x1f220e) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 9 h0)

theorem seed16618 (r : Model) : Yes (asgn r) (seeds 16618) :=
  moveClause r 16618 (sparseMask 0x21fc22b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4684 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16619 (r : Model) : Yes (asgn r) (seeds 16619) :=
  moveClause r 16619 (sparseMask 0xa4a22b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4685 r) rfl
  let h1 := pos h (eq1318 r) rfl
  h1 h0.1

theorem seed16620 (r : Model) : Yes (asgn r) (seeds 16620) :=
  moveClause r 16620 (sparseMask 0x21fe22b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4685 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16621 (r : Model) : Yes (asgn r) (seeds 16621) :=
  moveClause r 16621 (sparseMask 0xa4921fd22b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4685 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16622 (r : Model) : Yes (asgn r) (seeds 16622) :=
  moveClause r 16622 (sparseMask 0xab022b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4686 r) rfl
  let h1 := pos h (eq1369 r) rfl
  h1 h0.1

theorem seed16623 (r : Model) : Yes (asgn r) (seeds 16623) :=
  moveClause r 16623 (sparseMask 0x220022b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4686 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16624 (r : Model) : Yes (asgn r) (seeds 16624) :=
  moveClause r 16624 (sparseMask 0xaaf21ff22b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4686 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16625 (r : Model) : Yes (asgn r) (seeds 16625) :=
  moveClause r 16625 (sparseMask 0xb1222b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4687 r) rfl
  let h1 := pos h (eq1418 r) rfl
  h1 h0.1

theorem seed16626 (r : Model) : Yes (asgn r) (seeds 16626) :=
  moveClause r 16626 (sparseMask 0x220222b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4687 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16627 (r : Model) : Yes (asgn r) (seeds 16627) :=
  moveClause r 16627 (sparseMask 0xb11220122b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4687 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16628 (r : Model) : Yes (asgn r) (seeds 16628) :=
  moveClause r 16628 (sparseMask 0xb7222b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4688 r) rfl
  let h1 := pos h (eq1466 r) rfl
  h1 h0.1

theorem seed16629 (r : Model) : Yes (asgn r) (seeds 16629) :=
  moveClause r 16629 (sparseMask 0x220422b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4688 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16630 (r : Model) : Yes (asgn r) (seeds 16630) :=
  moveClause r 16630 (sparseMask 0xb71220322ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq4688 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16631 (r : Model) : Yes (asgn r) (seeds 16631) :=
  moveClause r 16631 (sparseMask 0x8fe22bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4689 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.1

theorem seed16632 (r : Model) : Yes (asgn r) (seeds 16632) :=
  moveClause r 16632 (sparseMask 0x220622bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4689 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16633 (r : Model) : Yes (asgn r) (seeds 16633) :=
  moveClause r 16633 (sparseMask 0x8fd220522bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4689 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16634 (r : Model) : Yes (asgn r) (seeds 16634) :=
  moveClause r 16634 (sparseMask 0x90222bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4690 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.1

theorem seed16635 (r : Model) : Yes (asgn r) (seeds 16635) :=
  moveClause r 16635 (sparseMask 0x220822bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4690 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16636 (r : Model) : Yes (asgn r) (seeds 16636) :=
  moveClause r 16636 (sparseMask 0x901220722be) (by decide +kernel) fun h =>
  let h0 := pos h (eq4690 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16637 (r : Model) : Yes (asgn r) (seeds 16637) :=
  moveClause r 16637 (sparseMask 0x90622bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4691 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.1

theorem seed16638 (r : Model) : Yes (asgn r) (seeds 16638) :=
  moveClause r 16638 (sparseMask 0x220a22bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4691 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16639 (r : Model) : Yes (asgn r) (seeds 16639) :=
  moveClause r 16639 (sparseMask 0x905220922c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4691 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16640 (r : Model) : Yes (asgn r) (seeds 16640) :=
  moveClause r 16640 (sparseMask 0x90a22c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4692 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.1

theorem seed16641 (r : Model) : Yes (asgn r) (seeds 16641) :=
  moveClause r 16641 (sparseMask 0x220c22c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4692 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16642 (r : Model) : Yes (asgn r) (seeds 16642) :=
  moveClause r 16642 (sparseMask 0x909220b22c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4692 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16643 (r : Model) : Yes (asgn r) (seeds 16643) :=
  moveClause r 16643 (sparseMask 0x91022c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4693 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.1

theorem seed16644 (r : Model) : Yes (asgn r) (seeds 16644) :=
  moveClause r 16644 (sparseMask 0x221022c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4693 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16645 (r : Model) : Yes (asgn r) (seeds 16645) :=
  moveClause r 16645 (sparseMask 0x90f220f22c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4693 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16646 (r : Model) : Yes (asgn r) (seeds 16646) :=
  moveClause r 16646 (sparseMask 0x220e22b222b422b622b822ba22bc22be22c022c222c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4602 r) rfl
  let h1 := pos h (eq4684 r) rfl
  let h2 := pos h (eq4685 r) rfl
  let h3 := pos h (eq4686 r) rfl
  let h4 := pos h (eq4687 r) rfl
  let h5 := pos h (eq4688 r) rfl
  let h6 := pos h (eq4689 r) rfl
  let h7 := pos h (eq4690 r) rfl
  let h8 := pos h (eq4691 r) rfl
  let h9 := pos h (eq4692 r) rfl
  let h10 := pos h (eq4693 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 9 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 9 b.1
    · exact h10 ⟨⟨b.2,(swap r 10 9 b.1)⟩,t⟩

theorem seed16647 (r : Model) : Yes (asgn r) (seeds 16647) :=
  moveClause r 16647 (sparseMask 0x2121fd220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq18 r) rfl
  (r.wit 0 (by decide)).1 9 1 h0 h1 (swap r 1 9 h2)

theorem seed16648 (r : Model) : Yes (asgn r) (seeds 16648) :=
  moveClause r 16648 (sparseMask 0x8121ff220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq66 r) rfl
  (r.wit 0 (by decide)).1 9 2 h0 h1 (swap r 2 9 h2)

theorem seed16649 (r : Model) : Yes (asgn r) (seeds 16649) :=
  moveClause r 16649 (sparseMask 0xbb2201220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq95 r) rfl
  (r.wit 0 (by decide)).1 9 3 h0 h1 (swap r 3 9 h2)

theorem seed16650 (r : Model) : Yes (asgn r) (seeds 16650) :=
  moveClause r 16650 (sparseMask 0xf52203220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq124 r) rfl
  (r.wit 0 (by decide)).1 9 4 h0 h1 (swap r 4 9 h2)

theorem seed16651 (r : Model) : Yes (asgn r) (seeds 16651) :=
  moveClause r 16651 (sparseMask 0x1272205220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4598 r) rfl
  let h2 := neg h (eq149 r) rfl
  (r.wit 0 (by decide)).1 9 5 h0 h1 (swap r 5 9 h2)

theorem seed16652 (r : Model) : Yes (asgn r) (seeds 16652) :=
  moveClause r 16652 (sparseMask 0x1532207220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4599 r) rfl
  let h2 := neg h (eq171 r) rfl
  (r.wit 0 (by decide)).1 9 6 h0 h1 (swap r 6 9 h2)

theorem seed16653 (r : Model) : Yes (asgn r) (seeds 16653) :=
  moveClause r 16653 (sparseMask 0x1792209220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4600 r) rfl
  let h2 := neg h (eq190 r) rfl
  (r.wit 0 (by decide)).1 9 7 h0 h1 (swap r 7 9 h2)

theorem seed16654 (r : Model) : Yes (asgn r) (seeds 16654) :=
  moveClause r 16654 (sparseMask 0x199220b220d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4602 r) rfl
  let h1 := neg h (eq4601 r) rfl
  let h2 := neg h (eq206 r) rfl
  (r.wit 0 (by decide)).1 9 8 h0 h1 (swap r 8 9 h2)

theorem seed16655 (r : Model) : Yes (asgn r) (seeds 16655) :=
  moveClause r 16655 (sparseMask 0x65220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq52 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 10 h0 ⟨(swap r 0 10 h1.2),h1.1⟩

theorem seed16656 (r : Model) : Yes (asgn r) (seeds 16656) :=
  moveClause r 16656 (sparseMask 0x252210) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 10 h0)

theorem seed16657 (r : Model) : Yes (asgn r) (seeds 16657) :=
  moveClause r 16657 (sparseMask 0x21fc22c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4694 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16658 (r : Model) : Yes (asgn r) (seeds 16658) :=
  moveClause r 16658 (sparseMask 0xa4e22c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4695 r) rfl
  let h1 := pos h (eq1320 r) rfl
  h1 h0.1

theorem seed16659 (r : Model) : Yes (asgn r) (seeds 16659) :=
  moveClause r 16659 (sparseMask 0x21fe22c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4695 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16660 (r : Model) : Yes (asgn r) (seeds 16660) :=
  moveClause r 16660 (sparseMask 0xa4d21fd22c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4695 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16661 (r : Model) : Yes (asgn r) (seeds 16661) :=
  moveClause r 16661 (sparseMask 0xab422c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4696 r) rfl
  let h1 := pos h (eq1371 r) rfl
  h1 h0.1

theorem seed16662 (r : Model) : Yes (asgn r) (seeds 16662) :=
  moveClause r 16662 (sparseMask 0x220022c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4696 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16663 (r : Model) : Yes (asgn r) (seeds 16663) :=
  moveClause r 16663 (sparseMask 0xab321ff22ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq4696 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16664 (r : Model) : Yes (asgn r) (seeds 16664) :=
  moveClause r 16664 (sparseMask 0xb1622cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4697 r) rfl
  let h1 := pos h (eq1420 r) rfl
  h1 h0.1

theorem seed16665 (r : Model) : Yes (asgn r) (seeds 16665) :=
  moveClause r 16665 (sparseMask 0x220222cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4697 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16666 (r : Model) : Yes (asgn r) (seeds 16666) :=
  moveClause r 16666 (sparseMask 0xb15220122cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4697 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16667 (r : Model) : Yes (asgn r) (seeds 16667) :=
  moveClause r 16667 (sparseMask 0xb7622cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4698 r) rfl
  let h1 := pos h (eq1468 r) rfl
  h1 h0.1

theorem seed16668 (r : Model) : Yes (asgn r) (seeds 16668) :=
  moveClause r 16668 (sparseMask 0x220422cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4698 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16669 (r : Model) : Yes (asgn r) (seeds 16669) :=
  moveClause r 16669 (sparseMask 0x97222cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4699 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.1

theorem seed16670 (r : Model) : Yes (asgn r) (seeds 16670) :=
  moveClause r 16670 (sparseMask 0x220622cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4699 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16671 (r : Model) : Yes (asgn r) (seeds 16671) :=
  moveClause r 16671 (sparseMask 0x971220522d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4699 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16672 (r : Model) : Yes (asgn r) (seeds 16672) :=
  moveClause r 16672 (sparseMask 0x97622d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4700 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.1

theorem seed16673 (r : Model) : Yes (asgn r) (seeds 16673) :=
  moveClause r 16673 (sparseMask 0x220822d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4700 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16674 (r : Model) : Yes (asgn r) (seeds 16674) :=
  moveClause r 16674 (sparseMask 0x97a22d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4701 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.1

theorem seed16675 (r : Model) : Yes (asgn r) (seeds 16675) :=
  moveClause r 16675 (sparseMask 0x220a22d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4701 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16676 (r : Model) : Yes (asgn r) (seeds 16676) :=
  moveClause r 16676 (sparseMask 0x979220922d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4701 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16677 (r : Model) : Yes (asgn r) (seeds 16677) :=
  moveClause r 16677 (sparseMask 0x97e22d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4702 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.1

theorem seed16678 (r : Model) : Yes (asgn r) (seeds 16678) :=
  moveClause r 16678 (sparseMask 0x220c22d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4702 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16679 (r : Model) : Yes (asgn r) (seeds 16679) :=
  moveClause r 16679 (sparseMask 0x98222d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4703 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.1

theorem seed16680 (r : Model) : Yes (asgn r) (seeds 16680) :=
  moveClause r 16680 (sparseMask 0x220e22d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4703 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16681 (r : Model) : Yes (asgn r) (seeds 16681) :=
  moveClause r 16681 (sparseMask 0x221022c622c822ca22cc22ce22d022d222d422d622d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4603 r) rfl
  let h1 := pos h (eq4694 r) rfl
  let h2 := pos h (eq4695 r) rfl
  let h3 := pos h (eq4696 r) rfl
  let h4 := pos h (eq4697 r) rfl
  let h5 := pos h (eq4698 r) rfl
  let h6 := pos h (eq4699 r) rfl
  let h7 := pos h (eq4700 r) rfl
  let h8 := pos h (eq4701 r) rfl
  let h9 := pos h (eq4702 r) rfl
  let h10 := pos h (eq4703 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 10 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact h10 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 10 b.1

theorem seed16682 (r : Model) : Yes (asgn r) (seeds 16682) :=
  moveClause r 16682 (sparseMask 0x2721fd220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq21 r) rfl
  (r.wit 0 (by decide)).1 10 1 h0 h1 (swap r 1 10 h2)

theorem seed16683 (r : Model) : Yes (asgn r) (seeds 16683) :=
  moveClause r 16683 (sparseMask 0x8521ff220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq68 r) rfl
  (r.wit 0 (by decide)).1 10 2 h0 h1 (swap r 2 10 h2)

theorem seed16684 (r : Model) : Yes (asgn r) (seeds 16684) :=
  moveClause r 16684 (sparseMask 0xbf2201220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq97 r) rfl
  (r.wit 0 (by decide)).1 10 3 h0 h1 (swap r 3 10 h2)

theorem seed16685 (r : Model) : Yes (asgn r) (seeds 16685) :=
  moveClause r 16685 (sparseMask 0xf92203220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq126 r) rfl
  (r.wit 0 (by decide)).1 10 4 h0 h1 (swap r 4 10 h2)

theorem seed16686 (r : Model) : Yes (asgn r) (seeds 16686) :=
  moveClause r 16686 (sparseMask 0x12b2205220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4598 r) rfl
  let h2 := neg h (eq151 r) rfl
  (r.wit 0 (by decide)).1 10 5 h0 h1 (swap r 5 10 h2)

theorem seed16687 (r : Model) : Yes (asgn r) (seeds 16687) :=
  moveClause r 16687 (sparseMask 0x1572207220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4599 r) rfl
  let h2 := neg h (eq173 r) rfl
  (r.wit 0 (by decide)).1 10 6 h0 h1 (swap r 6 10 h2)

theorem seed16688 (r : Model) : Yes (asgn r) (seeds 16688) :=
  moveClause r 16688 (sparseMask 0x17d2209220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4600 r) rfl
  let h2 := neg h (eq192 r) rfl
  (r.wit 0 (by decide)).1 10 7 h0 h1 (swap r 7 10 h2)

theorem seed16689 (r : Model) : Yes (asgn r) (seeds 16689) :=
  moveClause r 16689 (sparseMask 0x19d220b220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4601 r) rfl
  let h2 := neg h (eq208 r) rfl
  (r.wit 0 (by decide)).1 10 8 h0 h1 (swap r 8 10 h2)

theorem seed16690 (r : Model) : Yes (asgn r) (seeds 16690) :=
  moveClause r 16690 (sparseMask 0x1b7220d220f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4603 r) rfl
  let h1 := neg h (eq4602 r) rfl
  let h2 := neg h (eq221 r) rfl
  (r.wit 0 (by decide)).1 10 9 h0 h1 (swap r 9 10 h2)

theorem seed16691 (r : Model) : Yes (asgn r) (seeds 16691) :=
  moveClause r 16691 (sparseMask 0x20208022a024c026a0284029c02b202c602d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq2 r) rfl
  let h1 := pos h (eq261 r) rfl
  let h2 := pos h (eq278 r) rfl
  let h3 := pos h (eq295 r) rfl
  let h4 := pos h (eq310 r) rfl
  let h5 := pos h (eq323 r) rfl
  let h6 := pos h (eq335 r) rfl
  let h7 := pos h (eq346 r) rfl
  let h8 := pos h (eq356 r) rfl
  let h9 := pos h (eq364 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 1
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact r.q.gir 1 (r.q.sub 1 1 h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed16692 (r : Model) : Yes (asgn r) (seeds 16692) :=
  moveClause r 16692 (sparseMask 0x601de01e401ea01f001f601fc020402260248) (by decide +kernel) fun h =>
  let h0 := pos h (eq4 r) rfl
  let h1 := pos h (eq259 r) rfl
  let h2 := pos h (eq276 r) rfl
  let h3 := pos h (eq293 r) rfl
  let h4 := pos h (eq240 r) rfl
  let h5 := pos h (eq243 r) rfl
  let h6 := pos h (eq246 r) rfl
  let h7 := pos h (eq249 r) rfl
  let h8 := pos h (eq252 r) rfl
  let h9 := pos h (eq255 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.sinkOut 1 (by decide)
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact r.q.gir 1 (r.q.sub 1 1 h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed16693 (r : Model) : Yes (asgn r) (seeds 16693) :=
  moveClause r 16693 (sparseMask 0x22db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4705 r) rfl
  (r.wit 1 (by decide)).2.1 h0

theorem seed16694 (r : Model) : Yes (asgn r) (seeds 16694) :=
  moveClause r 16694 (sparseMask 0x9e122d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4704 r) rfl
  let h1 := neg h (eq1266 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 0 h0 ⟨h1.2,h1.1⟩

theorem seed16695 (r : Model) : Yes (asgn r) (seeds 16695) :=
  moveClause r 16695 (sparseMask 0x22dc22ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4715 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16696 (r : Model) : Yes (asgn r) (seeds 16696) :=
  moveClause r 16696 (sparseMask 0x9d222f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4716 r) rfl
  let h1 := pos h (eq1258 r) rfl
  h1 h0.1

theorem seed16697 (r : Model) : Yes (asgn r) (seeds 16697) :=
  moveClause r 16697 (sparseMask 0x22de22f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4716 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16698 (r : Model) : Yes (asgn r) (seeds 16698) :=
  moveClause r 16698 (sparseMask 0x9d122dd22f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4716 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16699 (r : Model) : Yes (asgn r) (seeds 16699) :=
  moveClause r 16699 (sparseMask 0x9ea22f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4717 r) rfl
  let h1 := pos h (eq1270 r) rfl
  h1 h0.1

theorem seed16700 (r : Model) : Yes (asgn r) (seeds 16700) :=
  moveClause r 16700 (sparseMask 0x22e022f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4717 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16701 (r : Model) : Yes (asgn r) (seeds 16701) :=
  moveClause r 16701 (sparseMask 0x9e922df22f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4717 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16702 (r : Model) : Yes (asgn r) (seeds 16702) :=
  moveClause r 16702 (sparseMask 0x9fe22f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4718 r) rfl
  let h1 := pos h (eq1280 r) rfl
  h1 h0.1

theorem seed16703 (r : Model) : Yes (asgn r) (seeds 16703) :=
  moveClause r 16703 (sparseMask 0x22e222f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4718 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16704 (r : Model) : Yes (asgn r) (seeds 16704) :=
  moveClause r 16704 (sparseMask 0x9fd22e122f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4718 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16705 (r : Model) : Yes (asgn r) (seeds 16705) :=
  moveClause r 16705 (sparseMask 0x3422f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4719 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed16706 (r : Model) : Yes (asgn r) (seeds 16706) :=
  moveClause r 16706 (sparseMask 0x22e422f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4719 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16707 (r : Model) : Yes (asgn r) (seeds 16707) :=
  moveClause r 16707 (sparseMask 0x3322e322f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4719 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16708 (r : Model) : Yes (asgn r) (seeds 16708) :=
  moveClause r 16708 (sparseMask 0x3e22f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4720 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed16709 (r : Model) : Yes (asgn r) (seeds 16709) :=
  moveClause r 16709 (sparseMask 0x22e622f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4720 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16710 (r : Model) : Yes (asgn r) (seeds 16710) :=
  moveClause r 16710 (sparseMask 0x3d22e522fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq4720 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16711 (r : Model) : Yes (asgn r) (seeds 16711) :=
  moveClause r 16711 (sparseMask 0x4822fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4721 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed16712 (r : Model) : Yes (asgn r) (seeds 16712) :=
  moveClause r 16712 (sparseMask 0x22e822fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4721 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16713 (r : Model) : Yes (asgn r) (seeds 16713) :=
  moveClause r 16713 (sparseMask 0x4722e722fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4721 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16714 (r : Model) : Yes (asgn r) (seeds 16714) :=
  moveClause r 16714 (sparseMask 0x5222fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4722 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed16715 (r : Model) : Yes (asgn r) (seeds 16715) :=
  moveClause r 16715 (sparseMask 0x22ea22fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4722 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16716 (r : Model) : Yes (asgn r) (seeds 16716) :=
  moveClause r 16716 (sparseMask 0x5122e922fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq4722 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16717 (r : Model) : Yes (asgn r) (seeds 16717) :=
  moveClause r 16717 (sparseMask 0x5c22ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4723 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed16718 (r : Model) : Yes (asgn r) (seeds 16718) :=
  moveClause r 16718 (sparseMask 0x22ec22ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4723 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16719 (r : Model) : Yes (asgn r) (seeds 16719) :=
  moveClause r 16719 (sparseMask 0x5b22eb2300) (by decide +kernel) fun h =>
  let h0 := pos h (eq4723 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16720 (r : Model) : Yes (asgn r) (seeds 16720) :=
  moveClause r 16720 (sparseMask 0x662301) (by decide +kernel) fun h =>
  let h0 := neg h (eq4724 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed16721 (r : Model) : Yes (asgn r) (seeds 16721) :=
  moveClause r 16721 (sparseMask 0x22ee2301) (by decide +kernel) fun h =>
  let h0 := neg h (eq4724 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16722 (r : Model) : Yes (asgn r) (seeds 16722) :=
  moveClause r 16722 (sparseMask 0x6522ed2302) (by decide +kernel) fun h =>
  let h0 := pos h (eq4724 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16723 (r : Model) : Yes (asgn r) (seeds 16723) :=
  moveClause r 16723 (sparseMask 0x22da22f022f222f422f622f822fa22fc22fe23002302) (by decide +kernel) fun h =>
  let h0 := pos h (eq4704 r) rfl
  let h1 := pos h (eq4715 r) rfl
  let h2 := pos h (eq4716 r) rfl
  let h3 := pos h (eq4717 r) rfl
  let h4 := pos h (eq4718 r) rfl
  let h5 := pos h (eq4719 r) rfl
  let h6 := pos h (eq4720 r) rfl
  let h7 := pos h (eq4721 r) rfl
  let h8 := pos h (eq4722 r) rfl
  let h9 := pos h (eq4723 r) rfl
  let h10 := pos h (eq4724 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 0 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 b.1
    · exact h1 ⟨⟨b.2,(swap r 1 0 b.1)⟩,t⟩
    · exact h2 ⟨⟨b.2,(swap r 2 0 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 0 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 0 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 0 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 0 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 0 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 0 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 0 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 0 b.1)⟩,t⟩

theorem seed16724 (r : Model) : Yes (asgn r) (seeds 16724) :=
  moveClause r 16724 (sparseMask 0xa5f22dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4706 r) rfl
  let h1 := neg h (eq1329 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 2 h0 ⟨(swap r 1 2 h1.2),h1.1⟩

theorem seed16725 (r : Model) : Yes (asgn r) (seeds 16725) :=
  moveClause r 16725 (sparseMask 0xa5e2303) (by decide +kernel) fun h =>
  let h0 := neg h (eq4725 r) rfl
  let h1 := pos h (eq1328 r) rfl
  h1 h0.1

theorem seed16726 (r : Model) : Yes (asgn r) (seeds 16726) :=
  moveClause r 16726 (sparseMask 0x22da2303) (by decide +kernel) fun h =>
  let h0 := neg h (eq4725 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16727 (r : Model) : Yes (asgn r) (seeds 16727) :=
  moveClause r 16727 (sparseMask 0xa5d22d92304) (by decide +kernel) fun h =>
  let h0 := pos h (eq4725 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16728 (r : Model) : Yes (asgn r) (seeds 16728) :=
  moveClause r 16728 (sparseMask 0x22dc2305) (by decide +kernel) fun h =>
  let h0 := neg h (eq4726 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16729 (r : Model) : Yes (asgn r) (seeds 16729) :=
  moveClause r 16729 (sparseMask 0xad22307) (by decide +kernel) fun h =>
  let h0 := neg h (eq4727 r) rfl
  let h1 := pos h (eq1386 r) rfl
  h1 h0.1

theorem seed16730 (r : Model) : Yes (asgn r) (seeds 16730) :=
  moveClause r 16730 (sparseMask 0x22e02307) (by decide +kernel) fun h =>
  let h0 := neg h (eq4727 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16731 (r : Model) : Yes (asgn r) (seeds 16731) :=
  moveClause r 16731 (sparseMask 0xad122df2308) (by decide +kernel) fun h =>
  let h0 := pos h (eq4727 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16732 (r : Model) : Yes (asgn r) (seeds 16732) :=
  moveClause r 16732 (sparseMask 0xb342309) (by decide +kernel) fun h =>
  let h0 := neg h (eq4728 r) rfl
  let h1 := pos h (eq1435 r) rfl
  h1 h0.1

theorem seed16733 (r : Model) : Yes (asgn r) (seeds 16733) :=
  moveClause r 16733 (sparseMask 0x22e22309) (by decide +kernel) fun h =>
  let h0 := neg h (eq4728 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16734 (r : Model) : Yes (asgn r) (seeds 16734) :=
  moveClause r 16734 (sparseMask 0xb3322e1230a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4728 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16735 (r : Model) : Yes (asgn r) (seeds 16735) :=
  moveClause r 16735 (sparseMask 0x2f4230b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4729 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.1

theorem seed16736 (r : Model) : Yes (asgn r) (seeds 16736) :=
  moveClause r 16736 (sparseMask 0x22e4230b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4729 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16737 (r : Model) : Yes (asgn r) (seeds 16737) :=
  moveClause r 16737 (sparseMask 0x2f322e3230c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4729 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16738 (r : Model) : Yes (asgn r) (seeds 16738) :=
  moveClause r 16738 (sparseMask 0x2fa230d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4730 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.1

theorem seed16739 (r : Model) : Yes (asgn r) (seeds 16739) :=
  moveClause r 16739 (sparseMask 0x22e6230d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4730 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

end ElevenFiveSAT
