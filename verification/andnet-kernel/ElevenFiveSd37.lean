import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6660 (r : Model) : Yes (asgn r) (seeds 6660) :=
  moveClause r 6660 (sparseMask 0xbb1025) (by decide +kernel) fun h =>
  let h0 := neg h (eq2073 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed6661 (r : Model) : Yes (asgn r) (seeds 6661) :=
  moveClause r 6661 (sparseMask 0x821025) (by decide +kernel) fun h =>
  let h0 := neg h (eq2073 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6662 (r : Model) : Yes (asgn r) (seeds 6662) :=
  moveClause r 6662 (sparseMask 0x1a41025) (by decide +kernel) fun h =>
  let h0 := neg h (eq2073 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6663 (r : Model) : Yes (asgn r) (seeds 6663) :=
  moveClause r 6663 (sparseMask 0xbf1027) (by decide +kernel) fun h =>
  let h0 := neg h (eq2074 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6664 (r : Model) : Yes (asgn r) (seeds 6664) :=
  moveClause r 6664 (sparseMask 0x861027) (by decide +kernel) fun h =>
  let h0 := neg h (eq2074 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6665 (r : Model) : Yes (asgn r) (seeds 6665) :=
  moveClause r 6665 (sparseMask 0x1a81027) (by decide +kernel) fun h =>
  let h0 := neg h (eq2074 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6668 (r : Model) : Yes (asgn r) (seeds 6668) :=
  moveClause r 6668 (sparseMask 0x33303d30417) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 3 9 h0 h1 h2

theorem seed6670 (r : Model) : Yes (asgn r) (seeds 6670) :=
  moveClause r 6670 (sparseMask 0xbf1029) (by decide +kernel) fun h =>
  let h0 := neg h (eq2075 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed6671 (r : Model) : Yes (asgn r) (seeds 6671) :=
  moveClause r 6671 (sparseMask 0x861029) (by decide +kernel) fun h =>
  let h0 := neg h (eq2075 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6672 (r : Model) : Yes (asgn r) (seeds 6672) :=
  moveClause r 6672 (sparseMask 0x1be1029) (by decide +kernel) fun h =>
  let h0 := neg h (eq2075 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6675 (r : Model) : Yes (asgn r) (seeds 6675) :=
  moveClause r 6675 (sparseMask 0x33303e3041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 3 10 h0 h1 h2

theorem seed6679 (r : Model) : Yes (asgn r) (seeds 6679) :=
  moveClause r 6679 (sparseMask 0x6b00e30355) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 4 0 h0 h1 h2

theorem seed6681 (r : Model) : Yes (asgn r) (seeds 6681) :=
  moveClause r 6681 (sparseMask 0x8102b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2076 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6682 (r : Model) : Yes (asgn r) (seeds 6682) :=
  moveClause r 6682 (sparseMask 0x72102b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2076 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed6683 (r : Model) : Yes (asgn r) (seeds 6683) :=
  moveClause r 6683 (sparseMask 0xe102d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2077 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6684 (r : Model) : Yes (asgn r) (seeds 6684) :=
  moveClause r 6684 (sparseMask 0x76102d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2077 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6685 (r : Model) : Yes (asgn r) (seeds 6685) :=
  moveClause r 6685 (sparseMask 0x14102f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2078 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6686 (r : Model) : Yes (asgn r) (seeds 6686) :=
  moveClause r 6686 (sparseMask 0x7a102f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2078 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6687 (r : Model) : Yes (asgn r) (seeds 6687) :=
  moveClause r 6687 (sparseMask 0x1a1031) (by decide +kernel) fun h =>
  let h0 := neg h (eq2079 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6688 (r : Model) : Yes (asgn r) (seeds 6688) :=
  moveClause r 6688 (sparseMask 0x7e1031) (by decide +kernel) fun h =>
  let h0 := neg h (eq2079 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6689 (r : Model) : Yes (asgn r) (seeds 6689) :=
  moveClause r 6689 (sparseMask 0xf51033) (by decide +kernel) fun h =>
  let h0 := neg h (eq2080 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6690 (r : Model) : Yes (asgn r) (seeds 6690) :=
  moveClause r 6690 (sparseMask 0x201033) (by decide +kernel) fun h =>
  let h0 := neg h (eq2080 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6691 (r : Model) : Yes (asgn r) (seeds 6691) :=
  moveClause r 6691 (sparseMask 0x821033) (by decide +kernel) fun h =>
  let h0 := neg h (eq2080 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6692 (r : Model) : Yes (asgn r) (seeds 6692) :=
  moveClause r 6692 (sparseMask 0xf91035) (by decide +kernel) fun h =>
  let h0 := neg h (eq2081 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6693 (r : Model) : Yes (asgn r) (seeds 6693) :=
  moveClause r 6693 (sparseMask 0x261035) (by decide +kernel) fun h =>
  let h0 := neg h (eq2081 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6694 (r : Model) : Yes (asgn r) (seeds 6694) :=
  moveClause r 6694 (sparseMask 0x861035) (by decide +kernel) fun h =>
  let h0 := neg h (eq2081 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6696 (r : Model) : Yes (asgn r) (seeds 6696) :=
  moveClause r 6696 (sparseMask 0x203024b0355) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.triangle 2 4 1 h0 h1 h2

theorem seed6698 (r : Model) : Yes (asgn r) (seeds 6698) :=
  moveClause r 6698 (sparseMask 0x2e1037) (by decide +kernel) fun h =>
  let h0 := neg h (eq2082 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed6699 (r : Model) : Yes (asgn r) (seeds 6699) :=
  moveClause r 6699 (sparseMask 0x381039) (by decide +kernel) fun h =>
  let h0 := neg h (eq2083 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed6700 (r : Model) : Yes (asgn r) (seeds 6700) :=
  moveClause r 6700 (sparseMask 0x761039) (by decide +kernel) fun h =>
  let h0 := neg h (eq2083 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6701 (r : Model) : Yes (asgn r) (seeds 6701) :=
  moveClause r 6701 (sparseMask 0xed103b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2084 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed6702 (r : Model) : Yes (asgn r) (seeds 6702) :=
  moveClause r 6702 (sparseMask 0x42103b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2084 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed6703 (r : Model) : Yes (asgn r) (seeds 6703) :=
  moveClause r 6703 (sparseMask 0x7a103b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2084 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6704 (r : Model) : Yes (asgn r) (seeds 6704) :=
  moveClause r 6704 (sparseMask 0x4c103d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2085 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed6705 (r : Model) : Yes (asgn r) (seeds 6705) :=
  moveClause r 6705 (sparseMask 0x7e103d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2085 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6706 (r : Model) : Yes (asgn r) (seeds 6706) :=
  moveClause r 6706 (sparseMask 0xf5103f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2086 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6707 (r : Model) : Yes (asgn r) (seeds 6707) :=
  moveClause r 6707 (sparseMask 0x56103f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2086 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed6708 (r : Model) : Yes (asgn r) (seeds 6708) :=
  moveClause r 6708 (sparseMask 0x82103f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2086 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6709 (r : Model) : Yes (asgn r) (seeds 6709) :=
  moveClause r 6709 (sparseMask 0xf91041) (by decide +kernel) fun h =>
  let h0 := neg h (eq2087 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6710 (r : Model) : Yes (asgn r) (seeds 6710) :=
  moveClause r 6710 (sparseMask 0x601041) (by decide +kernel) fun h =>
  let h0 := neg h (eq2087 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6711 (r : Model) : Yes (asgn r) (seeds 6711) :=
  moveClause r 6711 (sparseMask 0x861041) (by decide +kernel) fun h =>
  let h0 := neg h (eq2087 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6713 (r : Model) : Yes (asgn r) (seeds 6713) :=
  moveClause r 6713 (sparseMask 0x33703550461) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 4 3 h0 h1 h2

theorem seed6715 (r : Model) : Yes (asgn r) (seeds 6715) :=
  moveClause r 6715 (sparseMask 0xc61043) (by decide +kernel) fun h =>
  let h0 := neg h (eq2088 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6716 (r : Model) : Yes (asgn r) (seeds 6716) :=
  moveClause r 6716 (sparseMask 0x761045) (by decide +kernel) fun h =>
  let h0 := neg h (eq2089 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6717 (r : Model) : Yes (asgn r) (seeds 6717) :=
  moveClause r 6717 (sparseMask 0xca1045) (by decide +kernel) fun h =>
  let h0 := neg h (eq2089 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6718 (r : Model) : Yes (asgn r) (seeds 6718) :=
  moveClause r 6718 (sparseMask 0xed1047) (by decide +kernel) fun h =>
  let h0 := neg h (eq2090 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed6719 (r : Model) : Yes (asgn r) (seeds 6719) :=
  moveClause r 6719 (sparseMask 0x7a1047) (by decide +kernel) fun h =>
  let h0 := neg h (eq2090 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6720 (r : Model) : Yes (asgn r) (seeds 6720) :=
  moveClause r 6720 (sparseMask 0xce1047) (by decide +kernel) fun h =>
  let h0 := neg h (eq2090 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6721 (r : Model) : Yes (asgn r) (seeds 6721) :=
  moveClause r 6721 (sparseMask 0xf11049) (by decide +kernel) fun h =>
  let h0 := neg h (eq2091 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed6722 (r : Model) : Yes (asgn r) (seeds 6722) :=
  moveClause r 6722 (sparseMask 0x7e1049) (by decide +kernel) fun h =>
  let h0 := neg h (eq2091 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6723 (r : Model) : Yes (asgn r) (seeds 6723) :=
  moveClause r 6723 (sparseMask 0xd21049) (by decide +kernel) fun h =>
  let h0 := neg h (eq2091 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6724 (r : Model) : Yes (asgn r) (seeds 6724) :=
  moveClause r 6724 (sparseMask 0xf5104b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2092 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6725 (r : Model) : Yes (asgn r) (seeds 6725) :=
  moveClause r 6725 (sparseMask 0x82104b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2092 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6726 (r : Model) : Yes (asgn r) (seeds 6726) :=
  moveClause r 6726 (sparseMask 0xd6104b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2092 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6727 (r : Model) : Yes (asgn r) (seeds 6727) :=
  moveClause r 6727 (sparseMask 0xf9104d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2093 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6728 (r : Model) : Yes (asgn r) (seeds 6728) :=
  moveClause r 6728 (sparseMask 0x86104d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2093 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6729 (r : Model) : Yes (asgn r) (seeds 6729) :=
  moveClause r 6729 (sparseMask 0xda104d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2093 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6732 (r : Model) : Yes (asgn r) (seeds 6732) :=
  moveClause r 6732 (sparseMask 0x35503770507) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 4 5 h0 h1 h2

theorem seed6733 (r : Model) : Yes (asgn r) (seeds 6733) :=
  moveClause r 6733 (sparseMask 0x3550391050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 4 6 h0 h1 h2

theorem seed6735 (r : Model) : Yes (asgn r) (seeds 6735) :=
  moveClause r 6735 (sparseMask 0xed104f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2099 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed6736 (r : Model) : Yes (asgn r) (seeds 6736) :=
  moveClause r 6736 (sparseMask 0x7a104f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2099 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6737 (r : Model) : Yes (asgn r) (seeds 6737) :=
  moveClause r 6737 (sparseMask 0x15e104f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2099 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6738 (r : Model) : Yes (asgn r) (seeds 6738) :=
  moveClause r 6738 (sparseMask 0xf11051) (by decide +kernel) fun h =>
  let h0 := neg h (eq2100 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed6739 (r : Model) : Yes (asgn r) (seeds 6739) :=
  moveClause r 6739 (sparseMask 0x7e1051) (by decide +kernel) fun h =>
  let h0 := neg h (eq2100 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6740 (r : Model) : Yes (asgn r) (seeds 6740) :=
  moveClause r 6740 (sparseMask 0x1621051) (by decide +kernel) fun h =>
  let h0 := neg h (eq2100 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6741 (r : Model) : Yes (asgn r) (seeds 6741) :=
  moveClause r 6741 (sparseMask 0xf51053) (by decide +kernel) fun h =>
  let h0 := neg h (eq2101 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6742 (r : Model) : Yes (asgn r) (seeds 6742) :=
  moveClause r 6742 (sparseMask 0x821053) (by decide +kernel) fun h =>
  let h0 := neg h (eq2101 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6743 (r : Model) : Yes (asgn r) (seeds 6743) :=
  moveClause r 6743 (sparseMask 0x1661053) (by decide +kernel) fun h =>
  let h0 := neg h (eq2101 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6744 (r : Model) : Yes (asgn r) (seeds 6744) :=
  moveClause r 6744 (sparseMask 0xf91055) (by decide +kernel) fun h =>
  let h0 := neg h (eq2102 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6745 (r : Model) : Yes (asgn r) (seeds 6745) :=
  moveClause r 6745 (sparseMask 0x861055) (by decide +kernel) fun h =>
  let h0 := neg h (eq2102 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6746 (r : Model) : Yes (asgn r) (seeds 6746) :=
  moveClause r 6746 (sparseMask 0x16a1055) (by decide +kernel) fun h =>
  let h0 := neg h (eq2102 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6749 (r : Model) : Yes (asgn r) (seeds 6749) :=
  moveClause r 6749 (sparseMask 0x35503a90513) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 4 7 h0 h1 h2

theorem seed6751 (r : Model) : Yes (asgn r) (seeds 6751) :=
  moveClause r 6751 (sparseMask 0xf11057) (by decide +kernel) fun h =>
  let h0 := neg h (eq2103 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed6752 (r : Model) : Yes (asgn r) (seeds 6752) :=
  moveClause r 6752 (sparseMask 0x7e1057) (by decide +kernel) fun h =>
  let h0 := neg h (eq2103 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6753 (r : Model) : Yes (asgn r) (seeds 6753) :=
  moveClause r 6753 (sparseMask 0x1841057) (by decide +kernel) fun h =>
  let h0 := neg h (eq2103 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6754 (r : Model) : Yes (asgn r) (seeds 6754) :=
  moveClause r 6754 (sparseMask 0xf51059) (by decide +kernel) fun h =>
  let h0 := neg h (eq2104 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6755 (r : Model) : Yes (asgn r) (seeds 6755) :=
  moveClause r 6755 (sparseMask 0x821059) (by decide +kernel) fun h =>
  let h0 := neg h (eq2104 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6756 (r : Model) : Yes (asgn r) (seeds 6756) :=
  moveClause r 6756 (sparseMask 0x1881059) (by decide +kernel) fun h =>
  let h0 := neg h (eq2104 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6757 (r : Model) : Yes (asgn r) (seeds 6757) :=
  moveClause r 6757 (sparseMask 0xf9105b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2105 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6758 (r : Model) : Yes (asgn r) (seeds 6758) :=
  moveClause r 6758 (sparseMask 0x86105b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2105 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6759 (r : Model) : Yes (asgn r) (seeds 6759) :=
  moveClause r 6759 (sparseMask 0x18c105b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2105 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6762 (r : Model) : Yes (asgn r) (seeds 6762) :=
  moveClause r 6762 (sparseMask 0x35503bf0519) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 4 8 h0 h1 h2

theorem seed6764 (r : Model) : Yes (asgn r) (seeds 6764) :=
  moveClause r 6764 (sparseMask 0xf5105d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2106 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed6765 (r : Model) : Yes (asgn r) (seeds 6765) :=
  moveClause r 6765 (sparseMask 0x82105d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2106 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6766 (r : Model) : Yes (asgn r) (seeds 6766) :=
  moveClause r 6766 (sparseMask 0x1a4105d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2106 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6767 (r : Model) : Yes (asgn r) (seeds 6767) :=
  moveClause r 6767 (sparseMask 0xf9105f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2107 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6768 (r : Model) : Yes (asgn r) (seeds 6768) :=
  moveClause r 6768 (sparseMask 0x86105f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2107 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6769 (r : Model) : Yes (asgn r) (seeds 6769) :=
  moveClause r 6769 (sparseMask 0x1a8105f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2107 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6772 (r : Model) : Yes (asgn r) (seeds 6772) :=
  moveClause r 6772 (sparseMask 0x35503d3051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 4 9 h0 h1 h2

theorem seed6774 (r : Model) : Yes (asgn r) (seeds 6774) :=
  moveClause r 6774 (sparseMask 0xf91061) (by decide +kernel) fun h =>
  let h0 := neg h (eq2108 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed6775 (r : Model) : Yes (asgn r) (seeds 6775) :=
  moveClause r 6775 (sparseMask 0x861061) (by decide +kernel) fun h =>
  let h0 := neg h (eq2108 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6776 (r : Model) : Yes (asgn r) (seeds 6776) :=
  moveClause r 6776 (sparseMask 0x1be1061) (by decide +kernel) fun h =>
  let h0 := neg h (eq2108 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6779 (r : Model) : Yes (asgn r) (seeds 6779) :=
  moveClause r 6779 (sparseMask 0x35503e30525) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 4 10 h0 h1 h2

theorem seed6783 (r : Model) : Yes (asgn r) (seeds 6783) :=
  moveClause r 6783 (sparseMask 0x6b011902f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 5 0 h0 h1 h2

theorem seed6785 (r : Model) : Yes (asgn r) (seeds 6785) :=
  moveClause r 6785 (sparseMask 0xe1063) (by decide +kernel) fun h =>
  let h0 := neg h (eq2109 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6786 (r : Model) : Yes (asgn r) (seeds 6786) :=
  moveClause r 6786 (sparseMask 0x141065) (by decide +kernel) fun h =>
  let h0 := neg h (eq2110 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6787 (r : Model) : Yes (asgn r) (seeds 6787) :=
  moveClause r 6787 (sparseMask 0x1a1067) (by decide +kernel) fun h =>
  let h0 := neg h (eq2111 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6788 (r : Model) : Yes (asgn r) (seeds 6788) :=
  moveClause r 6788 (sparseMask 0x7e1067) (by decide +kernel) fun h =>
  let h0 := neg h (eq2111 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6789 (r : Model) : Yes (asgn r) (seeds 6789) :=
  moveClause r 6789 (sparseMask 0x201069) (by decide +kernel) fun h =>
  let h0 := neg h (eq2112 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6790 (r : Model) : Yes (asgn r) (seeds 6790) :=
  moveClause r 6790 (sparseMask 0x821069) (by decide +kernel) fun h =>
  let h0 := neg h (eq2112 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6791 (r : Model) : Yes (asgn r) (seeds 6791) :=
  moveClause r 6791 (sparseMask 0x86106b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2113 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6793 (r : Model) : Yes (asgn r) (seeds 6793) :=
  moveClause r 6793 (sparseMask 0x203026902f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.triangle 2 5 1 h0 h1 h2

theorem seed6795 (r : Model) : Yes (asgn r) (seeds 6795) :=
  moveClause r 6795 (sparseMask 0x38106d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2114 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed6796 (r : Model) : Yes (asgn r) (seeds 6796) :=
  moveClause r 6796 (sparseMask 0x76106d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2114 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6797 (r : Model) : Yes (asgn r) (seeds 6797) :=
  moveClause r 6797 (sparseMask 0x42106f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2115 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed6798 (r : Model) : Yes (asgn r) (seeds 6798) :=
  moveClause r 6798 (sparseMask 0x7a106f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2115 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6799 (r : Model) : Yes (asgn r) (seeds 6799) :=
  moveClause r 6799 (sparseMask 0x1231071) (by decide +kernel) fun h =>
  let h0 := neg h (eq2116 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed6800 (r : Model) : Yes (asgn r) (seeds 6800) :=
  moveClause r 6800 (sparseMask 0x4c1071) (by decide +kernel) fun h =>
  let h0 := neg h (eq2116 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed6801 (r : Model) : Yes (asgn r) (seeds 6801) :=
  moveClause r 6801 (sparseMask 0x7e1071) (by decide +kernel) fun h =>
  let h0 := neg h (eq2116 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6802 (r : Model) : Yes (asgn r) (seeds 6802) :=
  moveClause r 6802 (sparseMask 0x561073) (by decide +kernel) fun h =>
  let h0 := neg h (eq2117 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed6803 (r : Model) : Yes (asgn r) (seeds 6803) :=
  moveClause r 6803 (sparseMask 0x821073) (by decide +kernel) fun h =>
  let h0 := neg h (eq2117 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6804 (r : Model) : Yes (asgn r) (seeds 6804) :=
  moveClause r 6804 (sparseMask 0x601075) (by decide +kernel) fun h =>
  let h0 := neg h (eq2118 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6805 (r : Model) : Yes (asgn r) (seeds 6805) :=
  moveClause r 6805 (sparseMask 0x861075) (by decide +kernel) fun h =>
  let h0 := neg h (eq2118 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6807 (r : Model) : Yes (asgn r) (seeds 6807) :=
  moveClause r 6807 (sparseMask 0x2f10337047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 5 3 h0 h1 h2

theorem seed6809 (r : Model) : Yes (asgn r) (seeds 6809) :=
  moveClause r 6809 (sparseMask 0x761077) (by decide +kernel) fun h =>
  let h0 := neg h (eq2119 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6810 (r : Model) : Yes (asgn r) (seeds 6810) :=
  moveClause r 6810 (sparseMask 0xca1077) (by decide +kernel) fun h =>
  let h0 := neg h (eq2119 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6811 (r : Model) : Yes (asgn r) (seeds 6811) :=
  moveClause r 6811 (sparseMask 0x7a1079) (by decide +kernel) fun h =>
  let h0 := neg h (eq2120 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6812 (r : Model) : Yes (asgn r) (seeds 6812) :=
  moveClause r 6812 (sparseMask 0x7e107b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2121 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6813 (r : Model) : Yes (asgn r) (seeds 6813) :=
  moveClause r 6813 (sparseMask 0x127107d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2122 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed6814 (r : Model) : Yes (asgn r) (seeds 6814) :=
  moveClause r 6814 (sparseMask 0x82107d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2122 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6815 (r : Model) : Yes (asgn r) (seeds 6815) :=
  moveClause r 6815 (sparseMask 0x12b107f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2123 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed6816 (r : Model) : Yes (asgn r) (seeds 6816) :=
  moveClause r 6816 (sparseMask 0xda107f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2123 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6821 (r : Model) : Yes (asgn r) (seeds 6821) :=
  moveClause r 6821 (sparseMask 0x2f103910607) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 5 6 h0 h1 h2

theorem seed6823 (r : Model) : Yes (asgn r) (seeds 6823) :=
  moveClause r 6823 (sparseMask 0x7a1081) (by decide +kernel) fun h =>
  let h0 := neg h (eq2129 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6824 (r : Model) : Yes (asgn r) (seeds 6824) :=
  moveClause r 6824 (sparseMask 0x15e1081) (by decide +kernel) fun h =>
  let h0 := neg h (eq2129 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6825 (r : Model) : Yes (asgn r) (seeds 6825) :=
  moveClause r 6825 (sparseMask 0x7e1083) (by decide +kernel) fun h =>
  let h0 := neg h (eq2130 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6826 (r : Model) : Yes (asgn r) (seeds 6826) :=
  moveClause r 6826 (sparseMask 0x1621083) (by decide +kernel) fun h =>
  let h0 := neg h (eq2130 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6827 (r : Model) : Yes (asgn r) (seeds 6827) :=
  moveClause r 6827 (sparseMask 0x1271085) (by decide +kernel) fun h =>
  let h0 := neg h (eq2131 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed6828 (r : Model) : Yes (asgn r) (seeds 6828) :=
  moveClause r 6828 (sparseMask 0x821085) (by decide +kernel) fun h =>
  let h0 := neg h (eq2131 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6829 (r : Model) : Yes (asgn r) (seeds 6829) :=
  moveClause r 6829 (sparseMask 0x1661085) (by decide +kernel) fun h =>
  let h0 := neg h (eq2131 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6830 (r : Model) : Yes (asgn r) (seeds 6830) :=
  moveClause r 6830 (sparseMask 0x861087) (by decide +kernel) fun h =>
  let h0 := neg h (eq2132 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6831 (r : Model) : Yes (asgn r) (seeds 6831) :=
  moveClause r 6831 (sparseMask 0x16a1087) (by decide +kernel) fun h =>
  let h0 := neg h (eq2132 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6834 (r : Model) : Yes (asgn r) (seeds 6834) :=
  moveClause r 6834 (sparseMask 0x2f103a9060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 5 7 h0 h1 h2

theorem seed6836 (r : Model) : Yes (asgn r) (seeds 6836) :=
  moveClause r 6836 (sparseMask 0x7e1089) (by decide +kernel) fun h =>
  let h0 := neg h (eq2133 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6837 (r : Model) : Yes (asgn r) (seeds 6837) :=
  moveClause r 6837 (sparseMask 0x1841089) (by decide +kernel) fun h =>
  let h0 := neg h (eq2133 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6838 (r : Model) : Yes (asgn r) (seeds 6838) :=
  moveClause r 6838 (sparseMask 0x127108b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2134 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed6839 (r : Model) : Yes (asgn r) (seeds 6839) :=
  moveClause r 6839 (sparseMask 0x82108b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2134 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
